import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2225677 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 4362510361) (lf 974899) (lf 12482936890)) (node (lf 7674638256168252833928) (lf 1614019) (lf 3490077) (lf 7674638256168252833928)) (node (lf 2214846491) (lf 12544200349672429617172) (lf 3309935) (lf 2214846491)) (node (lf 1044931881915957384) (lf 70925010329633) (lf 102265050841116) (lf 1044931881915957384))) (node (node (lf 10000375941) (lf 33539064504365) (lf 7986798647) (lf 12885884992)) (node (lf 46732801187861) (lf 7896134315035445444742) (lf 3547567) (lf 46732801187861)) (node (lf 53330676293661) (lf 66526963769431) (lf 3416479) (lf 53330676293661)) (node (lf 4228243495) (lf 1603338648727093284) (lf 11274977320) (lf 4228243495))) (node (node (lf 40133852209157) (lf 106115691405487) (lf 115457138711704186097745982) (lf 1695828)) (node (lf 7895918115861830975622) (lf 12175328519692063703106) (lf 3375445) (lf 7895918115861830975622)) (node (lf 123708011454609) (lf 119311374549144) (lf 1597447) (lf 123708011454609)) (node (lf 11879653521) (lf 57731273498665) (lf 12214255668) (lf 11879653521))) (node (node (lf 9664831620) (lf 9371810785588751483038) (lf 3326211) (lf 126458199326806)) (node (lf 10404369013426501148690) (lf 53331750363153) (lf 3440993) (lf 10404369013426501148690)) (node (lf 56627600613411) (lf 69825498701911) (lf 102264782405656) (lf 56627600613411)) (node (lf 4228309015) (lf 13503516619794991923246) (lf 105565330604086) (lf 4228309015)))) (node (node (node (lf 1335443) (lf 8120606745) (lf 811091) (lf 12483231802)) (node (lf 10134659219) (lf 55530505183301) (lf 3260711) (lf 10134659219)) (node (lf 10805829783) (lf 103367511405016791359471638) (lf 3391859) (lf 10805829783)) (node (lf 58827831877675) (lf 123709958062240) (lf 126454307012636) (lf 58827831877675))) (node (node (lf 13221666949) (lf 35738221977629) (lf 8523833403) (lf 14362894422)) (node (lf 85771907383428) (lf 44535120453701) (lf 3227975) (lf 85771907383428)) (node (lf 106113677910169) (lf 66526426865737) (lf 3441023) (lf 106113677910169)) (node (lf 11879702695) (lf 108203214782563847118798886) (lf 126455112319016) (lf 11879702695))) (node (node (lf 92919001391241) (lf 106115691372703) (lf 17114710238) (lf 1695844)) (node (lf 119307280507029) (lf 6241755205) (lf 3490133) (lf 119307280507029)) (node (lf 11476983971) (lf 104576584825608357357961242) (lf 14362402902) (lf 11476983971)) (node (lf 3959857203) (lf 57731139051561) (lf 1597492) (lf 3959857203))) (node (node (lf 1433745) (lf 8657575985) (lf 3547567) (lf 15033368672)) (node (lf 837756402579759250) (lf 15101206673) (lf 3391845) (lf 837756402579759250)) (node (lf 100617059377319) (lf 69825364418591) (lf 10201194520) (lf 100617059377319)) (node (lf 12752183462) (lf 17114718383) (lf 13893025846) (lf 12752183462)))) (node (node (node (lf 872488965) (lf 94905178124558541550665770) (lf 8523817079) (lf 109964048269376)) (node (lf 46730922074131) (lf 55531042021381) (lf 3375413) (lf 46730922074131)) (node (lf 12819095707) (lf 122060287959190) (lf 3408249) (lf 12819095707)) (node (lf 102816082649251) (lf 7181475939) (lf 11274715176) (lf 102816082649251))) (node (node (lf 188423) (lf 69823350956091) (lf 70927023825007) (lf 1597560)) (node (lf 118207768879251) (lf 119311039013063) (lf 3195211) (lf 118207768879251)) (node (lf 106113677893785) (lf 53332287234073) (lf 1105964) (lf 106113677893785)) (node (lf 16040452267) (lf 130857454854342) (lf 12214255660) (lf 16040452267))) (node (node (lf 6198790635083801870468) (lf 105015911309487) (lf 70927023808609) (lf 1695864)) (node (lf 720660063086346376) (lf 778319) (lf 3424599) (lf 720660063086346376)) (node (lf 55528894275619) (lf 53332555816989) (lf 983047) (lf 55528894275619)) (node (lf 3959840803) (lf 128108608430249) (lf 688180) (lf 3959840803))) (node (node (lf 927837191354318982) (lf 106115624206496) (lf 3211535) (lf 139653412798566)) (node (lf 15944730714125) (lf 5704933395) (lf 3539301) (lf 15944730714125)) (node (lf 6715398561535624495238) (lf 123710025195679) (lf 123155503644696) (lf 6715398561535624495238)) (node (lf 4362526773) (lf 1958065) (lf 12214632502) (lf 4362526773)))) (node (node (node (lf 78582687194285503361908741) (lf 12752216218) (lf 8523800679) (lf 117660629778496)) (node (lf 29139004497941) (lf 56630687899719) (lf 3359031) (lf 29139004497941)) (node (lf 1318945) (lf 53332287348821) (lf 3506553) (lf 1318945)) (node (lf 11068316686594672508940) (lf 1603338648727339076) (lf 13087604776) (lf 11068316686594672508940))) (node (node (lf 1237127) (lf 69823216705583) (lf 69826438225983) (lf 117661166649416)) (node (lf 100615985488019) (lf 8560226109437932765320) (lf 3440973) (lf 100615985488019)) (node (lf 123708011454621) (lf 119311441666201) (lf 12482723847) (lf 123708011454621)) (node (lf 11879702697) (lf 130857387475110) (lf 647212) (lf 11879702697))) (node (node (lf 24740957888517) (lf 140200551866527) (lf 3195139) (lf 819284)) (node (lf 972865490711117960) (lf 1827023) (lf 3318163) (lf 972865490711117960)) (node (lf 55528357404677) (lf 53332555702301) (lf 92369177608216) (lf 55528357404677)) (node (lf 3557072917) (lf 13355992209000575549482) (lf 15435874356) (lf 3557072917))) (node (node (lf 10805715081) (lf 565315) (lf 3326223) (lf 10805715081)) (node (lf 85837127663781805736230924) (lf 12544200349672429731908) (lf 3506535) (lf 85837127663781805736230924)) (node (lf 97318121824393) (lf 140202699612319) (lf 139648178307096) (lf 97318121824393)) (node (lf 8120705079) (lf 130857454665904) (lf 105565599039546) (lf 8120705079))))) (node (node (node (node (lf 1106053) (lf 8120705077) (lf 1007715) (lf 117660227125306)) (node (lf 1204243) (lf 1630403) (lf 3522845) (lf 1204243)) (node (lf 6375596059) (lf 1761367) (lf 3342703) (lf 6375596059)) (node (lf 1044931881915941000) (lf 106390194929471084095537232) (lf 105563585773596) (lf 1044931881915941000))) (node (node (lf 11074117765) (lf 33539064504349) (lf 7986667575) (lf 139650862661696)) (node (lf 46732801122309) (lf 8486430125394151096454) (lf 3178821) (lf 46732801122309)) (node (lf 88521357631641) (lf 66526426882121) (lf 3359103) (lf 88521357631641)) (node (lf 7449468967) (lf 1892455) (lf 117659019165736) (lf 7449468967))) (node (node (lf 79790579942186610048679940) (lf 106115691405471) (lf 115457138711701987074490430) (lf 14362992726)) (node (lf 1253401) (lf 1794255) (lf 3391829) (lf 1253401)) (node (lf 2886000675) (lf 123159866572952) (lf 1105987) (lf 2886000675)) (node (lf 12953460881) (lf 66527500755017) (lf 12482723892) (lf 12953460881))) (node (node (lf 10470137988) (lf 9371806279240076607646) (lf 3350935) (lf 14362280022)) (node (lf 87421711769747) (lf 15101206729) (lf 3490145) (lf 87421711769747)) (node (lf 88858040197222780681601030) (lf 53332690001951) (lf 105563317338136) (lf 88858040197222780681601030)) (node (lf 93696104730988573316399126) (lf 13503584176538449985582) (lf 13087719478) (lf 93696104730988573316399126)))) (node (node (node (lf 1597587) (lf 8120705065) (lf 811059) (lf 139650460008506)) (node (lf 10403111059) (lf 55531042054213) (lf 3309863) (lf 10403111059)) (node (lf 12819112095) (lf 103367511432038939215052822) (lf 3473779) (lf 12819112095)) (node (lf 32438747488291) (lf 123709957996704) (lf 10469965852) (lf 32438747488291))) (node (node (lf 13221798021) (lf 35738221912093) (lf 8255266875) (lf 1597540)) (node (lf 1237015) (lf 99135754527527676485877828) (lf 3408201) (lf 1237015)) (node (lf 123705863954585) (lf 48933972287513) (lf 3506559) (lf 123705863954585)) (node (lf 12819243183) (lf 108203214755541699262988326) (lf 11275272232) (lf 12819243183))) (node (node (lf 110511187435657) (lf 140200686117047) (lf 17114710206) (lf 15435874383)) (node (lf 88520954929289) (lf 5167947789) (lf 3539285) (lf 88520954929289)) (node (lf 1351717) (lf 14967070875) (lf 1106020) (lf 1351717)) (node (lf 3557187619) (lf 66527500509225) (lf 13422362676) (lf 3557187619))) (node (node (lf 1695889) (lf 106115624206496) (lf 3293449) (lf 15435874404)) (node (lf 981871590655615122) (lf 1008921229322158224) (lf 3424613) (lf 981871590655615122)) (node (lf 127005338443943) (lf 105784551419033653416149022) (lf 13892780056) (lf 127005338443943)) (node (lf 12752183446) (lf 140203773452463) (lf 12214501430) (lf 12752183446)))) (node (node (node (lf 4630618117) (lf 94905178124558541550665754) (lf 8121147495) (lf 12885549120)) (node (lf 46731190509587) (lf 97926681079912863791333380) (lf 3473717) (lf 46731190509587)) (node (lf 14966579355) (lf 118761685827734) (lf 3424633) (lf 14966579355)) (node (lf 11678343330) (lf 6778806307) (lf 100066832859176) (lf 11678343330))) (node (node (lf 319495) (lf 69823350956087) (lf 70927023824991) (lf 17047249022)) (node (lf 100615985504407) (lf 114912455614601) (lf 3244363) (lf 100615985504407)) (node (lf 123705863938201) (lf 66526963769369) (lf 425991) (lf 123705863938201)) (node (lf 12819226791) (lf 130857454854310) (lf 12482723884) (lf 12819226791))) (node (node (lf 7379382255801213173892) (lf 105015911309471) (lf 70927023808577) (lf 17047347326)) (node (lf 972865490711134356) (lf 909391) (lf 3473751) (lf 972865490711134356)) (node (lf 55528357437477) (lf 51133398294557) (lf 1106040) (lf 55528357437477)) (node (lf 3959840787) (lf 15638012073) (lf 14362001460) (lf 3959840787))) (node (node (lf 1187857) (lf 106115624206496) (lf 3244303) (lf 17046683768)) (node (lf 85835946946058649289785356) (lf 5839151123) (lf 3359079) (lf 85835946946058649289785356)) (node (lf 8486322024707295297670) (lf 140202833862871) (lf 10201366552) (lf 8486322024707295297670)) (node (lf 3691421737) (lf 16040927441) (lf 126456051843126) (lf 3691421737)))) (node (node (node (lf 10000343173) (lf 104466155389082) (lf 8523800663) (lf 123158187999296)) (node (lf 46731190542357) (lf 98531217785703672605851654) (lf 3359035) (lf 46731190542357)) (node (lf 53328528793629) (lf 48934106603593) (lf 3539321) (lf 53328528793629)) (node (lf 11068316684945203691532) (lf 1603338648727339044) (lf 109962437656616) (lf 11068316684945203691532))) (node (node (lf 1368199) (lf 69823216705567) (lf 115457138711704186634747998) (lf 13422592072)) (node (lf 118209782145171) (lf 8560262138234951729288) (lf 3457357) (lf 118209782145171)) (node (lf 106113677861009) (lf 123709622395033) (lf 12483354682) (lf 106113677861009)) (node (lf 12953460911) (lf 1908841) (lf 1695788) (lf 12953460911))) (node (node (lf 42334217805837) (lf 140200551833775) (lf 3227907) (lf 15435874388)) (node (lf 32437673631771) (lf 1958095) (lf 3342687) (lf 32437673631771)) (node (lf 55528894275589) (lf 51132995575837) (lf 10200907800) (lf 55528894275589)) (node (lf 11363464594523139899412) (lf 1957999) (lf 983092) (lf 11363464594523139899412))) (node (node (lf 11879456905) (lf 581699) (lf 3277079) (lf 11879456905)) (node (lf 87971467575444) (lf 12544200349672429731860) (lf 3539303) (lf 87971467575444)) (node (lf 792726454291169416) (lf 9371954918371161129118) (lf 92369446043676) (lf 792726454291169416)) (node (lf 8120623145) (lf 1007735) (lf 12482797626) (lf 8120623145))))) (node (node (node (node (lf 1335429) (lf 3557105689) (lf 1007699) (lf 123157785346106)) (node (lf 5570207763) (lf 1613893) (lf 3359011) (lf 5570207763)) (node (lf 6375596055) (lf 103367511432038939215151174) (lf 3482023) (lf 6375596055)) (node (lf 32438747504683) (lf 106390194929471084095537184) (lf 10469670940) (lf 32438747504683))) (node (node (lf 13221601413) (lf 33539064438813) (lf 13872528070710259417176) (lf 13423370312)) (node (lf 86321931657363) (lf 8486466157489704943750) (lf 3162439) (lf 86321931657363)) (node (lf 106113677910173) (lf 53332287332425) (lf 3383707) (lf 106113677910173)) (node (lf 7449600047) (lf 61029942616135) (lf 123156577386536) (lf 7449600047))) (node (node (lf 92918464454789) (lf 140200686117051) (lf 115457101795695841518534718) (lf 15034081376)) (node (lf 84628054144109948558278664) (lf 14631420098) (lf 3424597) (lf 84628054144109948558278664)) (node (lf 87650737709102135901454371) (lf 1794139) (lf 13422878792) (lf 87650737709102135901454371)) (node (lf 864788446912512144) (lf 66527500738633) (lf 12885426228) (lf 864788446912512144))) (node (node (lf 9961593105864873607174) (lf 1581121) (lf 3514795) (lf 139652339056726)) (node (lf 120407194837147) (lf 123709085524113) (lf 3514795) (lf 120407194837147)) (node (lf 100616656707747) (lf 69825498701855) (lf 13087473688) (lf 100616656707747)) (node (lf 105015642742935) (lf 17114718439) (lf 109963377180726) (lf 105015642742935)))) (node (node (node (lf 1597603) (lf 8120705049) (lf 679987) (lf 12885450816)) (node (lf 84672462880915) (lf 55530236715013) (lf 3326247) (lf 84672462880915)) (node (lf 14966595743) (lf 122060287959238) (lf 3252619) (lf 14966595743)) (node (lf 58827831894059) (lf 123709555343520) (lf 139648446742556) (lf 58827831894059))) (node (node (lf 1105927) (lf 33538661785629) (lf 8255135803) (lf 15436636262)) (node (lf 84022336846697872777953286) (lf 99135754527523827993837576) (lf 3457353) (lf 84022336846697872777953286)) (node (lf 123708011454623) (lf 66526426865689) (lf 10201653272) (lf 123708011454623)) (node (lf 16040468655) (lf 108203214782563847118569510) (lf 139649252048936) (lf 16040468655))) (node (node (lf 110512261177481) (lf 140200686117039) (lf 17114579134) (lf 15436734566)) (node (lf 119307817394327) (lf 12249052440094493409292) (lf 3359063) (lf 119307817394327)) (node (lf 24741763391523) (lf 14899962010) (lf 15435874311) (lf 24741763391523)) (node (lf 3557187603) (lf 15638257865) (lf 647220) (lf 3557187603))) (node (node (lf 1695903) (lf 12953567408) (lf 3326217) (lf 983140)) (node (lf 981886983952629915) (lf 5839167571) (lf 3457381) (lf 981886983952629915)) (node (lf 127005875314855) (lf 123710025195735) (lf 10201235480) (lf 127005875314855)) (node (lf 12282282134) (lf 1144045712428351662) (lf 117659958689846) (lf 12282282134)))) (node (node (node (lf 2483200005) (lf 94905178115550791936065562) (lf 8121147479) (lf 13893107776)) (node (lf 46732801122323) (lf 13222035588) (lf 3506485) (lf 46732801122323)) (node (lf 12819095703) (lf 122060220711062) (lf 3449251) (lf 12819095703)) (node (lf 12483674283) (lf 6913024035) (lf 102265856147496) (lf 12483674283))) (node (node (lf 581639) (lf 69823350956079) (lf 70927023726687) (lf 13893173320)) (node (lf 118208171548823) (lf 8560262142083443769540) (lf 3260747) (lf 118208171548823)) (node (lf 106113677893777) (lf 123709622509769) (lf 1105972) (lf 106113677893777)) (node (lf 16040583343) (lf 1071984270166769830) (lf 12885426220) (lf 16040583343))) (node (node (lf 1155085) (lf 140200551866551) (lf 70927023611969) (lf 14362001492)) (node (lf 972861642219094152) (lf 1712335) (lf 3490135) (lf 972861642219094152)) (node (lf 55528894308389) (lf 53332555767885) (lf 17046757502) (lf 55528894308389)) (node (lf 3557187621) (lf 7449960547) (lf 15033172020) (lf 3557187621))) (node (node (lf 3288473609) (lf 12953452704) (lf 3260687) (lf 3288473609)) (node (lf 85837127663781805736280084) (lf 102157552558725185994768402) (lf 3408231) (lf 85837127663781805736280084)) (node (lf 1384489) (lf 140202833862815) (lf 126454038577176) (lf 1384489)) (node (lf 3691421721) (lf 1908913) (lf 12214796342) (lf 3691421721)))) (node (node (node (lf 11074084997) (lf 35738222026805) (lf 8523800631) (lf 12885721152)) (node (lf 46732801155093) (lf 98531217821735768159698950) (lf 3277119) (lf 46732801155093)) (node (lf 53328528777241) (lf 66526426882133) (lf 3187075) (lf 53328528777241)) (node (lf 11068316686594672459788) (lf 13134550210374361710628) (lf 11274936360) (lf 11068316686594672459788))) (node (node (lf 1630343) (lf 96111964126363120197550110) (lf 115457138711704186634747966) (lf 126457259802696)) (node (lf 118209782210711) (lf 8560262142083443769480) (lf 3227987) (lf 118209782210711)) (node (lf 123705863905425) (lf 123159866687688) (lf 12885426183) (lf 123705863905425)) (node (lf 106114751733905) (lf 66527500755045) (lf 15435874348) (lf 106114751733905))) (node (node (lf 9887797121270329483268) (lf 140200551833759) (lf 3252619) (lf 983124)) (node (lf 32437539397651) (lf 1712209) (lf 3375457) (lf 32437539397651)) (node (lf 11074289796) (lf 1826911) (lf 10200973336) (lf 11074289796)) (node (lf 1499191) (lf 69826438324327) (lf 17046683700) (lf 1499191))) (node (node (lf 11879587985) (lf 680003) (lf 3490073) (lf 11879587985)) (node (lf 87971467575436) (lf 12544182333624451366932) (lf 3359083) (lf 87971467575436)) (node (lf 1044931881915957412) (lf 9371954918370892693662) (lf 10469408796) (lf 1044931881915957412)) (node (lf 8120623129) (lf 974947) (lf 109963645616186) (lf 8120623129))))) (node (node (node (node (lf 1597573) (lf 8120606761) (lf 1007667) (lf 126456320278586)) (node (lf 1812127763) (lf 46734412161093) (lf 3211559) (lf 1812127763)) (node (lf 10805829787) (lf 103367511432038939215151126) (lf 3359091) (lf 10805829787)) (node (lf 32438613270563) (lf 123709958062288) (lf 10469802012) (lf 32438613270563))) (node (node (lf 11074183301) (lf 35738221977645) (lf 8523833435) (lf 1597524)) (node (lf 86321931657349) (lf 1646665) (lf 3211591) (lf 86321931657349)) (node (lf 123705863954589) (lf 66526963769429) (lf 3408255) (lf 123705863954589)) (node (lf 11879702699) (lf 108203214782563847118798918) (lf 11275108392) (lf 11879702699))) (node (node (lf 92919001325701) (lf 106115691372719) (lf 140203773386943) (lf 819279)) (node (lf 84122774184073) (lf 5436448837) (lf 3473749) (lf 84122774184073)) (node (lf 11208532131) (lf 6376104027) (lf 1106004) (lf 11208532131)) (node (lf 3691421747) (lf 66527500738601) (lf 548916) (lf 3691421747))) (node (node (lf 1302673) (lf 8657575997) (lf 3522821) (lf 126458870415456)) (node (lf 120409073885339) (lf 14027399313) (lf 3375461) (lf 120409073885339)) (node (lf 127004935774371) (lf 69825364451415) (lf 109961363914776) (lf 127004935774371)) (node (lf 104465886920854) (lf 16040911023) (lf 12214460470) (lf 104465886920854)))) (node (node (node (lf 873787397950718084) (lf 8120508441) (lf 13651140118577370775602) (lf 13087801408)) (node (lf 1220629) (lf 55531042086981) (lf 3522861) (lf 1220629)) (node (lf 10671579287) (lf 999917878962077846) (lf 3375481) (lf 10671579287)) (node (lf 58827831861283) (lf 6913040483) (lf 11274649640) (lf 58827831861283))) (node (node (lf 73735) (lf 1564735) (lf 2089087) (lf 983107)) (node (lf 100615582834835) (lf 99135754527527676485861384) (lf 3490121) (lf 100615582834835)) (node (lf 88521223381137) (lf 66526963769417) (lf 11275395112) (lf 88521223381137)) (node (lf 11745452199) (lf 131407143297191) (lf 426028) (lf 11745452199))) (node (node (lf 110512261243017) (lf 140200686117023) (lf 140203706269886) (lf 983119)) (node (lf 88520954912905) (lf 647239) (lf 3408215) (lf 88520954912905)) (node (lf 55528357404707) (lf 53332555817045) (lf 15436144742) (lf 55528357404707)) (node (lf 3959873587) (lf 15638257833) (lf 1695796) (lf 3959873587))) (node (node (lf 1695919) (lf 12953567392) (lf 3244301) (lf 15436021862)) (node (lf 1286173) (lf 6107603027) (lf 3506533) (lf 1286173)) (node (lf 127005875298467) (lf 140202833862875) (lf 117657945423896) (lf 127005875298467)) (node (lf 104465886920854) (lf 1958097) (lf 123157516910646) (lf 104465886920854)))) (node (node (node (lf 4630683653) (lf 12752216234) (lf 8121147447) (lf 12885590080)) (node (lf 15944596496389) (lf 1630279) (lf 3522869) (lf 15944596496389)) (node (lf 14966841503) (lf 1777753) (lf 3473785) (lf 14966841503)) (node (lf 11068316686594672508964) (lf 57731139264581) (lf 105564391079976) (lf 11068316686594672508964))) (node (node (lf 1122439) (lf 69823216705591) (lf 69827243663455) (lf 13422461000)) (node (lf 118209782161559) (lf 7969930299079227113608) (lf 3342667) (lf 118209782161559)) (node (lf 123705863938193) (lf 123709622509721) (lf 12214919222) (lf 123705863938193)) (node (lf 106114751783081) (lf 127558852591782) (lf 1597484) (lf 106114751783081))) (node (node (lf 24740957921293) (lf 140200551866543) (lf 70926620958785) (lf 15033172052)) (node (lf 972865490711134344) (lf 1695943) (lf 3359067) (lf 972865490711134344)) (node (lf 55528894341157) (lf 53332555767837) (lf 85772107743256) (lf 55528894341157)) (node (lf 3557187605) (lf 7449960491) (lf 819252) (lf 3557187605))) (node (node (lf 5435957257) (lf 1597507) (lf 3293455) (lf 5435957257)) (node (lf 85837127663780156267462668) (lf 46734814781461) (lf 3457383) (lf 85837127663780156267462668)) (node (lf 92919941079177) (lf 140202699612375) (lf 10201530392) (lf 92919941079177)) (node (lf 8120623157) (lf 1712305) (lf 139650191573046) (lf 8120623157)))) (node (node (node (lf 13221568645) (lf 35738222026797) (lf 7986798679) (lf 126456722931776)) (node (lf 46731190509573) (lf 127008023060679) (lf 3350935) (lf 46731190509573)) (node (lf 53328528777233) (lf 53332287348809) (lf 3219847) (lf 53328528777233)) (node (lf 7449468971) (lf 1603336999258325028) (lf 13892911144) (lf 7449468971))) (node (node (lf 1122313) (lf 106115691405495) (lf 115457138711704186634616894) (lf 13422755912)) (node (lf 6715326495144419672198) (lf 8560262142083443753096) (lf 3277139) (lf 6715326495144419672198)) (node (lf 123708011454617) (lf 123159866687640) (lf 12886007872) (lf 123708011454617)) (node (lf 12953460905) (lf 57731273498697) (lf 983084) (lf 12953460905))) (node (node (lf 86321394720901) (lf 7084410014100092207262) (lf 3285391) (lf 123159664394326)) (node (lf 50031738724379) (lf 53331750395977) (lf 3408225) (lf 50031738724379)) (node (lf 1368103) (lf 69825498701915) (lf 100065759117336) (lf 1368103)) (node (lf 3691405335) (lf 69826438291503) (lf 102266795671606) (lf 3691405335))) (node (node (lf 14027071633) (lf 811075) (lf 3244315) (lf 14027071633)) (node (lf 87971467526284) (lf 12544200348022960848916) (lf 3285391) (lf 87971467526284)) (node (lf 1044928033423917192) (lf 1843297) (lf 100066027552796) (lf 1044928033423917192)) (node (lf 4362510377) (lf 974931) (lf 13893058618) (lf 4362510377))))))
set_option maxRecDepth 524288 in
private def p2225677 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x143631a832f0c89086e12a821a8a17012c1738080808b011404045098016135a282c24d0cf5003e296800e89fb154c28244f78a6e13f2272c53f09ed136629a84e489af151c31344d58a92136225fc54f09ad12f62a584d48977155425f44a98a5e12f224fc53109750b162a284a882c70b5c0b1402d805a127a141c03d050509de2a18276854b0b5c15242a185ae0a82151c2d705450a76167829c85370b3c14d429d84f60a7214dc27b0535003600682c4800f001c162400b80160b12007c565001d1416318800e89fb178c00744f78c1e003a272c5c9001d1366314800e89af18b400744d58c56003a25fc633001d12f62cc800e897716dc00744a98c4a003a24fc541001d0a0e141800e84ef09dc00742818502003a000c49f0001123624f848c88db127c236406589b20192235c4d908d50bd628682f4894b143425444658a3e119222cc51f08b1128628e84a48033128400c448f8942123a23bc52108ed12e627284d4895f139425744678a0a119a256c50509ed121628284ac87b314941ec43498a4a0d220a2c5250289103e285840e88ef142420743d989fa0f621a4c4d706910bd625e82f488e712fc17a42cd89720b32233c4bb05990516242814480cb11dc032446188e6019200cc46700310006230800085530c7c15446af8d821aba221c3d30e2d0f8e1de86ea82c70a0c22140ad8066058a018c03101590bd613e82f487c30b4c1f1429384f20a4a1b5c2d307c1010e168836a805f00bc021429d806a0a7214dc0350535197e1e78718835b0b6c0d64051806e0142029c03700a50bae16a82ea818300e406040bf807202fa0b8c03b02e105ce01d81728caf197c32b437b85b20dea1bec2d906f90a9614182a485430a0c15043ed85b60fb2151c283054506c60d8819282270b64089474b849609ca23ac29f076108f623a823c88b31164000449b8a4a126a0d5c07d03551d2605d81ea8d1b0f0c212447f8a4a1a3222dc00108b611fa3a3c5230a1d02f605e81ea8e8b082410385588e8702dc1874741849607ba39fc3bd0c390d9e1b4836708e10bde17b82f885530e0c154830488eb11d4032470188221c0239ec327065a15c232fc327063a197a39dc415082e17b239cc6050c160d84301473783ee08242af429585020a5239ac3cd07ca0fe217bc40905ee0e72399c0b106211cc60c482108e5f0bb417d46d583d607a405986d48e5b05a40f4472b804e02a237ac4110de91ca6124824700e11c9e0fb82070b251c960de86b48e4707940bd472184b60974038471f816e035a38ec04901011c6e17683088e3305ac1f383b28e2f070402681808e2b013c0c0471381560c2225bc3e507610b0625b82c08d7707b40f581b30d751c4627683988e1f057c0f6470d85161a9a385c29907551c260df86768e0f05b40f44705884a13a43754703817607b2380c4170bed12ce25982c08d4f0e3c1cc4507871e0bb420f82fd0d4e130429285068dff02dc18946fd81421bee1ab86f68df30e7420482fc8def0c9437b469985161a6237bc28b06011bd620986708de702dc0f5468f813a0bf2065c0cb02f512d60b281e888bf0b0422f84b488fb139423e412b82561a3a27fc0b703d9133629284cc843308fc10c449d827606f4139447588ea13fc24e46f180fa01c21b6c36d06191bbe0b683b68377070c0dd80708ddb0b9c03841ad80fa06b403846eb871e0e6a221c2a507a20a821eac3d50731044e089834b06f50aae176830680ef0ab403b82aa8883110c1fd84408dd310a410845158802101c21f44c58a2a1312258c13f04e912060d9818088cb12c4160425988ca120212bc25704b201c2373c1f70bc11b9611085b48dc7087c2d746bf84a607aa120c2410d7d1b861b0843e8dbf080c2be46dd84aa07aa115c16904a2079a114c22b045216ba113c227043a16ca36dc24d049e01c236cc181028e060a36bc23f03d51b560b480708d231a4417e41b983720602369c69103b51b4612e81ea8d9f0fa403846cd87ca112a365c4f307551b2613a810b04d91b1e0b281ec8d8b092c22546c3801e1b06140828305751a1e343839c8d7f090c03844ed89da141426346b782d21ada35ec16503cd06ae0d586bb821601c235cc1b900e11ade12381e68cf306dc0b4818089070b5416b82bc88d311a424144e98cf213a235ac1b700e11ace29084e88d63060c0c0814702b91abe14a82ba8d5b0c7434cc2ed05f9130e34c84c28d5706fc2da46a98d061442313c627001d1a9e176840e8d4b0b8c15e46a38a8e190403844eb8a2a13aa350c3390cc51a7e0df83f8891313fc244469d8a46137234dc11301d511c603282c108e2147c25844e389ca138a34cc52109bd1a5e1ab81210709148e29285228a27145428946958932143a349c52909a31454268449788d2125a348c4c909291a3e09e80708cf7092c33d468d8a0e103a23cc1bf025209ca231c06508c611e2345c12d028201c233dc24f037e01c4024867a8d13070402481808993119426444f389ce126629284f288df149424c40f58002019422c851f08e1017607c80f500ba0374237845d8002116e22e845a8d0f124c342c50509d91a0e29084c28d030ef431d467f80ce01a412f467d80020b0422d850d096519ee0c08183028e05ca33cc5210a2119de1e7816d0301195e32a83210cad19d60f881f90bb5) (ReplayFast.packedGroup 6 0x194416a82db0d3e1854346c2030b9d143631a850d0d1919062cf86410bd207ec3284641858614ec3608614803f190418b8329003e18d209cc13907151dae122844e8ed3182c37880708ecf1c9c3b2c1f30be91d8e04e85768ec3082c10385c48ebf071c2fa406180c204c40fa855e80c301840e1827481fb0f14072c28b065205e2030c2750bd214dc07281bb04de044407e802100c1039629b85e901ca06ec13a40e581f6039427b443b887e069421d450180ca14023a9c27504de070c36d47178092034201ec03b007a0ed2386c2d705b60ed223cc51508f11c261e7875286cf107c3af41e186320782168c2d106cd151620d85448d77107c38b442d8bf61aea1a4c42d069105160e8814489070efc386401f803e120a0f1c41d03c508c622a82308bc70c742f1460f8c1e1c220b1c03d02c50a9601e82a4854700f4151474f871e0bb414c831b05160eac3a782fc8ebf0c6c14c82ed071e0efc145839d09ce13bc26684af09920c2415682fd015600fc04780d48ebb07641ce475b871e0efc1cd4741864a197238bc4cd09321c5c1844739837a043a39ac1570b7d1c7614582fc8e1708fc0f4460f841e183a384c5ab04121642150c03d054102f639480bd00e11bc60b4825103d107d637881f5041217d2378c5db03fa170204dc09b0df514c61df853087b306241ec46cf81760c52170c3bf071e1c2a157c2e1055d18b6145839c8c1707b408a81e88c0b045c18a43ed87da0fe2301c1570b6917fe25c84ee8bf700e401d81ec8bbf05a412d81e8818305f400e81808117022c0604235883208d41ef843c89bf04841ab84de8b6708dc051453b847e09b226fc4df0709078620d8361099a148c15581e10a8114e626c820109c9145616d82d9089111e603886db04e6043422641e3839e08dc0f1401f85aa0b5c00f82b488b7013c0c1410f809a060a060c10f01810636259818d08c1109e0b781ec872b034c00d80d6803f007c14a435f82fa01ec0bf4107820e1bc21a8c65107290b76112821282f30bf4204839880ab1d642fc875d00aa18240bc860508a2182c0df86090bfe14ec0fb82090bbe1584125874b0d8a04ec23c40558eb601520f7c35106be0e1202ac1790c0a01541ab860081ef0e4431640e1837a06dc3948071016607ba043c6b302ae0f8a02ac75d0eb217e430481f70412177c2b0808700aa0f141de85fd0c0e013c38440878c12104c20a84110c0e180c305816d016e1d0202ac1790c0a18240fb85df041215842d984250a1e146c2888519099a148c24b84690d06138c02a86f30c1205e430285b3084a143c26685230a36125c23485110d0614642718055010e04641c2835d089a1ce2043c6090eb217e43ae81790c0a16cc212850f099a148c28d849708d21444341851909c601540df875904e617e202ac7590bf21d740bc86050c1207dc2ef82090ac216cc2ff853b0a7217ec1178729049606f409d80490c161b3c30187390a820e1428a8383080a109c08d82dd060e1c74055805501a2023c0ed80f702a2056c043845b01c11b3e05b80d101ae023c19c85fd0dee18022d9c609064e180223cc4790d9d05e63ac85f90c1208242b081f70bbe1d7407785b302f20cec39a83c50bf905e609f85ff0a7605e4139875f0e511cd60ab822d0c1208242b083370676180c2fe86010516028435684cb098e125c342873503b51d7e02480d901ae0794044872b02f505e62ff853b037a06dc394807101661d540bc81e68ebb182410385948eb708b42d943eb87d609342254759840618223abc3d303051d5605980d68ea705b40c080d901aa042435c47518a8e144239ac40b07391ab6050828b0d59089e11385c28ddb1cd434a86ec8cf704c413a41ad849609bc136867b03591a561f28449022e112a1d6c69507591a7621f869d07091d3e25684c68cf704240f544df8cf6137a154c4e305520be23a6c0ab0232035a370c6e10615130e26183848e330bb4182471788120e9a35ac499074d02561a78355012919ee34182fa824b1c5c33d8729024a1ad41364717826a06f413a46f98d06133a375c39909db13b417c46a7898e1a1435346e1897213e2054c0d701aa04bc05446c18a5a07fc2544149835e05240c946b983821ae2349c2e3057d16de20d84cd0a460c142db843a8cf71ca4137434981be0d22319c3910a9118c61c883988c5b12cc1c9845c8c5708dc21e4629849607aa312c2750c4a09ba313c35d087d14263208508897b192400680070979178e20a82aa85930bec16482fc84f309f413c82fc868f0bbc1a382fa86930bbc1a7835f06910d9621483650bc512a62cf8007001a002c2544625849206ea307c2050bb5178e11d843e8a13001c28445c981ba0852292c6150a4916de14b83db07611666156839d0d6612aa2b2c4c70d0a0e722aac4f10739152e342839a846310a411885408a5b173c296454982a60e6a27bc5e9001a001c00584f68a8f1acc1cd40a38852150204ac095014619f22a2c43b0d260c122a1c34f06aa0b022a0c41b0dc114c61c783aa8a5f0f2414586f881ff008c07f451d8222045c1a64395800e14720a2c187072a051224fc5bb000e127a25ec00b097914b6006800b000e1362292c00d0016001c2724521804613f228fc3d700ca14041b5449f8016003424f4509801a142228ec00d001613f207ac18501e9)) (q (ReplayFast.packedGroup 6 0x29c26c452f82da17ec3058330884705b42a0822f03d1044e08984230a0b171424fc2070b2d108e2108112839b0d8438c4031839a00c2210c203041616420aac37b0629025614586b30d06055404a42f78406136204ac39d044e14bc1c883930129089e14586b30d060bdc37b421d844e087437141138326044c310440185420fee0b683cf076d044e339866908aa0c5c089858b07f61a841b082ac87f705b427f833c822705b427f8553067a013c31280b30246044c06842a985da149c295868309720aa21f5c0cd01750ab62ed865d05da0ff20c9c56b0bb5044e05280a7084e13f205dc12f056d00f605d808d02261b3a00ec01d00560ae2009c013007a143420984170be6064c2ba80b70dea18a4009803d0826080c30f402f855a01dc01742cb879e0ed201ec3eb0026105c01e873b07ca063427b403d87f600f405b85bb07d600f416583e5031a12a21fec0a109bd00f616583eb0026105401e85a287f70fac0c983fb093e158a1fdc2030025062e003800d03150fae00984150822064c38085790cca0b2c2e785ac8597081c00940e18406188a025c16d03cd004e0c980130aee012c286866f0832108433985f504961bca03dc16d01c1012e00981930aee012c2a983eb04b20b2c127807b0b560fd413a407b80f60bfe0ba876685971b34025407b8026127c025c1930aee154c00983ff080219cc20e841b0bea198c05b818f0c120bfc2df866d0442055c02583170672197431f828b05960b6403d869103b5012e0ab8013032615dc20e85f50836198c0c78609044202dc17f855307fa10040f580d701a60b64024808f009616ac0ed863f09260f242a542ff8aa604ec16c81ea80f7023c068807b04e90b2e0c98577083a17d420d86f30cc5096609d812900e1063e05b86d6831b0ddc22440138bd2004c2fa84230cc61084282866e8317002c00740138bd2064c2bb86210ad618e405b81ed002605940c985770c72173c33780b7062e0ce419b865d0c7e19a430a81930aee0ffc024818b0b1602841ab82fb099213bc241866c831704bc07cc0d10107029c05284fc8027064c2bb8639016e185402480d7002604f43344013832615dc31c86150b9e004c15186fe8027064c2bb8639016e013c06b86dd0c12087403e801302961d5a009c1930aee02dc02780d7025e162c03e80730232035404781650aa218bc32783ff07f610040ed8491092a126c12c84c90c7613f42cf8083045e1974109821106ae037c06d82ff01f20b2c009818d08ba062c0c784708c77013c01387568c73064c2bb850d0aa618ec05986388c7714342a986d10c73185431ac0490c4b0cc433b416f82de0eda30ac5fb05ae0b0a251c4a306320c9431c44a38caa0c7c31b44a18536128425145e98bd219cc20e85f48bd3064c2b586730aee106420d866f0cc6173e0b684fe8b7705b40f64395808e0e5406a81ab004e05ea2b5c62103ff07fc2d5439b814a13920c9c20903ea064c33982010c4215ac286824b0735167e3a484fc8ad708240fa860f032619cc100862104961c1a0b1c3b902c60eca28ac3cf07ca0ed2286c50d08261054330450d8cc6107c337450587ca1354224439b89aa113201ec3cf07ca00f439d816d0d9a0ed434a825b05420cc41cd44d586ee0d42258c0070016003426a43cb87960f1c31d449f84961b32162c00d058906b60d686c4807700e401d81e6885b057c11781e6801300243b443f580121c921f1c0090ea5041e004810681c3002407040bd801202f2092c00902490e6e00486ec86bf0024384433180121ae216dc0090c49001e004800680170024005400d8012003216cc0090e5106ae00481aa85af002439042578012095a16ac0090db50b0e00486d4856f002421641bb801206ea095c00902550906004824084d700242824071801201c20c9c009082208043108193083a17d42fd84190cde08142d5816d03d2091c345860b0e4a09d20c9c4110cd2002420882050b561064337841b0cc610742fa826b0c7e0cc40b681e90bf60ffc200865d0cda02740c984cb092e0804310870b0e5218241e7835f0b7e052c11081da84d70f4414f86ee84c301e402841c580520ada0cac0ab03d9064e145868e8293028417d413985320c12075c13104d501be055830a80db02bc0f640098ca2002410385ce80d71acc241401f871e0a6436584828013167c328800902be16ec16b82d505b20b6c0758615037e0fe432483bb079e0f4c3268635071e104c2e7815707c6139c24c83ab053207dc10486430bd215ac05b8314801316ec00482c3097a007c035806d0bd218540f885ce80db01ac037806d0a2a09840f4406b8eda193416a82db0d3e06fc1dd83d30ca2173c209838f05b6055c1cd86b30a2207dc10485e90ad61b1425886530c8a1144286401f8b9e007c30a8651042e08fc035401f84061942004c2c300de127c25e819503260524004801e81d71a3432840098ca2002430a84530a2a194a004c009058601b416a82d905b61dac2e7865308a2191409c80eb043201ae0fb85e8803f0b6416d86c10b3e054c1fa870d0c9a1904359851100d61dac32984190ca20f0400f842480d701bc03582d505b607141fc464187c619421fac3f50c811b06360864d0edb0f3c38646c18d820fd41e986510b9e104c0ab83e30d661444286820304121854258856a8d83) (q (ReplayFast.packedGroup 6 0x19b4172c3bf0e9d07162ed85d90b960c741824089825607fc19d804f0eaa036406b807101120b940e28640860b03fc1e1829908720eb421242ad8aba080c2bb42ab815e07aa014c7590b85006e00d80290d250946128855c83c710bc13281e28463182c15541e38462078c128c20d0bb508c601b81e30ab906860d083a883c7078c01b80f38ac60824310405780ae03ca10bc28f0601078e01b8203040215da0cac3330e7a15b20b1c3c507a9044e10185f481f7035405581e2806f03ec2e28675006d03ee01b81f103ee188201bc0370b8217d410185e0812b0c9404a40e788aa114431040d381ce03ea035c06b0a2100de01b85dd006e121a05dc3210632197201cc331038202cc15b8754806f0c140c98039006e18842e284510176173c30c83610642065428784250ad6013c0698583042e185a069c53f01a602cc31240bb8b8a11440c980390c3e02ec30c811302c6160a10bc32106ae108c26084c5099a13842f1874d0709058e22883210c3a0ef421285110d06108c30b411388a20d8419080ff0c22013c069861d01560ef4212850f099a178c30b40ff87860a6410b40d38a261b1c06a80a709c902ee30f8039016e1bfc06982a30b06013c06b81190622185c30e835d064e0d5c1de80a9870a044c2124037832600dc2fd85cf02da058c30581e9036a18d40384037832600e401b85db0cda02a415685fb016e134437f831103d607b4151811702d2013c03880d700fe01f42c340a98cda19bc2fd80d3054a198c05d804f07a602a422086ae81771974297863e806f115401c803707d60ab432483bd071e02dc37f831103da0a5c1ae815f04060eac2e8857d09f20c9c07f403788aa064c01c80d30cae18e41f58037084a080c1de85d8806f0d84152850f099a148c1188037009e02a405580b30bc6180437884df0d4502a605d80d6806f143c291823107d60d8422a8605099a17ec1de863700de02ac14c81eb0bfa094c1288071029200dc02480a50151034e26880a50a4100de069803701a918de2f1830b053218da26fc3d309bd0ab622a852906c20ab4324865704060ef421285d10afa03fc28c42ad8cba0c64156458787a6060c15f80270529085e10b84248a5f1cd41b345298c72198a290c0b709a21bfc36380a70505144e05780a501a9085e287806f899a01bc10b450585c20c7c14c86e089bf0b9c15e41ff83fe10842ed41ff884207fa069c0d501a606bc03c807089a302dc06a80d300f20ada156c2ad0b1512b61c785d6807300e42ee8039090f188c101867288b30f4c19886d8888302cc02783310302060c0f2801d05ce0b0a216c2030bb90ff605284be87370cc40c0403980720c1630d852f0cd10aae198817a8457116424380ac842f148c155411389c6146207fc4e30d2d00f61e186808073044c01c803d06ba0d8430c80b706720a8c18a403d8072188422881130c3e00f405580b70c2e186431083170bc61334287822a807b00e431085c50226187c07f8583007a085c30b42ab899a12641828405081210fc21683aa842f18643108451062e0d5c05082ed05f61a0c288822a807b00f430b40ff8072185c01c862108a21714089861f03260c5c01e8619067a013c115850f0a46085c11786bd03ce05a407f422b8e7e109207fc53f0292139405280fe842f013c29f80a30bf208ac1e981490d7e0cc4358403d88a2044c30f8317067218441e184250a1e14442918683007a08bc0f54149808e029c07fc0f901a2048c038403d82260ce41518193062e10fc31384290bf200f42c18357029100f62fd822b0de6094c03886c701f200f41cd4039807203fc32e41a789a612b4298866c83230efc33640ff8072033207cc049025e0342066c2030ba100f60538504807311540c98317007a013c07c80ab007202bc05980c9019a0ff43508361055a0aac2c584d10a5208c4304844100e205a412882170322069c27e80ff02f5110602783d30662142c36c852103050ff607c80ab007a0ce422a8113062e19241fe850f099a168c31c43fd884a0ef41f5c2030bad0e9621282f7877a175a07cc193007a013c22a831705ee1a841b082ad0b1607b41f5816501f10bde0c981130672013c22a831703da059417b86390c920d8417683a501a2023c26f86de874b11540f5822f06c20bb41d28119070a0d5c36f43a589ba138426685230a260c1422083a508490bde1f580d1014a029c17b403d8226064c31d803d011e0cf405b82a3062e07ac11783fd0546192432684550786109428785110a461a0c31382fb05fa0d5c14585868c4f10143138314807b044c0c9863b067a02dc151831703d608bc01e83fd8bb6162c32183570242115434e840507f900f60c9833d016e07b40b28113054600f431d831705ee011c06881190c921914326c2030b95192610185d88c8b11541e184250a22146435984e30c8a0d5c24185868c8b0e14321c35d062918ee19e80b70c76029405381ed02ca190617b84fc8c770cf415185048c0b1764101866e8a0b02dc2fd81eb03da0fac0d980d10092181403844ed871e0a2c276839c8327064c21085048c73080c2e941af84a2079c0d782168bd30f1c21245a386c2178a211c35701421cba0cac61906c205b42668523084610140ca83068ad718441e2861c8a5f080c2ea41138226173c0b6833d009e0f4429781808a97) (ReplayFast.packedGroup 6 0x1764103866e8527181c11085bc817319bc2ec80b903ee17ca05cc0b902bb15d42ec82090cdd040e173806907a60fb205cc6050c3e06fc2ec80130a9e0ff412582d9048e09241628049017218f41e987390a1611640ae40b98c0a187c1fe824b0ce208fc3038429017216242ec82230392153c16c8073045e004c325854d05260eec3378451065e1094287849b0a4608440cf81030a3e10f2149c0b90b121764302861f07fa08fc30382230392153c16c80490026092c12382c5037e19ac1c2818103ca034404781db092a132414943fd8c0a187c1ff867108020ff433744018a9e181430f81bf009e0f4c33c825904e50576011815c87ff127430a43fd8cd618f41e280c7017216242ec801308a21094288868305271bf432d40b98c0a187c0df85d9002604c41ff874b0c0e19c421480b9077619bc1e98451054618f406384250a1e148c07585d9002608bc1238541087e19841ae80b70d9e1b1c14940b98c0a187c0df854f080219e436c8181081e0b640f280b902920ff2207c6050c3e06fc07544018c0a187c0df854f00920b6407543ff847e03aa1b6c5d90b7a055c335430d84ea09bc12483f48037078c00d4293829212fa00bc017052505fe02783d102fd00de009830d06da0ddc01b4025804a0a52189c013039210a423f40b181620c4a1f5c27504da04ec12040f58852084c37480db01ba03d21d6c2d904e50e6e07184f30eb50e56214862a870b052c0ab86ab030501662b2805886d3180c18fc68703b50c1617383f884770d8418541038476084c081843e85cb13a41d0423983d2110c16b40f381e617120cfc2390422067c21e42cb85961882170c3cf096d0b2e1658597041e158a165c20d04161562162c13d04b200da156c41505320f0c1d5427b85a614041f0421b84f609f418441b18362086a154c16d0a2909fe0ab875a81fb144434186b301f9097e145871081d31b3c074421786aa085a128c10b04bd013602682b882c309540f4414d86ba11320a2c14d02c2051211ac34b0d3506c60d8844a846307440c386e8844f0f14191842484030764066801b83b2104400d41d983c607620ffc16509f9078e061820104a107662ed80130036197201ac03500660eaa0ebc48d0a05025e27384828033025c00c41d5864a089a0e6c3bf09d9007e20f801e83970c64211412b863204aa04ac3c9012900661468018838b0c7c15441958bf608c20c8c3ff0c4d03de13f80f682df107c282400380060e52004c5fb0011007e1df801e8293000c0a4412b88360732087c41f05c9038e20f82e0818f0cbc3a040b982761c5a05ac37f03290226176869909820a64266871306d1016618d86988083002c00382c4803301640ac804100321552037c4c70d0a120a025c3d3066200e40b4817c807702e4071808c80730f4c198810f00e100a625a859e803700a4229801b0cea17d200dc02908a6154c2bb81e303fe006c01c803b0676013c1af403b83fe05b42a9816e807305b42a981ed0c16031c312401b83c600a422981ff0aee006c01d863f007219b201dc33b009e0c1406a80b7054900e601484530cde0e3c0f185db0aee0a9c0c8828b00760a8c0ec81d7073a139c34284cd007214a419b86fe80730bb40e28433081d006e04781e30052114c0ff85530aee19b401d863f0676013c1e9801b00721ac201dc02908a619bc1c785db0aee0a9c0c882a300761bfc294829903aa0c6c34c84310d6a130201dc38f0052114c2bb81e3062e0cdc29482990d3213042668499038a10d41d34029805219d40444031816a035a014c03b03c60ab40ff8031040614d40e5816d0052172c19d83d1009e060402580b3009e0e6a025c04b0356035a014c16d040614d40378029016e1c0c0258427072a1362014c06f06520a9c0b682030a6a078c29482a10bae0f14155850f0a221a0c34c808f046a10a401486f1001204ac02480d8846b148c21e83db0595072e018820303fe0ab40f181cb0b960cec0278235016e035c09e82b6846b013c0f1833b0709072e01882030bb20ab4153832907860a8c212850f046a072c37f8528839713340e5423580620f0c19484250a1e133410182ad03c60cdc29481cb85321c6c05583690bad00c60ff82ad006205b42fd81cb0c7e0f4402781ed030202cc19841cb8bf605b4153816f83da02dc05780b305420f3c312816f008e1902037c2a703c60cdc200403183fe0ab4018863f009e078c19d806f016e0e12037c55303da035c0b4812a80630ab415382a30bb619bc0c881cb0dfe14a418d829900de0c6c01841cb8bb60ab40f18317066e14a414c806f03c60ab419b8529062e00c62ed866d03fe05d401884c109ce0faa018c38f05320bb40ee84990a4611fc0188531046a072c23d8489015901be21b840309320eb40374191832219ba21bc4c109ce19b41f5c38f05161d7434c436989321c3c29841d586360a2c0ea403185da0774266806f08fe1c6c1b4803083ab0d9c0ec81d487ab02942a541d583aa141a1d6c437074d0e16152830587a61a92155c32908490716176831b0271069e101855c822713d43598398807708cc01d80898226170201dc22f055a07a411781ff0de614a401d81e302be05940b68169054a02240e282030cde18fc182816d0cde0a6418d803b02d204ac0b2815f055613f402380d10156069c38d4305811e)))) (q (q (ReplayFast.packedGroup 6 0x36411980b307ea1d2c03d80cb004e08cc05983f5015e02ac0a58663018e13f433982990db208ec33683bb099e0e3c2a3425181660fd41c942338d6e09640f380d706b60a9c19e41e7819605dc02482d903cd0786350863e836f013c19d80d6814710943a380a28197090c0db80ca836b112422682d704ae06d4128416782ce0b3a0dbc1b704b1005e0fd801703ee164200bc017046607840fb85c483c3005c1178233046e07f40fd829b0882078214dc563083615620f0c595083617e20efc12b0b8507162ca85610bf216040df867a825715742c884410b89005e00b81fd03f607dc0fc832108a215742c885c5097e105c1d2401783ee114420b80170b9604ac287849c825707dc22881f903f607f42ae85910976171200bc1f703f207ec0fe855d0b22171400b8429096d005e0fb82a7082e114419084c50b8e0bb41b0854103c2149c29584c109ba143c25c84250bc604ac0ef829b08ee129c00b834f06aa118c1c885d6802f0bb40e284a105f60be41c18397058e005a262c1f70ba112fe28784bb8a4616cc25bc4410b85127611385d6872704fc139435b837e12741364353865e1092160c16d0e1506e6171813306760e320b5c2090ce502f616c872d0179000634186b3000103961c280b7058a0ada049c16b0371000619483c505160e6407283a10c6210241c9801501260be4000835306b60b020d4c0ab035100ee05780a501f200ec03844b3814e029425d444f8166034209bc13700e102a61e180a882430fbc22741038382040a054c35d06e6115c1978121015103fe191845106c203fa146c159051a0e7224ec2d90282090a043c49b010d037e06e80df091104b6096814100e112360ec837b841a080215ec2e3057903d61a5837a810f021c07a4489810e19f207bc08701ed08f6043823c88e3021c2a14465810e11c222fc08708bd118e04384648583021c1604461810e118a032c08700c910fe04384b285a3021c23042c98ec6197213cc27905da0b24168441d8a4a002c006800702b9091e12382da883706fc1364419825a01c21c3c2e905a908ae1c4807f070d021e04385cc81eb089407a4089883e022207fc41901fd067e214819e812b021c04a4033806608aa09cc41f027108ee20d823a836309540d8439587a612221c5c339087d0dfe20e8394858b01a4162433d86fe0cf21a1c37f06850cfe1bf833e85d70dfc175437b86fe0dea1bec37f06f904561c5811487130e2408a4387870e04521c6c38d022904f609e81148283050408a4127824e0452096c12d022904fe09f8114866f0cdc08a4335866a045219dc33b02290ba6174811485c70b8c08a437586ea04521b8c37102290dbe1b7811486e70dcc08a41338266045209bc137022911060df83ea859f0a7c1d84087859e16743278087041207dc10185690bce184c03dc07b08810b3e103864e810f193c043838f0c8d021e2dc8647077a004c167808709e912260df871485a70c8c09c42cf859e0b4c1d344878412080c2b140cb84b205a406586b688831104149447b815e1b7223cc3d308b50aa61548427009e0a8223ac16d08860b642194247848e116609481ba887f0a7c05843b586da112210cc3cf0769045608a85d4820f14ec11f821904de06dc08340f5846203d208ac1150c36080c33441158cd2082421f40bf817e04540848270887f19a42b8843f0b4a07dc2f78455837e091e16d826d048e0962220c43300920b621ffc24b07fd10fe103866882ff05b40bf430d8446076a0d4c299083e1c6c2ff848280fb09bc0d4810900fa01c2121c243061904961218124881f090c20742c584860b1211cc24304710fae12183ea8873090c22c4039848600e2025c243009506b612181ac80f7090c03d425984860962213c243084d0fd612183f487c7090c1f141078486041a05ec243017910de121847886bf090c1af433184860cc216dc24305b50a061218280886b090c36142d984860b620d5c24303550b5e12182d684af090c12b42d584860b52161c243058506ee12181ba8483090c120426b848609aa038c24300e103d611280f480c31784030857e8747099429c41558dfe02dc19b8154809b0f4c173804c85c30fa4126844e82070e8c08140b985c202e20bfc17f01710aa615480b887db0e8c1f644338e0e02e21fdc3fb017101ee03d80b888630e8c28644278c4a02e2211c5bb01710ff623a80b886bf0d7c05c43e78b6e02e21f2c65f017105ae0b580b8875f0ebc05c416782ce02e214fc29f01710f461f380b882db05b405c426b874609aa1e7c3cf01710f361e880b887730f3405c4173874605ca1dbc3b901710ed61da80b887670ecc05c43b1876e02e21d6c3b101710db61f280b8854b0e8c15242a387460a8a149c6770171090e2a9824303ee14d2121c5fb0a6d057600d84d6817319bc12180b90cce181430f815d027e0e342ec854f05d20a4c0fb83ad0be50a4e33786050c3e17640df82070b51090e337836d04860ff42d4424382ba181430f80b90cce04fc2ec854f04ea09bc1fa824305250db605c866702ba19bc2ec82070b5207dc2f9865b066e198419d863d0c0a187c09f854f0846181c0e481250b1202841b681db092a1324356866a88470fac13781bd0481103e02780b7070a1adc12c4401849611321c2c3390e3d02e605c83850b510ff610385d8870b) (q (ReplayFast.packedGroup 6 0xe4038801d0d61007e2d580030cda16fc00f815f0bb6038c27a86b304fd007e2d580290c42076433980030606007c06380250cda10c42df8609043e154430a81ed03d201cc02480ab045e06540a5802103920efc14c839b04fe139c24d84cd0d760c2418581a3080a0d8c398827a803f000c18182a50cda10c4014862103b219cc01d863f003e18540f6804905d202ac0ca806b02960c5c11d403d805218840ec86730d12185201dc3d30079007e0af866d0006007c32e4025805218840ec867300060c0c36e86f108f6058412a80250c2a02ac059815f02ca05b402381c1054a020c31f805d007619b202ec67304aa0ba409e844d0362020402f823480770764339814d02dd0076173801c804b00a431081d90ce611ec0ff8160804300ec02e813d0092019c06182010bba000c2e885d706060aa419882e9054a0204012804d0b960c6c035802103520342010c003011e0324010810f0d8e13640af806c80d704f41c6403d809e0cec15e403b8ba200f406185db040200ec0f2807a807700f405784b509b201bc03480c3007a174400185db040217742eb841501660c0c15482a5077a00ec03585cb01070134015803880f7177401e800308ae175c20a80b3060608e4154804500d6089a037c03d016601c406182010bbe177201ec03d03d5017630a805c807b07b40b684ad03da059402e82d7017617441ab816d02be176c00185d106320bb416b841f06060a9401e804500f601bc288407b85ee00ea037c68305f20a14026403d883e0ab41e184990a1e00ea001c083016e01bc19c80030546108a001c083000602dc18a803d011901762e8801b0bb900f601e808300f6017201ec083016e000c3638641010602dc01e8149015100f604180b7062a02c401e80030186096c100842c8153020c05b83150162017600180cd0006020c05b831501621b7c041806f0672000c10185cb00ba0d5c00182030106006c05b8315007a177422380a902da0eda054c413015102c60418003011b076426a867280df020c37f80b1010613fc0b6806f016e0adc03f812f09a2033c01e81ab00ba000c36382a305061ccc0658413011a03941dd844707f1032e04180b1016e1b1c141873300de134427f816d056e01fc047815f007a042c0d58003019607642ed86730dba111c304866d01aa0eec1fc40d5871e072400982a3052e0eac27d849703b6052c02540b181061bfc01e806f0106134401384ff02da042c02582a2811b0d7420984570076146406684e3064e1a5c36f406f807a020c05b80d7009e012427f816902da01bc038405d807a020c05b833709fe05a40b6805d056e01c40db806f822e0a8c3a1405d809204f406b403d8de6020a01dc457084a0c9c0664003810602dc21180d508aa020c0018337007602dc363803d09ca185c2e2805d0c22029c2c1806f0df9000e22a8083016e1b1c01e84e500ba18442e2803b0c2e029c2c18027008e035c37980030356042c0b4816d030601c41dd813d011a035202ec047070a00ec01386f3035611e201ec0830076023c22a85c50026183429e80cb016e1c0c052815f02da160c30b803d009e0e1419c80e502320adc05886dd00e604f414b85f906ae1884193861d077a0e3c1d584fb09ea125c2348683017a085c0ab815b02a2017201ec4550106171401d8617014a160c381816d0c220a8c37f83370c4200f4046861c81ab115430e408d85161a9c37e403b816e1b1c22a808d09ca1c0c3a484d102d205b419c82a30075023605b804701a2023403482b6811b115405b81490b06115405b804701aa185c2e280a1067218840688013019613fc15b816d058a00f436e85f90392185c308861d071e0a2c1b4403b89a20cdc05b803b011a1b3c088834b01ea1b7407640cb819602dc22a85c5002603642fc86f30dba1bc40f68253045e188c0b6807100920b1430b80e501a2035c1518611011e0c5c19b862101ce00f4155850f0a22148c34181910e3a187206cc0cb08aa1b92065c21d045202dc37982530de201c402486dd0d8e02ec00982c501a2032c2c2801b0b19032e05b86c700f6029c0ae84b2817715f41ea80f88107174c33184550406186203dc4ff02d200ea022c4550c9a1842011c023008900a603d80cb005218fc05d8147010502ee014863f009e055405d82d903ca110a05dc07b005218fc027815501660fd4075407b819603642ed866d00f60e3c014863f081e198c027814b0b1602ec304865d0e560bb40508155017a124424a8313099219cc0e5824b04a102ee06580d9047e162c014863f009e1cac0aa80bb04ad055635b825901a102ee014863f081e198c32e82ed0bb601ec21880ab04a202ec1b081cb0df20c1a0a3c14707290366014863f081e198c02780cb029602bc2ed865d0d6e09640db80d1011e02942c581cb0996125c05e86d70c1102f60e4830c8053032c0a5807b054e0a8c06c80b7031e1adc0f386c70c12096406b80d1062e0cdc04780270c5e154432e808309fa00a42ed858b0c5202f4367822f0492004c0e4822306ae19cc039815506ba076c21483450922125424d85230992084c222830101b60f741ef828708c90366065814b00f608cc05580d9062e198c218866d047708ec32e425787fe19ca11dc2990e3617fc1c783bf0c59036612b80d9027608ea12bc04904770b6416140d986b6) (ReplayFast.packedGroup 6 0xc7c24a840909921c7201bc157018e006c02980a1045a016401d8317064e0c741718619040e165c00183d3009e00dc0e382bf077a0e3c142831e8077081c00d80a1045a01640ab859701de14f400981f70bc2000c181803b08a2072c1b08025016a130420381c90236047c29180d10a8100ee027833b00760a940b6817f06be01b4395405982ae18441e281f70bc2081c2cb80030606016415080e080a7031c00d806300a60c9c19481b90c21014e063801b011e114403d861100a6127c1c783b90812100c06380370c3201941b080e102da0a5c1d983db0a89014e063801b011e114403d861102ae034c0fb80aa806f0ce414f8053006e001a069c45102ae004c1e387510bd102ae00d85e10b2e000c027830301560a940b6860b084d02ae06180ab077a0fea055c2ed08a2006c00984250a1e144426683130d66168c0e2839d01560a140d786bf01ad023e031801b02ae030c09981b90c220f1414582070b2e07dc2f0800306060bb415080e1073a0164273808f06260714069852481c30e3c1fd407b85160f1400984250a221acc03d40c7818e19ca067c33900a5031e06381f70bb9031e2fb80e3003e038c2fb80c701c21772063c265019e031a071c673040e177206fc3d3060903661e2835280a70f340278053071610d2031c57d00c6160c101858a81af0134038406381ae018c2ab858b041215f2031c57b0b161154031857e81af162c103857c81ab0ef4209870481a310ec11e40cf82d61772065c0cb07d6070c12040cb84de11641f540c5818a0602041c067009a020c14a4085810a11ca063c6230af211542d6400f801a003a05bc5e103c6157a007c00b000e0e8c00740598516016205ac35706c2031a04bc3270642081c04b81f7016e17aa04bc1f7066601e42af40038bc2000c2cb407780ee157203cc57700df01bc3a2855c80df15cc0d385630ada01fc05a8097020e06fc09285610aae0d5c12181ad04da04642bc822f05b2114421480cb00f21a742b3834305260d741b0806f054615bc0a58723061d032e081847480ff008c2bc82010ac61574065835b00fd032e043855c8047062c1b78577004611241f7806b090d017e0e4805e812f104420984150af215bc1b6818d031502061dc83fc8047033c06585db076a175c1de85d10826113422483db05aa070c20085c101a2172c0fa81fb0aba1644135813b00920fcc04b808101de0e3c24c83a902be008c0bd40d1889a10041da85c10bb607d40fd855d0b220f4c13540cb889a15f406580cf80421712065c2d5026a0f8a010c5db041a15742ed81f9084200842e040c9801a001c0058282818f130c0e540c58db205ca060c5d7078a172a057c1cf046e1ba203bc5db065a1742032c5e10c32188c00b862080c707dc2be4035835a11540ba85790bba00ce104801e80230a64191838f08260f140198159017603042cc84f10d6600442478511084a099c0ce403385320c8c1c78413078a00cc060839d09ce13c427786b303f2082c1068499091e12bc28880af01c610940a18267032d00ce14c8323071e104c1e28153029e00d401984d3090a07e410680ae806b0e3c1e281128067053c0a9829906460e3c20983c501c60e9c0d1803300ee12ac25786b30a32058c212845303f20f840eb80628067038c1e2838f029e054c0fc829908260e9c0d180350646018c019848b04fa086c0328105027103061c78413078a0e7435982690a22089a05dc3c5051902de00185a08067104c14c83a7034600d4031803309160bcc0328309020a0b4a058c1a5034102be031802f08d6122a014c0290be902b6112842905ba08c406f40a9824e04da04ec5e508aa166a04cc07f03ea1572046c0170b81021e30787450aed01fe0fa87370aed01f600f85f480f7055c1d0403f807e16c42df81f70b5d01ce1f7844880df0f141a981d50a21017603e826c807f16bc01f805c80d70b84096811480c70e9c1d581a3015901762da85bf040616ba029c3cd02cd00fe2df8207041200fc2c7404785da0c641b083e6807f11542ad401f8b56007c0148047007e018c32e85db02d215dc2df806b00ba092c029406b813a041c30485bf00d604942c58223039205a4037874b080210dc03c818306a2052c1bb80250cc501be04e81070c1216fc03581250b1605a402983ed04e601fc0388109021a19b41ab82230392055c05e8025092a198c26486f7062a0c44158863e80d707241dd83d30c7e19b41c7828b00bd014e33981070c1204942c582230aa218bc11782d900e6040c029863e80bb017420c827280c700fc014801f0b56176c32e82c903d208fc30481c905b2110c336863f071e0efc14585bf00bf08840ab831e80bb050413940538cda02640e4838f02ae0efc0ed8019010e1242011c02300c5011e2d581bf007d010e1b88114807f007c2bb81e30c4100f624a849309921a140bc40298b7e16ac00f85db00260f3c0b685770aa2197416481e30c420b0423a81bf0c1218fc0c0817d018210cc11081c9065607b401f814b00a608bc12580ab03b601cc3398491092a10a424d852308fa13241098211018a04040c2818908c2136c281836b087a111413c83470702010a00fc5ab003e05b41e7803c803f16ac014862103b219cc0018303054a007c31f804f07a600f40b4801d00ce1852012c1cb01421b4a00ec3d30662))) (q (ReplayFast.packedGroup 6 0x4aa006c07b002200743088033001a00b2029c28b06ae0e3c24186eb09ce13c427784eb080a0bbc178849b091e132437d809f00aa019c10a821100a603c406d80b1029e0664039806a80ab016c16f82cc80a7066c0788214801b18842e2807501420194006402b812e035200ec0110c4200742b182090b8900760c9801d011e008404480c7022e0f94038401d832600442e2804f0c4200ac0068303054a017406880cd01260074060852480a31204062403380221714029848700f600b401f80110b8a055c029819302ea003c0fb85e100060c0c028861105420cf41b3803280a3064c008804f00aa029402c82a500ba03340498051089e007202ec193015602d400e4059804202ac213405582ca182c21c40118022014e2ed8621032605d40f8807c808b01142f2405181c2018c038404d864a0732021c0550b8500ee05981ea8073023c1e783f8806705b4053402d8cda00b4008861c805b19b403685d6802706f4009402b80ea121a014c09d0199008e16f80288043023c0664017838609ca009c0b9016e01c2006c0110dcd002e002808f019a02e40dd80b700e2039c04e80a3018e003c00680a9007e0a8425183ad07760f3c00580070cda18fc32e85db0b5600840ab80590075002e003800a801b001404780cd016e0274064800d075a0edc1e781708017182411085da800f1c9c2c881fb0b8100160028013000e06fc00540078026001414f80070772008c1d9801704ea09b4073810b03660b6412080d6802f003c0dd851d00ba07ac00b40238026001414f8007001e0f441d783f104ea09b412c810b01a601a40f68022801709d4136810b077200ac1fc82b30106002a015c3d1075e110c03840238026001414f800f002f005c01187270119002e17383f70015008e2f681f70ba5001600983b9075a0f44002825907e209d2002c02b00260ee41d683d1076200140df802302ee1b2401c402380260ee41d683ef076200ac00281bf0572008c14a400587a20ee40b88005052a0fc41f7827504c20ae2015c24707f6183c03c400b8d9201c2003c00d0016001a010c75f0bb5005e02985aa800f001c00983b905060a0427e801701020b3c1e8802102e201340df80cf00e202fc18a8117021a09c2010c24707f600840c5401780260ee400784b1002e13dc12383fb067e0ad415d82e700a100a61ac805b0512119a011c02b030500560df80408027003c0198043002a008c228803f012a003c0098029005a0f1406c815701d100b62d381bf008208242b940298026028401685a7041207dc2b984550be1008e33685ab0052071c0df800f0cba0c94145803f005e008c02082c8804700fc0ab8023008f071c0ed8221003500be0ab80a10df608b436940158bb6005400780330ba20c94208845100fe175c07e8424805b1bec35480d8802b17440218033005a01fc0078325068a176c2eb85910a66171c208845105160f3c212850f0a22146434186b3095e0e843188399002a100c204804705f20d5423880f7087e11b404884a5053a00ba021c0330086032c2e8800f064a00fc2ed85d7082211440a985e901d30a2c172405980b20b22065c207040a15dc0f982470be900ce2e5863f041200cc2b3404181be09d2016c0410a5a00b428440958cba07dc10485eb00de115410385a0805b12f4009800f04ca03241a8800d0016001c228802d04ee03642888683012a1bf425483fb00c307dc030401b8c12032c00d857681cf0ee418240e58a921642053c08f0431029605380a509c9018e0918062814f029c03140e3826a018a070c12f00c5037e0988062814b029403140d7885e098a069c42f06f9031e22480c681a3113406340cd8896031a060c379018d02e612780c6816f093406340b584b6031a055c25d018d02a61bb80c681470914063409d8496031a049c3e9018d023e1b680c6806f105401b408b88560f6203ac01100e902260e080de81070f3c049407f8182176a021c3cb008501d62e2876103ee000a018c303054e013c0f0845b07ea04a4018407380ea0aba036c06d03ee17c410384550b4d01b600d857280d70b44232845d0312074c2e44059848e0bfa029c2ff0bb5010e31f83c90cd900f63198488806f114402c403383ee081c04e4023807a125424984c90d0a014c1cf400f804601fc30781f506b6003a011c00f027e003c011827503760fdc021401b840a00ca00cc40b03a6074400c845c801f003c063806d06f600fc00780c7003601b42e28617006e082403f406981160d32033c18703121222011c00f018e008c20e401b8c3a006c32c402380460d42019c03303e9008e011807f041214b2011c52d03ee081c27b84550951003e007802306ea0dbc0dd83510a5a082403f813f0e9607dc27b4023801e01ac1c381208043083c254400f801e008c00880210a49008e007835100430dbc1c4822b036900461018020801f008c1b9836f007e14941a8800d000e002c258800f05060cec0208509002202e410584a8804701cc011401186a2004425e4023889a0224034808f022a04f405480230c42019c12a81fd016d019e1da80670cfe14940418335054603a41a6408380d20a941a080830595023e04481e300fe04f408a4089836a0452008c28b002101ee32e80cd0c2d01b60ec862080cb0c7404440598642028a029c409072e0bf201dc28b03b6) (q (ReplayFast.packedGroup 5 0x1c2ae8077013204743078425020e143c28d85190a2e010c291846909c60d940f78011003a03fc0118005044a00042148523093600b421f845f003211fc0cf82f5010a119406e80568023002c0df85cb0022052c025824904d9004600080150059001e0018001091a17140068007018600b40018001091a1714005838f0b8e14cc0068451001210440ba845503be17041128237039e00442e580d90a1e144428b849b0a461acc01180af06fe02ec1eb80ac802306fc22a800b07a6013c009400587ba022a001c009001a0824001806f0131000e00080030022001200ac45101a9000e04b800108a2104403a8003084a144434181cb00f5000e01683bd078e000a004c00900020034208802d091a1714007800b08a20e3c1de85d1064e109428886b301ca0024000848d0b8a06fc00a855d03ea09b413a80e305b100260068207002e0024000800d000a121a00bc00f001a0046016800102ae11440154009801e00340088001000a000e000848d0b2e0f3c0fb85e1000605b434480090bf2005c2b58433045e00da00bc04f084e02cc211401180021234008806101be0b6a008c07b0002003c228802d02ae0c9c06a400d8cba176c00685510c5e00040ec8621001e002c008801b005a0f041c780a102ae000405e805f0922124c1478291028a0c4c1a4868505e200f2008c02d001e176c006800103b21884005802f0c7e028411681570b5601f400f81c7008e0094248866308de00440fa857680230f4c0df800108820784027839500621824358815f004e03ea006c0110bea00040ec8621001a05d42ed8247010d004600685db03ba1d92006c00103b218842d581bf003e010404c4001807e0004005800c800300440008017040e083c2ae4017801a004400080170b2200d404c4017841201e439b40118022176c00082050aed0046000801f013100060068029000205d401c4001801a00b401480210186099400780110066005c2c885330b8e077c22a85c10ba2073c112832f08260ef400084f50956014a00bc029001a07dc01d80170b2500ee0068455005a003c0108029002200cc01781f70bd500ce2cd85cb03ee0112008c011000f091c00340298066003401485da805f055c1ab802f081a0132019c0210c7e16ac03e85db005a003c0e3800d002200bc32e4021801a00840198039802e001a019c5db0b5600a60f985f5002f005c0498028802f027412c8017007601c2010c00d009e11540df83d300270144136401181be09bc0098040801b004400680f2803b0e3c12f809a801b064c00780110c4200740ba80c3001a008404780c7022e0cc401c82eb00920a4c2f0867f03ee) (ReplayFast.packedGroup 0 0xfc00780030b8e14cc006800108a20024208802d091a1714005838f077a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2225677 : (runProg 5 (evenMask 217) (s2225677,get4 s2225677 0) p2225677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h118 h120 h122 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u128 := (R u126 (R u122 (R u118 Z3195 118) 122) 126)
  have u110 := (R u126 (R u122 (R u118 Z3201 118) 122) 126)
  have u94 := (R u126 (R u122 (R u118 Z3202 118) 122) 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2225677 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u28 Z1406 28),(R u57 Z2922 57),(R Z4056 u106 106)⟩,⟨Z386,(R u101 (R u65 Z1692 65) 101),Z3456,Z386⟩,⟨(R u7 Z707 7),(R Z2143 u58 58),Z3824,(R u7 Z707 7)⟩,⟨(R Z1021 u92 92),Z2445,Z3964,(R Z1021 u92 92)⟩⟩,⟨⟨(R u65 Z66 65),Z1505,(R u57 Z3014 57),(R Z4076 u124 124)⟩,⟨Z459,Z1813,Z3620,Z459⟩,⟨Z774,Z2229,Z3875,Z774⟩,⟨(R u7 Z1146 7),(R (R Z2567 u54 54) u58 58),(R Z3990 u106 106),(R u7 Z1146 7)⟩⟩,⟨⟨Z156,Z1581,Z3235,(R Z4115 u106 106)⟩,⟨Z541,(R u37 (R Z1888 u5 5) 37),Z3707,Z541⟩,⟨Z804,(R (R Z2273 u106 106) u124 124),Z3912,Z804⟩,⟨(R u120 Z1227 120),Z2651,(R Z4017 u90 90),(R u120 Z1227 120)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z1603,Z3327,Z4142⟩,⟨(R Z625 u5 5),Z2029,Z3760,(R Z625 u5 5)⟩,⟨Z921,Z2388,Z3944,Z921⟩,⟨(R u28 Z1347 28),(R Z2829 u56 56),Z4035,(R u28 Z1347 28)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u28 Z1410 28),(R u57 Z2926 57),(R Z4062 u124 124)⟩,⟨(R u65 Z415 65),Z1724,Z3503,(R u65 Z415 65)⟩,⟨(R u71 Z736 71),Z2194,Z3835,(R u71 Z736 71)⟩,⟨Z1032,(R (R Z2484 u110 110) u128 128),Z3975,Z1032⟩⟩,⟨⟨(R u65 Z70 65),Z1512,(R u57 Z3118 57),Z4088⟩,⟨(R (R Z491 u90 90) u106 106),Z1819,Z3645,(R (R Z491 u90 90) u106 106)⟩,⟨Z790,Z2237,Z3883,Z790⟩,⟨(R u71 Z1161 71),Z2616,Z3994,(R u71 Z1161 71)⟩⟩,⟨⟨Z184,Z1585,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4121 u114 114)⟩,⟨Z576,(R u37 Z1910 37),Z3713,Z576⟩,⟨(R u65 Z849 65),Z2299,Z3924,(R u65 Z849 65)⟩,⟨(R u57 Z1242 57),Z2663,(R Z4021 u90 90),(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z321 71),(R u28 Z1624 28),Z3339,(R Z4150 u124 124)⟩,⟨(R Z646 u69 69),(R u120 Z2057 120),Z3776,(R Z646 u69 69)⟩,⟨Z948,Z2401,Z3949,Z948⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R u120 Z2841 120),Z4040,(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1469,(R u57 Z3000 57),Z4067⟩,⟨Z444,Z1732,Z3563,Z444⟩,⟨(R u71 Z745 71),(R (R Z2219 u105 105) u123 123),Z3859,(R u71 Z745 71)⟩,⟨Z1060,(R u57 Z2493 57),(R Z3981 u90 90),Z1060⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1557,Z3213,(R Z4098 u124 124)⟩,⟨Z523,Z1849,Z3663,Z523⟩,⟨Z796,Z2241,(R Z3902 u86 86),Z796⟩,⟨(R u71 Z1171 71),(R (R Z2641 u113 113) u123 123),(R Z4000 u86 86),(R u71 Z1171 71)⟩⟩,⟨⟨Z188,Z1590,Z3270,(R Z4127 u124 124)⟩,⟨(R Z593 u92 92),(R u37 (R u7 Z1973 7) 37),Z3719,(R Z593 u92 92)⟩,⟨Z873,Z2333,(R Z3933 u124 124),Z873⟩,⟨(R u57 Z1253 57),Z2683,(R (R Z4025 u90 90) u106 106),(R u57 Z1253 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1656 u94 94) u128 128),Z3384,Z4161⟩,⟨Z657,(R u57 Z2074 57),Z3783,Z657⟩,⟨Z964,Z2412,Z3953,Z964⟩,⟨(R u28 Z1395 28),(R u120 (R u118 Z2889 118) 120),(R Z4044 u114 114),(R u28 Z1395 28)⟩⟩⟩,⟨⟨⟨Z61,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u57 Z3010 57),Z4071⟩,⟨Z452,Z1773,Z3572,Z452⟩,⟨Z758,Z2224,Z3863,Z758⟩,⟨(R Z1100 u54 54),(R (R Z2562 u54 54) u58 58),Z3986,(R Z1100 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1568,Z3231,Z4106⟩,⟨Z531,Z1867,Z3674,Z531⟩,⟨Z800,Z2258,Z3907,Z800⟩,⟨(R u120 Z1215 120),(R (R Z2646 u113 113) u123 123),(R Z4006 u86 86),(R u120 Z1215 120)⟩⟩,⟨⟨Z264,Z1595,Z3319,(R (R Z4134 u106 106) u114 114)⟩,⟨(R Z598 u92 92),(R u101 (R u71 Z1999 71) 101),Z3756,(R Z598 u92 92)⟩,⟨Z883,Z2344,Z3940,Z883⟩,⟨(R u28 Z1302 28),(R Z2722 u54 54),(R Z4029 u90 90),(R u28 Z1302 28)⟩⟩,⟨⟨(R u71 Z365 71),(R u37 (R u1 Z1666 1) 37),Z3390,(R u71 Z365 71)⟩,⟨Z678,(R Z2138 u58 58),Z3791,Z678⟩,⟨Z1002,Z2424,Z3959,Z1002⟩,⟨(R u28 Z1401 28),(R (R u120 Z2910 120) u128 128),Z4050,(R u28 Z1401 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u28 Z1407 28),(R u57 Z2923 57),Z4057⟩,⟨Z387,(R u101 (R u65 Z1698 65) 101),Z3458,Z387⟩,⟨(R u7 Z720 7),Z2170,Z3825,(R u7 Z720 7)⟩,⟨(R Z1022 u92 92),Z2456,Z3965,(R Z1022 u92 92)⟩⟩,⟨⟨(R u65 Z67 65),Z1506,(R u57 Z3015 57),Z4078⟩,⟨Z460,Z1814,Z3632,Z460⟩,⟨Z785,Z2231,Z3880,Z785⟩,⟨(R u7 Z1148 7),Z2594,Z3991,(R u7 Z1148 7)⟩⟩,⟨⟨Z162,Z1582,Z3236,Z4117⟩,⟨Z546,(R u101 Z1895 101),Z3708,Z546⟩,⟨(R u1 Z823 1),(R (R Z2275 u106 106) u124 124),Z3913,(R u1 Z823 1)⟩,⟨(R u120 Z1228 120),Z2655,(R Z4018 u90 90),(R u120 Z1228 120)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z1605,Z3328,(R Z4144 u124 124)⟩,⟨Z626,(R u120 Z2054 120),Z3762,Z626⟩,⟨Z938,Z2389,Z3945,Z938⟩,⟨Z1367,(R Z2830 u56 56),Z4037,Z1367⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u28 Z1412 28),(R u57 Z2927 57),Z4064⟩,⟨(R u65 Z424 65),Z1726,Z3505,(R u65 Z424 65)⟩,⟨(R u71 Z739 71),Z2195,Z3839,(R u71 Z739 71)⟩,⟨Z1034,(R (R Z2485 u110 110) u128 128),(R Z3977 u124 124),Z1034⟩⟩,⟨⟨(R u65 Z71 65),Z1514,(R u57 Z3123 57),(R Z4092 u114 114)⟩,⟨Z493,Z1839,Z3653,Z493⟩,⟨Z791,Z2238,Z3885,Z791⟩,⟨(R u71 Z1163 71),Z2618,(R Z3996 u124 124),(R u71 Z1163 71)⟩⟩,⟨⟨Z185,Z1586,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4122⟩,⟨Z577,(R u37 Z1912 37),Z3715,Z577⟩,⟨Z864,(R u101 Z2317 101),(R Z3928 u114 114),Z864⟩,⟨(R u57 Z1244 57),Z2667,(R Z4022 u90 90),(R u57 Z1244 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1653 u92 92) u94 94),Z3357,(R Z4153 u114 114)⟩,⟨(R Z647 u69 69),(R Z2059 u102 102),Z3778,(R Z647 u69 69)⟩,⟨Z950,Z2404,Z3950,Z950⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z2850,(R Z4041 u106 106),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1470,(R u57 Z3001 57),Z4068⟩,⟨Z447,Z1735,Z3568,Z447⟩,⟨(R u71 Z746 71),(R (R Z2220 u105 105) u123 123),Z3860,(R u71 Z746 71)⟩,⟨(R (R (R Z1072 u69 69) u86 86) u117 117),(R u57 Z2497 57),Z3982,(R (R (R Z1072 u69 69) u86 86) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1560,Z3214,Z4102⟩,⟨Z525,Z1851,Z3665,Z525⟩,⟨Z797,Z2242,(R Z3903 u90 90),Z797⟩,⟨(R u71 Z1172 71),(R (R Z2642 u113 113) u123 123),(R Z4001 u86 86),(R u71 Z1172 71)⟩⟩,⟨⟨Z189,Z1591,Z3271,Z4131⟩,⟨(R Z595 u92 92),(R u37 (R u7 Z1974 7) 37),Z3721,(R Z595 u92 92)⟩,⟨Z877,Z2336,(R Z3934 u124 124),Z877⟩,⟨(R u57 Z1254 57),(R u120 Z2692 120),(R Z4026 u90 90),(R u57 Z1254 57)⟩⟩,⟨⟨Z334,(R (R Z1657 u92 92) u128 128),Z3385,(R Z4166 u124 124)⟩,⟨Z673,(R u57 Z2080 57),Z3784,Z673⟩,⟨Z969,Z2414,(R Z3954 u114 114),Z969⟩,⟨(R u28 Z1396 28),(R u120 Z2891 120),Z4045,(R u28 Z1396 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1499 u89 89) u125 125),(R u57 Z3011 57),Z4072⟩,⟨Z453,Z1788,Z3589,Z453⟩,⟨Z762,Z2225,Z3864,Z762⟩,⟨(R Z1101 u54 54),(R (R Z2563 u54 54) u58 58),Z3987,(R Z1101 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1569,Z3232,(R Z4108 u114 114)⟩,⟨Z535,Z1868,Z3675,Z535⟩,⟨Z801,Z2267,Z3908,Z801⟩,⟨(R u120 Z1217 120),Z2647,(R Z4007 u86 86),(R u120 Z1217 120)⟩⟩,⟨⟨Z267,Z1597,Z3321,(R Z4135 u106 106)⟩,⟨Z602,(R u101 (R u71 Z2000 71) 101),Z3757,Z602⟩,⟨Z884,Z2347,(R Z3941 u86 86),Z884⟩,⟨(R Z1313 u58 58),Z2806,(R (R Z4031 u90 90) u124 124),(R Z1313 u58 58)⟩⟩,⟨⟨(R u71 Z366 71),(R u37 (R u1 Z1672 1) 37),Z3427,(R u71 Z366 71)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z2140 u58 58),Z3792,(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1017 u92 92),Z2432,Z3960,(R Z1017 u92 92)⟩,⟨(R u28 Z1403 28),(R u57 Z2919 57),Z4051,(R u28 Z1403 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u28 Z1408 28),(R u57 Z2924 57),Z4058⟩,⟨(R u1 Z396 1),Z1712,Z3477,(R u1 Z396 1)⟩,⟨(R u7 Z723 7),Z2191,Z3830,(R u7 Z723 7)⟩,⟨Z1025,Z2458,(R Z3971 u106 106),Z1025⟩⟩,⟨⟨(R u65 Z68 65),Z1508,(R Z3073 u58 58),Z4080⟩,⟨Z467,Z1817,Z3642,Z467⟩,⟨Z787,Z2234,Z3881,Z787⟩,⟨(R u7 Z1149 7),Z2600,Z3992,(R u7 Z1149 7)⟩⟩,⟨⟨Z179,Z1583,Z3237,Z4119⟩,⟨Z568,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),Z3710,Z568⟩,⟨Z833,Z2276,Z3916,Z833⟩,⟨(R Z1229 u86 86),Z2661,(R Z4019 u90 90),(R Z1229 u86 86)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1606,Z3337,Z4146⟩,⟨Z629,Z2055,Z3763,Z629⟩,⟨Z945,Z2392,Z3947,Z945⟩,⟨Z1384,(R u120 Z2837 120),Z4038,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u28 Z1413 28),(R u57 Z2928 57),Z4065⟩,⟨(R (R Z436 u89 89) u105 105),Z1728,Z3506,(R (R Z436 u89 89) u105 105)⟩,⟨(R u71 Z740 71),(R (R Z2217 u105 105) u123 123),Z3854,(R u71 Z740 71)⟩,⟨Z1038,(R (R Z2487 u110 110) u128 128),Z3979,Z1038⟩⟩,⟨⟨Z88,Z1517,(R u57 Z3124 57),Z4094⟩,⟨Z514,Z1842,Z3656,Z514⟩,⟨Z794,Z2239,Z3896,Z794⟩,⟨(R u71 Z1165 71),Z2619,Z3998,(R u71 Z1165 71)⟩⟩,⟨⟨Z186,Z1588,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4123⟩,⟨Z579,(R Z1931 u54 54),Z3716,Z579⟩,⟨Z865,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3929,Z865⟩,⟨(R u57 Z1245 57),(R u120 Z2679 120),(R Z4023 u90 90),(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z1654 u92 92) u94 94) u128 128),Z3359,(R (R Z4155 u114 114) u124 124)⟩,⟨(R Z649 u69 69),(R u57 Z2067 57),Z3780,(R Z649 u69 69)⟩,⟨Z952,Z2409,(R Z3951 u106 106),Z952⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2858 u117 117),Z4042,(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1472,(R u57 Z3002 57),Z4069⟩,⟨Z450,(R (R (R Z1763 u102 102) u106 106) u114 114),Z3569,Z450⟩,⟨(R u71 Z748 71),(R (R Z2222 u105 105) u123 123),Z3861,(R u71 Z748 71)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u117 117),(R u57 Z2503 57),Z3983,(R (R (R Z1073 u69 69) u86 86) u117 117)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1562,Z3219,Z4104⟩,⟨Z526,Z1865,Z3666,Z526⟩,⟨Z798,Z2254,(R Z3904 u90 90),Z798⟩,⟨(R u71 Z1175 71),(R Z2643 u113 113),(R Z4002 u86 86),(R u71 Z1175 71)⟩⟩,⟨⟨Z247,Z1592,Z3274,(R Z4132 u106 106)⟩,⟨(R Z596 u92 92),(R u101 (R u71 Z1988 71) 101),Z3722,(R Z596 u92 92)⟩,⟨Z879,Z2340,Z3938,Z879⟩,⟨(R u28 Z1290 28),(R u37 Z2712 37),(R Z4027 u90 90),(R u28 Z1290 28)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1658 u92 92) u94 94) u128 128),Z3386,(R u7 Z340 7)⟩,⟨Z675,Z2086,Z3786,Z675⟩,⟨Z970,Z2418,Z3955,Z970⟩,⟨(R u28 Z1397 28),(R u120 (R u118 Z2898 118) 120),(R Z4047 u124 124),(R u28 Z1397 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1501,(R u57 Z3012 57),(R Z4073 u114 114)⟩,⟨Z456,Z1791,Z3610,Z456⟩,⟨Z771,Z2226,Z3866,Z771⟩,⟨(R Z1102 u54 54),(R Z2565 u58 58),Z3988,(R Z1102 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1574,Z3233,Z4109⟩,⟨Z538,Z1869,Z3701,Z538⟩,⟨Z802,(R (R Z2270 u106 106) u124 124),Z3909,Z802⟩,⟨Z1225,Z2649,(R Z4012 u86 86),Z1225⟩⟩,⟨⟨(R Z270 u5 5),Z1598,Z3322,(R (R Z4137 u106 106) u124 124)⟩,⟨Z605,Z2011,Z3758,Z605⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z2382,(R Z3942 u90 90),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1341,Z2817,(R Z4033 u90 90),Z1341⟩⟩,⟨⟨(R u71 Z368 71),(R u37 (R u1 Z1677 1) 37),Z3437,(R u71 Z368 71)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z2141 u58 58),Z3801,(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1018 u92 92),Z2433,(R Z3962 u90 90),(R Z1018 u92 92)⟩,⟨(R u28 Z1404 28),(R u57 Z2920 57),Z4053,(R u28 Z1404 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u28 Z1409 28),(R u57 Z2925 57),Z4060⟩,⟨(R u1 Z398 1),Z1723,Z3500,(R u1 Z398 1)⟩,⟨(R u71 Z733 71),Z2193,Z3833,(R u71 Z733 71)⟩,⟨Z1028,(R (R Z2482 u110 110) u128 128),(R Z3974 u114 114),Z1028⟩⟩,⟨⟨(R u65 Z69 65),Z1511,(R u57 Z3117 57),(R Z4086 u106 106)⟩,⟨Z477,Z1818,Z3644,Z477⟩,⟨Z788,Z2235,Z3882,Z788⟩,⟨(R u71 Z1158 71),Z2615,(R Z3993 u114 114),(R u71 Z1158 71)⟩⟩,⟨⟨Z181,Z1584,Z3257,(R Z4120 u114 114)⟩,⟨Z574,(R u37 Z1906 37),Z3712,Z574⟩,⟨(R u65 Z840 65),(R u37 Z2278 37),(R Z3922 u106 106),(R u65 Z840 65)⟩,⟨(R u57 Z1239 57),Z2662,(R Z4020 u90 90),(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 Z320 71),(R u28 Z1619 28),Z3338,Z4148⟩,⟨Z635,(R u120 Z2056 120),Z3775,Z635⟩,⟨Z947,Z2394,Z3948,Z947⟩,⟨(R (R Z1388 u89 89) u92 92),(R u120 Z2839 120),Z4039,(R (R Z1388 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u28 Z1414 28),(R (R u57 Z2929 57) u58 58),Z4066⟩,⟨Z440,Z1729,Z3534,Z440⟩,⟨(R u71 Z742 71),(R Z2218 u105 105),Z3858,(R u71 Z742 71)⟩,⟨Z1041,(R u57 Z2490 57),(R Z3980 u86 86),Z1041⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1553,Z3211,(R Z4097 u124 124)⟩,⟨Z522,Z1844,Z3658,Z522⟩,⟨Z795,Z2240,Z3900,Z795⟩,⟨(R u71 Z1167 71),Z2639,(R (R Z3999 u86 86) u90 90),(R u71 Z1167 71)⟩⟩,⟨⟨Z187,Z1589,(R (R Z3262 u123 123) u128 128),(R Z4126 u124 124)⟩,⟨Z583,(R u37 (R u7 Z1971 7) 37),Z3718,Z583⟩,⟨Z871,Z2330,Z3930,Z871⟩,⟨(R u57 Z1248 57),(R u120 Z2680 120),(R Z4024 u90 90),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z1655 u92 92) u94 94) u128 128),Z3375,(R Z4159 u124 124)⟩,⟨Z652,(R u57 Z2070 57),Z3782,Z652⟩,⟨Z958,Z2411,Z3952,Z958⟩,⟨(R (R Z1392 u92 92) u123 123),(R u120 (R u118 Z2888 118) 120),Z4043,(R (R Z1392 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1495 u89 89) u94 94) u125 125),(R u57 Z3003 57),(R Z4070 u106 106)⟩,⟨Z451,Z1765,Z3570,Z451⟩,⟨(R u71 Z751 71),Z2223,Z3862,(R u71 Z751 71)⟩,⟨(R Z1098 u54 54),Z2544,Z3984,(R Z1098 u54 54)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1566,Z3225,(R Z4105 u106 106)⟩,⟨Z529,Z1866,Z3670,Z529⟩,⟨Z799,Z2256,Z3906,Z799⟩,⟨Z1213,(R (R Z2644 u113 113) u123 123),(R Z4004 u86 86),Z1213⟩⟩,⟨⟨Z261,Z1594,Z3283,(R Z4133 u106 106)⟩,⟨(R Z597 u92 92),(R u101 (R u71 Z1997 71) 101),Z3733,(R Z597 u92 92)⟩,⟨Z882,Z2342,Z3939,Z882⟩,⟨(R u28 Z1291 28),(R u37 Z2716 37),(R (R Z4028 u90 90) u114 114),(R u28 Z1291 28)⟩⟩,⟨⟨(R u7 Z341 7),Z1659,Z3388,(R u7 Z341 7)⟩,⟨Z677,Z2126,Z3789,Z677⟩,⟨Z999,Z2420,(R Z3957 u124 124),Z999⟩,⟨(R u28 Z1398 28),(R u120 (R u118 Z2901 118) 120),Z4049,(R u28 Z1398 28)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1502,(R u57 Z3013 57),Z4074⟩,⟨Z458,Z1799,Z3613,Z458⟩,⟨Z773,Z2228,Z3868,Z773⟩,⟨(R u7 Z1145 7),(R (R Z2566 u54 54) u58 58),Z3989,(R u7 Z1145 7)⟩⟩,⟨⟨Z141,Z1580,Z3234,(R Z4111 u124 124)⟩,⟨Z540,Z1870,Z3703,Z540⟩,⟨Z803,(R (R Z2272 u106 106) u124 124),Z3910,Z803⟩,⟨(R u120 Z1226 120),Z2650,(R (R Z4014 u86 86) u124 124),(R u120 Z1226 120)⟩⟩,⟨⟨Z284,Z1600,Z3324,Z4140⟩,⟨Z609,Z2022,Z3759,Z609⟩,⟨Z917,Z2385,Z3943,Z917⟩,⟨(R u28 Z1344 28),Z2824,Z4034,(R u28 Z1344 28)⟩⟩,⟨⟨(R u71 Z369 71),(R u37 (R u1 Z1678 1) 37),Z3445,(R u71 Z369 71)⟩,⟨(R (R Z704 u94 94) u110 110),(R Z2142 u58 58),Z3823,(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1020 u92 92),Z2435,Z3963,(R Z1020 u92 92)⟩,⟨(R u28 Z1405 28),(R u57 Z2921 57),Z4055,(R u28 Z1405 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2225677 ok2225677)
