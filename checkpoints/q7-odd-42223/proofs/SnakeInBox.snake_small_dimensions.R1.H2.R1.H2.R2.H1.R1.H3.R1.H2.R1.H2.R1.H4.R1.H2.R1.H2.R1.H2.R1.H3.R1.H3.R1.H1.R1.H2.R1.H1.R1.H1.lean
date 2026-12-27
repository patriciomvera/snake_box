import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2472318 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 139650191573046) (lf 141839281831940) (lf 141839281831940)) (lf 89464347826474012186542088) (lf 1581121) (lf 1007667)) (node (lf 5435957257) (lf 16040468655) (lf 14027432133) (lf 3227907)) (node (lf 50031738740763) (lf 31339772813353) (lf 68725718605853) (lf 3522875)) (node (lf 1335331) (lf 35738221977629) (lf 57731273498665) (lf 3441023))) (node (node (node (lf 13221798021) (lf 126458870415456) (lf 13221798021) (lf 13221798021)) (lf 8560118009301034123400) (lf 869299194036617376) (lf 7986798647)) (node (lf 29139004465171) (lf 106114751783085) (lf 123709085556937) (lf 3244303)) (node (lf 8117414157133615939724) (lf 66524816023577) (lf 6510338079) (lf 3195211)) (node (lf 29139809902597) (lf 103916399599773) (lf 128108474212521) (lf 100066027552796))) (node (node (lf 92919001391241) (lf 1417261) (lf 6912811079) (lf 8389615709)) (node (lf 1237015) (lf 93089501971846011145191444) (lf 120960776175764) (lf 3178785)) (node (lf 14966841503) (lf 136901614280873) (lf 1013430876934635680) (lf 3490145)) (node (lf 125905424130181) (lf 1564735) (lf 68726792478821) (lf 136350717116456))) (node (node (lf 95118293049477) (lf 8707709976289488486540) (lf 128106595131529) (lf 140203706269886)) (node (lf 84628054252200188107194376) (lf 34638307581975) (lf 66526963769369) (lf 3178801)) (node (lf 123705863954589) (lf 104466222637210) (lf 129757741613220) (lf 3506547)) (node (lf 10847144912193109418018) (lf 106115691405487) (lf 1957999) (lf 109963242962996)))) (node (node (node (node (lf 1409359877) (lf 109964048269376) (lf 1409359877) (lf 1409359877)) (lf 101716168335525) (lf 4362477601) (lf 8121131109)) (node (lf 10805715081) (lf 12819226791) (lf 14832738501) (lf 3350935)) (node (lf 12483526811) (lf 35737953558553) (lf 15101305037) (lf 3408193)) (node (lf 11208532131) (lf 68723839311901) (lf 66527500738633) (lf 98966247473176))) (node (node (node (lf 40133852209157) (lf 1867876) (lf 40133852209157) (lf 40133852209157)) (lf 32438613270563) (lf 55530236715013) (lf 136904835801273)) (node (lf 29139004465157) (lf 106114751766673) (lf 114912656949392) (lf 3358995)) (node (lf 2080595991) (lf 101717107974297) (lf 15034212510) (lf 3178833)) (node (lf 55528894341157) (lf 106115557138589) (lf 1049465172316979368) (lf 125354795368476))) (node (node (lf 756688309946753156) (lf 90673421238059478307651620) (lf 1884359) (lf 139104127525053)) (node (lf 2080579607) (lf 93091568025196665124454420) (lf 1540295949652901910) (lf 3375401)) (node (lf 53328528793629) (lf 136902151184537) (lf 6913024035) (lf 3424613)) (node (lf 125906229436549) (lf 69823350956091) (lf 139104127639781) (lf 100067101294636))) (node (node (lf 918828891648401540) (lf 3288719399) (lf 8560262138234951729288) (lf 8523817057)) (node (lf 6789122479188201341064) (lf 93696104730989123407757334) (lf 15101272217) (lf 3391797)) (node (lf 88521223381137) (lf 1548349) (lf 108203214782563847118798886) (lf 3408249)) (node (lf 100617059377319) (lf 106115691372703) (lf 140203773485287) (lf 136351522422836)))) (node (node (node (node (lf 4630814725) (lf 136352327729216) (lf 4630814725) (lf 4630814725)) (lf 128105521160359) (lf 106115691421857) (lf 7852564533)) (node (lf 14027202705) (lf 26941189365801) (lf 14832738445) (lf 3514795)) (node (lf 85837127663781805736230924) (lf 35737953542185) (lf 139103322218653) (lf 3195205)) (node (lf 1351717) (lf 68723570745373) (lf 136904835916005) (lf 109961363914776))) (node (node (node (lf 40134926016521) (lf 136354877866086) (lf 40134926016521) (lf 40134926016521)) (lf 102815948431523) (lf 13758963909) (lf 136904768684216)) (node (lf 99516071190661) (lf 3959857203) (lf 1777813) (lf 3375385)) (node (lf 10805829783) (lf 136902151184567) (lf 123710025212065) (lf 3424599)) (node (lf 125905424130211) (lf 139101174472861) (lf 7449960547) (lf 139648446742556))) (node (node (lf 900812294652559497) (lf 130304007577771) (lf 99135754527527676485877828) (lf 139104060407996)) (node (lf 100615985504407) (lf 103915996881045) (lf 6510288969) (lf 3522857)) (node (lf 35736342732825) (lf 9150449853405433495704) (lf 107598382910851810972958756) (lf 3408231)) (node (lf 1368103) (lf 34638576148527) (lf 139104127590573) (lf 125355869110316))) (node (node (lf 1433745) (lf 4228243499) (lf 1925325) (lf 8389599297)) (node (lf 7969822190145161560200) (lf 855785096552431766) (lf 136904298930377) (lf 3522869)) (node (lf 123705863938193) (lf 68723839311931) (lf 128108608413863) (lf 3539321)) (node (lf 127005875364007) (lf 105015911309487) (lf 139654017663150) (lf 105565330604086)))) (node (node (node (node (lf 13221568645) (lf 1638472) (lf 13221568645) (lf 13221568645)) (lf 6789194545579406164104) (lf 7121298999747529801888) (lf 8121147447)) (node (lf 10109040946669330530323) (lf 35737416572945) (lf 53331750395977) (lf 3227913)) (node (lf 121506572230805) (lf 66524279119913) (lf 139103053652125) (lf 3375433)) (node (lf 29140078338083) (lf 139101174472891) (lf 136904835915945) (lf 139648178307096))) (node (node (node (lf 92918464454789) (lf 2064508) (lf 92918464454789) (lf 92918464454789)) (lf 129204361715875) (lf 13758931077) (lf 8389615675)) (node (lf 10537312389) (lf 3691405347) (lf 14832836805) (lf 3522841)) (node (lf 12819095707) (lf 106115288703145) (lf 8302034753247350751392) (lf 3391835)) (node (lf 99517413531813) (lf 139100905906333) (lf 15906726059) (lf 105564391079976))) (node (node (lf 9887797112474236461060) (lf 130303739076749) (lf 99135754527527676485861384) (lf 140203773386943)) (node (lf 1253401) (lf 101167217803412) (lf 5973286937) (lf 3391789)) (node (lf 53328528744465) (lf 94905178115550791936065562) (lf 130307766132901) (lf 3285391)) (node (lf 56628003282983) (lf 69823216672799) (lf 1135037413930598572) (lf 139649520484396))) (node (node (lf 1140957193) (lf 7449600047) (lf 6241755205) (lf 1729451534465105984)) (node (lf 32437539397651) (lf 855785096552431766) (lf 6241869851) (lf 3506487)) (node (lf 123708011454617) (lf 33539064438813) (lf 130857387475110) (lf 3416479)) (node (lf 1384489) (lf 140200551866527) (lf 958515) (lf 126456051843126))))) (node (node (node (node (node (lf 1335429) (lf 105565599039546) (lf 1335429) (lf 1335429)) (lf 89464347826477860678582280) (lf 35738356260913) (lf 811059)) (node (lf 3288604689) (lf 11745452199) (lf 14832771277) (lf 3252619)) (node (lf 10404368998033204142098) (lf 31339772813337) (lf 53332555702301) (lf 3277119)) (node (lf 2885984291) (lf 68723839311925) (lf 66527500755017) (lf 3244417))) (node (node (node (lf 7231862348606289805445) (lf 1835104) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034107016) (lf 869298094524989600) (lf 974903)) (node (lf 15944596496389) (lf 106114751783081) (lf 123709085556881) (lf 3260687)) (node (lf 8117414155484147122316) (lf 66524279021593) (lf 6376087583) (lf 3244363)) (node (lf 55528894308389) (lf 139100906021037) (lf 136904835670185) (lf 102265050841116))) (node (node (lf 110511187435657) (lf 26941055131685) (lf 179227241021511) (lf 8389501021)) (node (lf 30238247673875) (lf 93091568025198314593337380) (lf 5973270551) (lf 3359011)) (node (lf 8191210140627843104918) (lf 136901614280857) (lf 6913040483) (lf 3514795)) (node (lf 99517413499013) (lf 35738356244535) (lf 59930565189677) (lf 138549740404776))) (node (node (lf 112711552835717) (lf 8707709974640019669132) (lf 128107132035209) (lf 8523849849)) (node (lf 88520954929289) (lf 93696104730989123407855654) (lf 66526426767385) (lf 3211569)) (node (lf 106113677910169) (lf 855787295844155546) (lf 1892455) (lf 3539315)) (node (lf 96218610196643) (lf 106115691405471) (lf 69826438324327) (lf 123157382692916)))) (node (node (node (node (lf 4630585349) (lf 123158187999296) (lf 4630585349) (lf 4630585349)) (lf 128104447402149) (lf 96716463925156082222497824) (lf 8121131061)) (node (lf 11879456905) (lf 16040452263) (lf 15906480325) (lf 3449251)) (node (lf 12483543195) (lf 31339772715033) (lf 16980386013) (lf 3440961)) (node (lf 11476967587) (lf 33538661785629) (lf 66527500738601) (lf 100065759117336))) (node (node (node (lf 40134925950981) (lf 138553766936676) (lf 40134925950981) (lf 40134925950981)) (lf 58827831877675) (lf 55530505150469) (lf 16712007896)) (node (lf 10182728842672787832836) (lf 106114751733905) (lf 123159329734800) (lf 3490067)) (node (lf 4228112407) (lf 136901614297269) (lf 17047478430) (lf 3211601)) (node (lf 55528894275589) (lf 139101174472885) (lf 1117020816129196200) (lf 126454307012636))) (node (node (lf 900803498022609028) (lf 90673421238059478307602444) (lf 1646665) (lf 16980476124)) (node (lf 3691192343) (lf 93091568025198314593222676) (lf 12618104422856315682838) (lf 3408169)) (node (lf 35736342749209) (lf 136901614182553) (lf 1876069) (lf 3457381)) (node (lf 8412526040113757855906) (lf 35738356211759) (lf 130307900350637) (lf 102266124582956))) (node (node (lf 253969) (lf 4228259887) (lf 8560262142083443753096) (lf 8523817025)) (node (lf 7969714099905612644488) (lf 105015777091751) (lf 16711885001) (lf 3424565)) (node (lf 106113677893785) (lf 35738222026805) (lf 108203214755541699262988326) (lf 3449251)) (node (lf 127005338443943) (lf 140200686117047) (lf 140203773485231) (lf 138550545711156)))) (node (node (node (node (lf 78582687194285503361908741) (lf 138551351017536) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 128105521160357) (lf 106115691389089) (lf 8523817079)) (node (lf 7674638256168252833928) (lf 35737416622121) (lf 15906480269) (lf 3547567)) (node (lf 88521223397525) (lf 35737953542169) (lf 16980353229) (lf 3227973)) (node (lf 24741763391523) (lf 106115557187765) (lf 128108608659657) (lf 1245208))) (node (node (node (lf 40134926082057) (lf 138553901154406) (lf 40134926082057) (lf 40134926082057)) (lf 129204227498147) (lf 15369576645) (lf 136904768684216)) (node (lf 10268876933) (lf 3557187619) (lf 1810629) (lf 3408153)) (node (lf 12819112095) (lf 101717107875993) (lf 123710025179297) (lf 3473751)) (node (lf 99517413499043) (lf 103915996946589) (lf 8255299691) (lf 94569274638376))) (node (node (lf 24740957921293) (lf 103915460059301) (lf 99135754491495030974873608) (lf 139104060407996)) (node (lf 10604445847) (lf 846777897163456660) (lf 8120967257) (lf 3195179)) (node (lf 53328528777241) (lf 1531963) (lf 107598678058756990325784612) (lf 3457383)) (node (lf 30239321546787) (lf 34638576148511) (lf 130307497500845) (lf 126455380754476))) (node (node (lf 1433759) (lf 7449468971) (lf 1917132) (lf 8389402689)) (node (lf 1269787) (lf 104465954168998) (lf 123709622395033) (lf 3359031)) (node (lf 123708011454621) (lf 33539064504365) (lf 130857454854342) (lf 3187075)) (node (lf 819750800968704162) (lf 105015911309471) (lf 974965) (lf 109963377180726)))) (node (node (node (node (lf 11074117765) (lf 136352864600136) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034123428) (lf 869299194305118384) (lf 1040503)) (node (lf 1220629) (lf 11215841098488869093392) (lf 53331750363153) (lf 3178765)) (node (lf 103914654638229) (lf 66524279119897) (lf 1826911) (lf 3457353)) (node (lf 29140078370853) (lf 103916399665325) (lf 128108608430249) (lf 92369446043676))) (node (node (node (lf 92919001325701) (lf 2080894) (lf 92919001325701) (lf 92919001325701)) (lf 837765199746654370) (lf 15369543813) (lf 8523833403)) (node (lf 12147990677) (lf 3691405331) (lf 14832836757) (lf 3244315)) (node (lf 14966579355) (lf 106115288703129) (lf 1013431976714764448) (lf 3318163)) (node (lf 125905692598437) (lf 7084401006900703232156) (lf 16040943787) (lf 123156577386536))) (node (node (lf 86321394720901) (lf 130304812884109) (lf 128107132035271) (lf 17114710238)) (node (lf 84628054252200188107210772) (lf 103366241058964) (lf 8120901657) (lf 3440941)) (node (lf 53330676293657) (lf 105016045559979) (lf 129757943210180) (lf 3309935)) (node (lf 56628540153895) (lf 96114251527134608856825886) (lf 1067481769849749676) (lf 100067638165556))) (node (node (lf 3288473613) (lf 11879702699) (lf 7315497029) (lf 3162371)) (node (lf 50029725442067) (lf 104465886920854) (lf 12765696389844770185242) (lf 3522871)) (node (lf 123708011454609) (lf 68723570860077) (lf 1908841) (lf 3441021)) (node (lf 26940786663433) (lf 140200551833775) (lf 974947) (lf 1490998))))) (node (node (node (node (node (lf 1327236) (lf 1523770) (lf 1327236) (lf 1327236)) (lf 89464347826477860678565896) (lf 4362592305) (lf 13651140118578578866226)) (node (lf 9731940489) (lf 12819226795) (lf 15906513101) (lf 3293443)) (node (lf 102815008792731) (lf 66524279136309) (lf 68725987057693) (lf 3350935)) (node (lf 2886000675) (lf 35738221912093) (lf 66527500754985) (lf 3342721))) (node (node (node (lf 1122313) (lf 138553498501216) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 1613893) (lf 2039929)) (node (lf 29139004497941) (lf 106114751766697) (lf 123709085524113) (lf 3293455)) (node (lf 8117414157133615890572) (lf 106115288719541) (lf 12913288357932669026334) (lf 3293515)) (node (lf 55528088969221) (lf 139100906021021) (lf 1117020816129425608) (lf 105563585773596))) (node (node (lf 110512261177481) (lf 59926672416811) (lf 1638599) (lf 8389500989)) (node (lf 1677910035) (lf 93091568025198314593337364) (lf 1540295950055702598) (lf 3227943)) (node (lf 1318945) (lf 106115288604825) (lf 7181475939) (lf 3375461)) (node (lf 125906229502117) (lf 35738356244527) (lf 68726792429613) (lf 139649252048936))) (node (node (lf 112711552966797) (lf 8707709976289488437388) (lf 8560262142083443769540) (lf 8523849825)) (node (lf 88520954912905) (lf 93696104730989123407855638) (lf 15101272265) (lf 3309873)) (node (lf 123705863954585) (lf 103366643761306) (lf 57731273252903) (lf 3252619)) (node (lf 100616656707747) (lf 140200686117051) (lf 69826438291503) (lf 125356405981236)))) (node (node (node (node (lf 2483200005) (lf 125357211287616) (lf 2483200005) (lf 2483200005)) (lf 101716705222823) (lf 106115691421881) (lf 8389566565)) (node (lf 14026940553) (lf 16040583343) (lf 13758931085) (lf 3457285)) (node (lf 1286173) (lf 66524279136297) (lf 15101304989) (lf 3547567)) (node (lf 11476983971) (lf 68723570810925) (lf 57731139051561) (lf 102264782405656))) (node (node (node (lf 22541666230281) (lf 139653278580836) (lf 22541666230281) (lf 22541666230281)) (lf 10994736874783114616866) (lf 1459208065542299652) (lf 16712007864)) (node (lf 99516339658901) (lf 797232803100295312) (lf 1810649) (lf 3522835)) (node (lf 86441664369572614550798358) (lf 106115288719529) (lf 1843297) (lf 3359063)) (node (lf 95119098552483) (lf 106115557073053) (lf 1117020815994978472) (lf 1277980))) (node (node (lf 900812294115631236) (lf 97318390292645) (lf 48933166964745) (lf 16980476092)) (node (lf 3691175955) (lf 103916265447589) (lf 1540295950055555094) (lf 3424553)) (node (lf 53328528793625) (lf 7084382990303170461848) (lf 107598678076773038304280644) (lf 3539301)) (node (lf 8412526037914533249156) (lf 35738356211743) (lf 139104127639725) (lf 105564659515436))) (node (node (lf 148437157003280) (lf 7449485359) (lf 876635) (lf 8523620417)) (node (lf 7969822190145161576596) (lf 105015777091735) (lf 14564270233) (lf 3473717)) (node (lf 123705863938201) (lf 35738222026797) (lf 108203214782563847118569510) (lf 3473785)) (node (lf 127005875314855) (lf 140200686117039) (lf 140203773452463) (lf 139650057355316)))) (node (node (node (node (lf 10000343173) (lf 139650862661696) (lf 10000343173) (lf 10000343173)) (lf 128105521225897) (lf 106115557171361) (lf 8121147495)) (node (lf 1812111379) (lf 35737416605737) (lf 8707854109071898083468) (lf 3383707)) (node (lf 121506840682651) (lf 66524816023605) (lf 14832738461) (lf 3342661)) (node (lf 29139809902627) (lf 106115557187757) (lf 128108608659625) (lf 136349643374616))) (node (node (node (lf 9740061028098951421956) (lf 139653412798566) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 129205167038635) (lf 13490495621) (lf 136904768684216)) (node (lf 12147957909) (lf 3557187603) (lf 1810581) (lf 3473689)) (node (lf 14966595743) (lf 136901614297257) (lf 123709890961569) (lf 3490135)) (node (lf 125905692565667) (lf 139100905971885) (lf 7449960491) (lf 98967321215016))) (node (node (lf 24740957888517) (lf 130303739125925) (lf 99135754527523827993837576) (lf 2089087)) (node (lf 12215058583) (lf 103366442524836) (lf 6510288921) (lf 3244331)) (node (lf 53330676293661) (lf 94905178124558541550665770) (lf 107598678076773038304034852) (lf 3506535)) (node (lf 56627600613411) (lf 69823216705591) (lf 139104127393965) (lf 1409068))) (node (node (lf 11678236816) (lf 4228243495) (lf 1679437) (lf 8120967233)) (node (lf 32437673631771) (lf 104465954168982) (lf 136904298930329) (lf 3408183)) (node (lf 106113677861009) (lf 33539064504349) (lf 130857454854310) (lf 3219847)) (node (lf 1035923583082487970) (lf 140200551866551) (lf 1007733) (lf 123157516910646)))) (node (node (node (node (lf 13221601413) (lf 138551887888456) (lf 13221601413) (lf 13221601413)) (lf 8560081976655523119240) (lf 869299194305118368) (lf 8523800631)) (node (lf 15944596496403) (lf 11215908654132681342992) (lf 1513254010118275088) (lf 3162383)) (node (lf 8117288054694580748428) (lf 35737953443865) (lf 6510338139) (lf 3490121)) (node (lf 24741763391493) (lf 103916399665309) (lf 136904835899593) (lf 94568469331996))) (node (node (node (lf 110511187370117) (lf 138555109113976) (lf 110511187370117) (lf 110511187370117)) (lf 1053937981860438178) (lf 1026932878649892996) (lf 8255135803)) (node (lf 12147925125) (lf 3959840803) (lf 14564237461) (lf 3490077)) (node (lf 12819095703) (lf 136902151184565) (lf 1013431976714698912) (lf 3342687)) (node (lf 99517145063557) (lf 9298023808194401632412) (lf 130857723322538) (lf 125355600674856))) (node (node (lf 95117487743109) (lf 6936768500368374268044) (lf 128107132035269) (lf 17114710206)) (node (lf 84628054252196339615170568) (lf 1499191) (lf 66526963769417) (lf 3457325)) (node (lf 87046201075363972919820304) (lf 105015911211163) (lf 129757943210148) (lf 3482023)) (node (lf 56628540137507) (lf 96114251522628260181950494) (lf 1135037413930401964) (lf 102266661453876))) (node (node (lf 2214731785) (lf 11879702695) (lf 5167947789) (lf 3187075)) (node (lf 50031738724379) (lf 1515577) (lf 1810525) (lf 3359035)) (node (lf 7084274890716363292816) (lf 68723570860061) (lf 66527500755045) (lf 3473789)) (node (lf 57727649128487) (lf 140200551833759) (lf 974899) (lf 136351656640566))))) (node (node (node (node (node (lf 872488965) (lf 138550948364346) (lf 872488965) (lf 872488965)) (lf 97318121824421) (lf 4362592289) (lf 8389599349)) (node (lf 14026940557) (lf 16040452267) (lf 14027432077) (lf 3326211)) (node (lf 10604478619) (lf 35737953558569) (lf 68725718491165) (lf 3375425)) (node (lf 87650737709102135901454371) (lf 68723839311917) (lf 57731273269289) (lf 92369177608216))) (node (node (node (lf 22541666164741) (lf 139653010145376) (lf 22541666164741) (lf 22541666164741)) (lf 32438747504683) (lf 55530505183301) (lf 113643491687329514818043960)) (node (lf 29138736029701) (lf 97318390276241) (lf 123159329734856) (lf 3326223)) (node (lf 2214846487) (lf 101717107974313) (lf 140202833862815) (lf 3342667)) (node (lf 29140078338053) (lf 106115557138605) (lf 1117020816129425576) (lf 123155772080156))) (node (node (lf 110512261243017) (lf 59927477755949) (lf 15436677319) (lf 114852565098911132447113276)) (node (lf 30238650343447) (lf 93091568007182266614972436) (lf 1540295950055702550) (lf 3326247)) (node (lf 18144022470681) (lf 136902151184553) (lf 6778806307) (lf 3391845)) (node (lf 125905692565637) (lf 35738356244511) (lf 59930162339885) (lf 98967589650476))) (node (node (lf 774704907479523460) (lf 3288719403) (lf 7969930299079227113608) (lf 8523849793)) (node (lf 101715631349909) (lf 93696104703966975552176150) (lf 16711950553) (lf 3375413)) (node (lf 123708011454623) (lf 104466155389082) (lf 108203214782563847118798918) (lf 3375481)) (node (lf 127004935774371) (lf 106115691372719) (lf 1648386740300103726) (lf 1474612)))) (node (node (node (node (lf 4630683653) (lf 1572928) (lf 4630683653) (lf 4630683653)) (lf 128104984289447) (lf 106115691421873) (lf 8389566517)) (node (lf 11879587985) (lf 1450033) (lf 15906611405) (lf 3482023)) (node (lf 85837127663781805736280084) (lf 66524279136281) (lf 139103322218701) (lf 3178821)) (node (lf 93469629776035) (lf 68723570810909) (lf 66527500509225) (lf 105563317338136))) (node (node (node (lf 40133852274697) (lf 1884262) (lf 40133852274697) (lf 40133852274697)) (lf 102816082665643) (lf 1459221259950268420) (lf 16711876792)) (node (lf 10537345173) (lf 3691421747) (lf 1777861) (lf 3178773)) (node (lf 10805829787) (lf 106115288719513) (lf 106389051217826615441096736) (lf 3408215)) (node (lf 99517145063587) (lf 139101174472877) (lf 1925227) (lf 138548935098396))) (node (node (lf 900812294652502148) (lf 97318390292621) (lf 57729259986953) (lf 16980345020)) (node (lf 3691241495) (lf 103916265447573) (lf 1777753) (lf 3457321)) (node (lf 18143888220177) (lf 9150418326558640242840) (lf 107598678076773038304280612) (lf 3359079)) (node (lf 8412526040113757855876) (lf 69823350956087) (lf 139104127590605) (lf 109962706092076))) (node (node (lf 1302673) (lf 3154468903) (lf 181426532859980) (lf 8389599329)) (node (lf 7969822190145161576584) (lf 105015642742935) (lf 16711884953) (lf 3506485)) (node (lf 106113677893777) (lf 35738222026781) (lf 131407277777063) (lf 3506553)) (node (lf 127005875298467) (lf 140200686117023) (lf 131407344877742) (lf 102266795671606)))) (node (node (node (node (lf 11074084997) (lf 123158724870216) (lf 11074084997) (lf 11074084997)) (lf 128104984289417) (lf 106115557105825) (lf 991351)) (node (lf 1812127763) (lf 26941055115281) (lf 1712209) (lf 3211529)) (node (lf 103914386186389) (lf 31339638497305) (lf 16980353181) (lf 3342663)) (node (lf 55528088969251) (lf 106115557187741) (lf 136904835915977) (lf 138548666662936))) (node (node (node (lf 9740205143287027277828) (lf 2031736) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 102816082649251) (lf 15369609413) (lf 8523849851)) (node (lf 99516339626117) (lf 3959873587) (lf 1613973) (lf 3490073)) (node (lf 10671579287) (lf 136901614297241) (lf 1013431976714764496) (lf 3539287)) (node (lf 125906229436579) (lf 139100905971869) (lf 16040960235) (lf 100066832859176))) (node (node (lf 42334217805837) (lf 103915460059277) (lf 99135754527527676485877768) (lf 115457101795695841518534718)) (node (lf 12215107735) (lf 103366442524820) (lf 8120901705) (lf 3309867)) (node (lf 35736342700049) (lf 94905178124558541550665754) (lf 130307766132933) (lf 3539303)) (node (lf 30239724216359) (lf 69823216705583) (lf 1135037413930598604) (lf 138550008840236))) (node (node (lf 1187857) (lf 7449468967) (lf 5436448837) (lf 1729451534465302624)) (node (lf 50029859676187) (lf 101167352037526) (lf 136903761928345) (lf 3473719)) (node (lf 123705863905425) (lf 68723570860085) (lf 127558852591782) (lf 3391869)) (node (lf 1035927981531660455) (lf 140200551866543) (lf 958563) (lf 125356540198966)))) (node (node (node (node (lf 11074183301) (lf 139651399532616) (lf 11074183301) (lf 11074183301)) (lf 8560118005452542083208) (lf 869299194305052832) (lf 974951)) (node (lf 29138736029715) (lf 97318524526761) (lf 1513262256791060496) (lf 3211535)) (node (lf 8117414157133615939732) (lf 66524816023593) (lf 8523620447) (lf 3162443)) (node (lf 55528357437477) (lf 139100906021045) (lf 136904835899561) (lf 98966515908636))) (node (node (node (lf 110512261111941) (lf 139654889193596) (lf 110512261111941) (lf 110512261111941)) (lf 1053944579064430763) (lf 1630279) (lf 2072701)) (node (lf 810733705035423876) (lf 1482805) (lf 14832672917) (lf 3440927)) (node (lf 14966579351) (lf 101716973658265) (lf 1013431976446263456) (lf 3375457)) (node (lf 125906229469349) (lf 9298010295745849426076) (lf 1941613) (lf 1376296))) (node (node (lf 95118293082253) (lf 8707655931444491223180) (lf 114912455598217) (lf 17114579134)) (node (lf 84628054252200188107210760) (lf 30239992635415) (lf 53332287234073) (lf 3522861)) (node (lf 106113677910173) (lf 104466222637226) (lf 127558718357668) (lf 3359091)) (node (lf 56628540203047) (lf 106115691405495) (lf 1135037413527748780) (lf 105565196386356))) (node (node (lf 3288473609) (lf 12819243183) (lf 7315496973) (lf 3195139)) (node (lf 32437673615379) (lf 35737953558581) (lf 53332555816989) (lf 3391803)) (node (lf 8264866511433774596240) (lf 35738221977645) (lf 57731273498697) (lf 3383707)) (node (lf 89464347826477860678582308) (lf 9371810785588483047582) (lf 1007715) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x210617f83090f11 0x210e414857d105d 0x188c06584d50991 0x211e0de8004908b) (w 0x211a424c18b0009 0x58403a4847835e 0x1dcc370484b82e2 0x1b86036829b0d3a)) (q (w 0x1da4426c7790dd1 0x21463bc8768909f 0x1a1e00086890d0d 0x1932429c68b0dd5) (w 0x142c32548558756 0x1a043b2872290af 0xeea42cc00108de 0x11ca42dc3eb07ea))) (q (q (w 0xabc162485d8a26 0x21863ae874a90bf 0x21962a788638dda 0x4340c6830d01) (w 0x19fc3ba869e8d07 0x1bca433c00100da 0x1c1e38388698efe 0xa540ed840b05c6)) (q (w 0x1d3a435c621060e 0x21b63a2874f8efe 0x18b2437c3410c59 0x21a43b348718656) (w 0x21d6277862e90e7 0x1de43bb4877866e 0x21e615882c48eef 0x21d243dc1a30585)))) (q (q (q (w 0x5ec03a487d8686 0x6a4161487f82ce 0x220e0cd82c29103 0x1a2603686890d4d) (w 0xb9a353c05f04c9 0x221631085690c06 0x1812443c0bb05b5 0x18b23afc6950ebe)) (q (w 0x2d416c48898692 0xfac32f488b837e 0x1ba43bc86b2911b 0x1bc634986f08dd3) (w 0x223e0db81c90009 0x17cc448c1db0ad1 0x173c23948938bee 0x1cc63b58730912b))) (q (q (w 0x145c32947818f02 0x22662e48894912f 0x1a5634a872d098d 0x11ca44dc74f0ecd) (w 0x12cc2b0489d8b92 0x228600f8004913f 0xb5a37dc6930df5 0x1582451c0b50756)) (q (w 0x13bc31848a5896e 0x1d0c3a048a78686 0x22a62c8862c8e83 0x2172455c5170c9d) (w 0x22be32788ad8b9a 0x12bc2af48b18c9a 0xbdc09e80d29167 0x1dd439048b585e6))))) (q (q (q (q (w 0x1c86036846f0d3e 0x1bce379877f0d61 0x12ec32748b781b6 0x22ee09d81069173) (w 0x22f617388690d91 0x21aa45fc88f05b5 0x167c31a48c18786 0x23162c8862a9187)) (q (w 0x1302463c32b0c5d 0x16842ad48c9816a 0x1dac3a448cb8866 0x2336219855a8e93) (w 0x18d2467c3490c69 0xb5231ac4eb0b46 0x10cc2af48d1874e 0x1b4a46ac5a111a7))) (q (q (w 0x213438446d38eea 0x235e2e8864c8e13 0x23663ea82a5101d 0x193236cc7790db1) (w 0x233a46dc5d1075e 0xf941b048cf89ee 0x237e0d782d491bb 0x1d2470c7790e8d)) (q (w 0x21443a348e38546 0x1b763ae86dc8e8f 0x882428c68f0dd9 0xbc2472c2a303d2) (w 0x4cc03a48e787ce 0x7a447348e984fe 0xf8e1f1807491cf 0x1972475c8630aa5)))) (q (q (q (w 0x15f42a948ed87d6 0x78c10c48ef8a86 0xa7c0f1821c91e3 0x13ac31848f3835a) (w 0x1df63ae877c8c63 0xb6247ac3eb05e9 0x1a3c3b648f7908e 0x23ee275862a91f3)) (q (w 0x87a47ec3b505a9 0x122432548ff83da 0x6cc16d49018916 0x13dc1a4862e9207) (w 0xdfc1c187d6920b 0x24261d28360920f 0xbd2485c1e900e9 0xd1c318490d87be))) (q (q (w 0x624111490f8b46 0xfbc03a49118442 0xec4327491387da 0x8940c749158a2e) (w 0x896171835503a2 0x245e28883b70c9d 0x193a48cc4330981 0x2bc075491b8a22)) (q (w 0xe94327491d89da 0xf8a490c517123f 0xfe403a43e387c2 0xdcc3e443f987ee) (w 0x4140a149238fde 0x249e0df82d8924b 0x11ca494c36d100d 0x24b62e6892b8baa)))))) (q (q (q (q (q (w 0x1af2497c5170ca6 0x16fc32546918d22 0x24c61f8835e8d7b 0x24c2499c3c105e9) (w 0xfcc1b04931845e 0xfce4988075020a 0x24d630e83d505c9 0xd5249bc8630585)) (q (w 0x20422849398c76 0xa1c1af408188aa 0x24ee2db85f1051a 0x24f6224859b0889) (w 0x24fe30485430a9d 0x2506158836b0585 0x19f633e871f08dd 0x1c7e047828100e9))) (q (q (w 0x1d24a1c3ed0cb9 0x6ec11d494581a2 0x15740f381eb07ca 0x17242ba865d0b7a) (w 0x10ec2af423b8bd2 0x164c46949478382 0x19ec3b986ae9293 0x1d2055c0010156)) (q (w 0x252e09a86af811e 0x1a8e35187590e05 0xb521eec06d07ba 0xd1421047038726) (w 0xb0a3acc1750556 0x73a4a6c60f071a 0xd820e5c1cb0006 0x1dfc39641cf87be)))) (q (q (q (w 0x253e42782c28e5b 0x25460ed85870401 0x254e2c081db03fd 0x68c3e985990f65) (w 0x15342aa85430352 0x137431347d38af6 0xb8a4aac619060a 0x220a4abc62103b6)) (q (w 0x153a4acc3730562 0x1d2c4adc6470bfe 0x1bb4345868f0ef6 0x1d0c35b468b8dd6) (w 0x75c1e882e28d6f 0x257621b85608dd7 0x8624afc1e505e5 0x160c31340e381c6))) (q (q (w 0x258e2ca855c92c3 0x18ba4b2c3af0ca1 0xcc070496789ea 0x25ae2ce862a92d3) (w 0x1b2a4b6c15312d1 0x1d7435a496f91c2 0x1c8c23749718d9e 0x25ce24685608e47)) (q (w 0x25d60df833905a9 0xbca366c76b0d99 0x21cc313476b83da 0x1a3e34786ce92ef) (w 0x18aa47cc8f90d9d 0x4ec08549798b2e 0x25f605d82d692f7 0x253e305894f0c4d))))) (q (q (q (q (w 0x21d24bfc3190c4d 0xd2443a49818696 0x261637480e09307 0xac40d183170582) (w 0x1a7e34f806c930f 0x25b2349c6930d71 0x1df43a546b989be 0xaa415080748e97)) (q (w 0x25b6220856a8efb 0x2626065862305c9 0x1b3a4c5c1e51169 0xc4c16546cf90a2) (w 0x21e61bb887890a3 0x26360d182af058d 0x30e06380c310cd 0x18ca4c7c2af1299))) (q (q (w 0x1c1c4c4499189e2 0xc241e182b70816 0x191c3a5854e8e0f 0x1d2e30686010c06) (w 0x118600c84610095 0x115a4c9c3a905a5 0xabc17349958936 0xac41b582c4932f)) (q (w 0x38437482c49333 0x254c4b7854e9337 0xd9a4cec5430b02 0xcac17a499f847a) (w 0x268e1cd82da9343 0x2052393c72708dd 0xce416949a58706 0x26a637980de934f)))) (q (q (q (w 0x22400a80e50095 0x26ae152841a81cb 0x239a4d6c6231001 0x1cb438c48e7865a) (w 0x11462208451098a 0x37234cc7650d31 0x1d9438949af8196 0x1dcc33d80008e27)) (q (w 0x17c0b481248cf7 0x26ce28e84c49363 0x63a4dac0450441 0x8c412e49b78462) (w 0x16ec11e49b9835a 0x26f62e288289377 0x1d9a4dfc2ab00e9 0xff403a49c18e5a))) (q (q (w 0xaac47149c387f6 0x271e1578882938b 0x1ef60d4819b0f79 0x272618283190f6d) (w 0x272e1f483e700e9 0x1074211813d11c5 0x273e09e8074939b 0x242a4e8c3191105)) (q (w 0x242e17a82f301a2 0xb1c4e9c6cf03fd 0x275e31c880493ab 0x18642c581a3129d) (w 0x108a4ecc2af060a 0xf9420f49db868a 0xc6c3c549dd872a 0xabc4ab49df860a))))))) (q (q (q (q (q (q (w 0x1f460d187d093c3 0xf6e1ed86a300d9 0x1b02351c5e90cb9 0x1b06036869d0ee6) (w 0x189a4f1c10706c1 0x16dc32e49e58b12 0x27a6045802293cf 0xd7a4f5c1a31051)) (q (w 0x11c07849ed846a 0xc6c18c878693df 0x27ce331883a93e3 0x1246247849104c1) (w 0x40c00086810d75 0x8ce119818e8207 0x189a340c23106bd 0x180c2a746bb8b1e))) (q (q (w 0x23a604788e893eb 0x1c0237ec77f0df9 0x162c41447018e1a 0x27e60ed820093ef) (w 0x108233fc67f0001 0x150c2b449fb87d6 0x26ee14389ba93fb 0x2392477c60911dd)) (q (w 0xadc49a48e5865a 0x24fe2be893e926b 0x255243cc60f10f1 0xdb446049558c16) (w 0x1f4e30887d29183 0x242a345c60d0d15 0x1a14000490b8666 0x4e34680128003)))) (q (q (q (w 0x1b2342c6a100d9 0x1a94036468d8d3a 0x1a76355809880db 0x262350c6a90131) (w 0x1afc09640998d5a 0x61e3618186825b 0x13ea237c72508dd 0x1d8c30244fb8e72)) (q (w 0x18163b086048d4b 0x61a350c77f0d41 0x1d7438d41878efe 0x1aae3ae87528d53) (w 0x1c72009c75d0025 0x1d0c39a46ad8e86 0x1a763a1869c8d7f 0x13ea361c7790dfd))) (q (q (w 0x1c3436f44fb8ef2 0x1b4638686d08dbf 0x1a3204cc70d0131 0x1dd4388468d8ee6) (w 0x19fe3ba867e8dff 0x2362c7650d89 0x1cec03640018e76 0x11be39d846e80db)) (q (w 0x2302363c7050d8d 0xe841f94705856e 0x8ee2ca823a87e7 0xb92386c2af05c5) (w 0x68c3d44711855e 0x35c074471b8f36 0x1d408283628e3b 0xe5415082a907c6))))) (q (q (q (q (w 0xe601c80928543 0x1a0a392c3f506bd 0xd9a39ac2b3056a 0x136c3c8473987ea) (w 0x213437a473b89ae 0xabc38882c50e87 0x1d7625280928ea7 0x1d8615283450831)) (q (w 0x10643be80d105e9 0x1d8e1ef8395065e 0x8c40d681e5031d 0x1dce2f485bc8ecb) (w 0x972353c3a10d4d 0x35a3bac3a100be 0x17a42b94779826e 0x230630e82e28eff))) (q (q (w 0xab24ffc19f0409 0xcf43f34a0180de 0x74c0614a03901e 0x281e1138866940b) (w 0xb8c502c1d71409 0x187415b830b126a 0x21a44ab4a0987aa 0x283611588589417)) (q (w 0x4507c6d70459 0x1aa435a40018b6a 0x28460d982d48d53 0x14e14b80530495) (w 0x15261148549030d 0x1312509c2810bdd 0xa2c2f847818f02 0xb5250ac5730aee)))) (q (q (q (w 0x16442ae4a178656 0x286e39686b09433 0x5443d34a1d898e 0x16dc2f74a1f82b6) (w 0x288e0cf854e9443 0x28962a185810a9d 0x812513c6ab0dd9 0x66c3e84a298d9e)) (q (w 0x28ae198862c8fa3 0x108c20e83e90ef9 0x1a6a517c331145b 0x92402c822b0cfa) (w 0x178432e467d8496 0x28ce36281e09463 0x268251ac4f112d5 0x1251bc0c10782))) (q (q (w 0x28ee0e18a398366 0x20a20aec6c102b9 0xc9416b45d18ba2 0x28f601982008d83) (w 0x28fe016815701c1 0x153a520c32505a9 0xf0432e4197832e 0x29162e684729487)) (q (w 0x291e26380c105e9 0x20a2524c2970409 0xfac1794895912a 0xb92526c3251497) (w 0x9d41734a4f87a6 0x9c0d2820494a3 0x294e0eb82e2834b 0x29561718a0505c9)))))) (q (q (q (q (q (w 0x65a52bc72d0991 0xecc3ea41978a8e 0xa7252dc7ad14b3 0x255a14ec06d0dca) (w 0xddc3ef46e5856e 0x7144684a5d86e2 0x1b4e369869e91a3 0x293e15b80c7149d)) (q (w 0x1532375c2b70dd5 0xaa4489454d8a8a 0x288a52fc41d0846 0xf443424a618a8a) (w 0x272c20e43d387a6 0xfac20e4a638662 0x7c51c4a658662 0x28e61958a1705ae))) (q (q (w 0x299e07a8147021d 0x28e22d8c5b10ebd 0xcac16c4a398766 0x297e1d38a5e94d3) (w 0x7ca4c8c59d1321 0x17145114a6b8516 0x1bb4347895094db 0xb524a8c8830336)) (q (w 0xe1c3ee87cb1476 0x80a537c3690706 0xcf452f4a7183b6 0x29d62f5865c94e7) (w 0x282a53bc0b51345 0x254c4ce86c90bf2 0xaec33f4a0b833e 0x31443342b98572)))) (q (q (q (w 0x148c34242bb8192 0x170c53045238e46 0xbd40f8894494c3 0x251619789cb05e6) (w 0x2941ba860b0589 0x9c05180e094f3 0x15b435586f694f7 0x18ba53ec1db12ae)) (q (w 0xcc43174a7f867a 0xa0c0c6823c9503 0xa24145865c9507 0x1e9451c87cc950b) (w 0x200c1be8a5d06f6 0x29be1b88a6e9473 0x1f761c183710fb9 0x12543c50b0c9d))) (q (q (w 0x37a544c1b5038e 0x1634019820512e2 0x2a2e385840a92e3 0x1d52546c34312cd) (w 0x6c400247558d7e 0x2a460a980da951f 0x25d250dca1b0991 0x6dc46949758756)) (q (w 0x2a56277862a9527 0x1254bc4e70c5d 0x2cc0024a99817a 0x2a763af86e69537) (w 0x18aa505c2951415 0x1d0c1734a9f89ce 0x5bc15584229543 0x57c471841a9547))))) (q (q (q (q (w 0xd1c5518a631396 0x298e275897891c7 0x25aa43dc2af10f5 0x146c32d4aa589ee) (w 0x2aa62cc862c954f 0x2892555c72d0989 0x29435c4a258346 0x2ab63a785668d73)) (q (w 0x166346869b00b1 0x1c4234dc1b911f9 0x1d5426548b7916e 0x23f628684c08eab) (w 0x29ba557c1ef05f5 0xb0a3eec7dd0656 0xcd45544a6f909a 0x2ace2cf862c9563))) (q (q (w 0x4c417a4ab5866a 0x2adc294865e956f 0x27d64fa82c29573 0x19fc39a809f0589) (w 0xbea55dc69f0d0a 0x26144284abd81a6 0x2afe18980a502a2 0xfac476856f05e5)) (q (w 0x2b0e1a58ab29583 0x2b160b580af01d9 0x221a563c0af0981 0x180c2b543b38766) (w 0x1ccc37d86ab05ce 0x110426486210e6e 0x1cce31080cb09b2 0x74c4334ac98b0e)))) (q (q (q (w 0x11042654acb83ae 0x2b3e2d1862a959b 0x5342908a1d01bd 0x29c4268aba829b) (w 0xabc4c487530dea 0x252c32f4a1d8196 0xa8c1a38913083a 0x226c2b6494b8556)) (q (w 0x2aee3a386269137 0x180c2b44ad1927e 0x13124abc95703b6 0x2adc38f4ad38882) (w 0x2b561f5841d0836 0x1d24edc16b13b5 0x155256bc16f02be 0x6a44a74ad98346))) (q (q (w 0xb0c301855295b7 0x2b7e05082c495bb 0x1a12570c4d70c4d 0xccc47f46c58d8a) (w 0x2b8e2df885691ff 0x153a4a1c5ed1285 0x1c3c21647478e8e 0x2b9623d867b8cf6)) (q (w 0x2b9e0ff88f90c4d 0x153a574c3af1161 0x136c3134ae395c6 0xbe606882f895d7) (w 0xaac15189cb00ea 0x2b6a577c34515db 0x186418282af0716 0x180c3a3862695b7)))))))) (q (q (q (q (q (q (q (w 0x27c16347478bfa 0x106a578c1a3056a 0x18644a74af387d6 0xde41ab4af5855e) (w 0x2be60db82d495ef 0x63a4b9c49312e5 0x1aba57dc2850512 0x84002412f825e)) (q (w 0x16dc50c855b15fb 0x15dc50a857303de 0x7045474aff8b22 0xe3c1c088129603) (w 0x86c045821e9607 0x2c1e3398838960b 0xc043f84b09901e 0xbfc3db4b0b8622))) (q (q (w 0x1e3a586cb0b0f72 0x1e1a587c311062e 0x2c3e58787b90626 0x3ba223c571088d) (w 0x3ba00ac0ed002a 0x13b42604571809a 0x4dc0694b11815e 0x2c5642087da9627)) (q (w 0x2c5e3ef83030f1d 0x1f9a58cc17f0841 0x197a58dc7fb0606 0x1d44898421026a) (w 0x2c561898b14963b 0x2c5658a8b170fe1 0x2c5e40783130fcd 0x1e2a58fc2fd0c69)))) (q (q (q (w 0xf7c20d48419082 0x183c30687e49643 0xe5c56b84189647 0x2c961d486c08833) (w 0x12aa593c1bf11a5 0x4dc0e744ab890a 0x7a420c82ab00ea 0xf7c1cb82f505e6)) (q (w 0x10662dd8366826f 0xd84594cb1305e9 0x7a41fd82f29657 0x16dc294865a965b) (w 0x123c29a813308e6 0x193432784230836 0x2a5a29ac62f1296 0x2ae42104b2f85fa))) (q (q (w 0x4fc1784ab987d6 0x83e155820f00ea 0xfac316865f1572 0x1cc1518b189573) (w 0x2ae61f58ab900e2 0x14cc29389bf13f5 0x18bc59683eb0cbe 0x2b5c1078420937f)) (q (w 0x197c31689bf1572 0x159a107c3eb165a 0x188422080cb0eaa 0x27ee2f08aa6937f) (w 0x34a553c5670996 0x268455cc65f027e 0xbdc0f28a989633 0x2c6658c83fd01a6))))) (q (q (q (q (w 0xbcc17b83fd01a5 0x18b458c82d90416 0x106c1f68ad69633 0x252c20d4b318846) (w 0x132435f86049297 0x181606584410993 0x252e1c983e51295 0x2c6a599c3f50cb9)) (q (w 0x133c3024b35841e 0x18842a1860d14fe 0xadc31c8aa9105e 0x201455988290ff6) (w 0x83c40c82fd1296 0x18163c982fd163e 0xbf43028b350f25 0x252e33988228c0b))) (q (q (w 0x18165978605101e 0x2c5c1848b190ff5 0x2c5e17e8793101e 0x14d410783ab1635) (w 0x1e4c17e8839162e 0x21043c7420f8c0a 0x4f41794535962a 0x150c4b642f785ee)) (q (w 0xc2440746058afe 0xc5c3db43098ff6 0xc2c3da478f8606 0x2b5a420c78f0fb6) (w 0x25b620d841d0546 0x2c563f4830f0fb5 0x2c54181831b0ff9 0x26ae1d789aa962b)))) (q (q (q (w 0x1942471c3b111c5 0x2ca40e745198a32 0x2e40024b178732 0x2c7e1ef82f29633) (w 0x87e582804b043d 0x1932582c3df162d 0xc6c3da4b178b92 0xc5c3f44b298f82)) (q (w 0x16542bb4b2f8646 0x25b455189ca966b 0x2ce61d88896966f 0xb2a59dc1ed1669) (w 0x41a160c2c10bf2 0xd840498495022a 0x5c129824d04aa 0x153a126c05d0042))) (q (q (w 0x12a2129c5430afe 0x286c06d42558902 0x154a165c44109b2 0x6ae30884290356) (w 0x1042bfc0d701dd 0x76c5644a1b80de 0x32c26a8a909593 0x2cfe2e6864c967b)) (q (w 0x2d061b583c30ea5 0x154c2a780a715c9 0x2134470898d15e2 0x18440c082e70dea) (w 0x6443f681cd055e 0x7363e2830b105a 0x100c1bb807f07b5 0x7fc10080cf04f2)))))) (q (q (q (q (q (w 0xb9c38685690586 0x21a43a786f10da2 0x68c2a987450e9a 0x150c0ed82af0602) (w 0x37a201c60d0b02 0x56422b86a98d52 0x1b3c161449b8936 0x262437d86a48d9f)) (q (w 0x2bc60c681f48d4b 0x1f523aec05f0eb9 0x2cbc59445d18ba2 0x2cbe49687d49653) (w 0x2b223eec7dd1471 0xaf42a44a398616 0x28fe18e8a3e8a93 0x263253cc2b114f1))) (q (q (w 0x1834536498d8602 0x21ee308887a94db 0x2c9a55bc3fd156d 0xc1457a4ac98b42) (w 0x2afe1c08abe95eb 0x4da593c32d166d 0x17e43a34137865a 0x2cde30f8a568e8f)) (q (w 0x29f25a0c2ff1681 0x18844ab4a7d8c42 0x2d0e31184c692af 0x26fa45bc303116d) (w 0x137c24d49bf89b2 0x254615789508937 0xb2a52ac30b14a9 0x11c42ef42cb8c3e)))) (q (q (q (w 0xc6c53c45d98bb2 0x2636308898c8bbf 0x289243dc30110f5 0xbc24d4a258c22) (w 0x254618089508937 0xba253cc5b906cd 0x27fa174c0df0de6 0xf0432f49ff8b1a)) (q (w 0x2d1e2fb856a968b 0x2092545c6cd1515 0x5c44098825960e 0xcbc17a4b4982de) (w 0x150c55d8a229697 0x6543414abb8c12 0x139c5404b4d8342 0x9fc04589ce969f))) (q (q (w 0x4924e7c423083a 0xd7a5a8c16f00b6 0x8bc12e4b538b72 0x1d6e036875a96ab) (w 0x5645abc02d01bd 0x2d660db82da82b3 0x1a25adc861127d 0xf841b14b5d803a)) (q (w 0x2d7e1f2835e87c3 0x1cd25b0c06f0215 0xb5c29a47358152 0xf54460453585fa) (w 0x1934247864e9183 0x2d961a08aa896c7 0x2d9e414858d1031 0x208a5b4c2a107fd))))) (q (q (q (q (w 0x16044174b6b8cca 0x2da25b6c7bf1052 0x2c244114b6984fe 0x2dbe2e984729613) (w 0x129a0d9c1b30765 0xe8449743b3890a 0x9841d9809296e3 0xd3420983e300be)) (q (w 0x6cc11883a10c5a 0x2c221d9c003009e 0x2dc41d98b7387be 0x2dd609c80748767) (w 0x1dd402588f306ca 0xc1d083b3035a 0x2bec5ba404b8462 0xe840d6877506ca))) (q (q (w 0x9642de43b38462 0xfcc1ff8afb051a 0xf8c1fc83650272 0xe84032805f08e6) (w 0x11142bc42598462 0xa321ffc5b7051b 0x1dd61fc828d9276 0xba40a681d71439)) (q (w 0x32c01983830c46 0x1f9c40c87fb101e 0x2d2459188230f26 0x133c0a280770f7e) (w 0x44c1fa84c10a6a 0x24c56b8365051a 0x122c3ba848500e2 0x16a41ff84730a2a)))) (q (q (q (w 0x98412e85590312 0x60402583b3009e 0x6cc11880030742 0x12e12c83c116e2) (w 0x2dba027c2af1311 0x2c1c41142e98b96 0xa844078b710767 0x2572025c2310096)) (q (w 0x1a021ffc1b50ba6 0x2da2025c3a10096 0x26e43b282a707f2 0x14d612c82310742) (w 0x3ac07882ed0ef1 0x23a413f80750116 0x16a431542ed8272 0x1dd6277828d0ecb))) (q (q (w 0x145423985b70cb5 0x6243ba83f91362 0xbb4130825d05d2 0x96409c85290a6a) (w 0x2bc277835f06ca 0x12e11883a10096 0xa32176c4e70ec9 0x8c4130825d0312)) (q (w 0x14e40488074851b 0x14ac14688e904fe 0x8c41af83650272 0x2bc1f2834c851b) (w 0xfd4317884b024a 0xfde28684e707ee 0x98e0da82e904c5 0x14341fb828d05d9))))))) (q (q (q (q (q (q (w 0xd7c12c82630366 0xe84118804b09ce 0xa9c57d80748097 0x4e402581ad1372) (w 0xe841af836504b2 0x8340c7404b8462 0x8c431a81ad1372 0x1de448e834c841b)) (q (w 0x12cc092428d85d6 0x112423382a7896e 0x24414686310b2e 0x23a415080750116) (w 0x6cc12e8afb031e 0x96410683650272 0x12c275823106be 0x165c224428d8742))) (q (q (w 0xa9c176c46b08ce 0x9fc03a808b0122 0x112213fc4eb11d2 0x14ea1fbc45b0aea) (w 0xfe4255852b0a1a 0x32c0e644ab89d6 0x20d431181db0a86 0x736400882d0f32)) (q (w 0x1efc0e68b6b1071 0x1de448e865b039b 0x1d742948b730896 0x11a42bc857b0956) (w 0x121423985b707ee 0x98c0d98b7105da 0xa340c4820d0006 0xd9409c827f04c2)))) (q (q (q (w 0x8c41af8259054e 0xa9e1d0804b09d6 0x12aa176c667101d 0x143429c43f7811a) (w 0xf8c02181cc8957 0x2db42258b0907be 0xa9c1fb852b0956 0x834146827f04c2)) (q (w 0xd9409c825904c6 0x2dc411883a106be 0x12c27580030366 0x10c1a6862e839b) (w 0x7341fc83e507ea 0xd7c12c820d0366 0x8c41d0804b09d6 0x5a41a641cd854e))) (q (q (w 0x100a0b4c3f907ea 0x14dc58442638c46 0x104c0b4845d0a56 0x44c260862f0c56) (w 0x83453181cd022a 0xd7c1b282590272 0xe845b8804b09d6 0x203a025c1b30462)) (q (w 0x5a641c81158ce2 0x7363df89eb0fcd 0x203a106c115106d 0x20dc33889f316be) (w 0x20e411883a10096 0x17ec171404b96e2 0xcc458f42598c06 0x1f7c18387da84ff))))) (q (q (q (q (w 0x1ba406d428d9616 0xfde5b5883a854f 0x20da201ca391031 0x237a209c7bf13ee) (w 0x18c422244ab8682 0xabc17f82c28967 0x2a8c1f1896c85ff 0x12bc31544b7872e)) (q (w 0xce446f45358abe 0x68c49b8a248a73 0x1d9643189408ebb 0x9223bac301138d) (w 0x12aa3ccc2950336 0x54438344ab873e 0x20b65ad86ec9003 0x80241ac30113c1))) (q (q (w 0x2672425c1a30602 0x2c92474c6110602 0xe6432648f38176 0x230615b88c09277) (w 0xde01b86990d09 0x80a34cc39f05ad 0xca416b495d83b2 0x26e60cd82c09363)) (q (w 0x235a4e3c32905b1 0x6340f948d78746 0x374374898c83e7 0x27860c488b48dd3) (w 0xb4a4fbc3430c5d 0xedc4554a1d8162 0x1b1636281e095f7 0x41a39ac7350581)))) (q (q (q (w 0x2b2c1734b09821a 0x2c96182898e9617 0x1d820dec1bd1439 0xc3c4c4476182d6) (w 0x13640658b36943b 0xd1c5594b498882 0x17cc367820496b7 0x165c40c46cf8bfa)) (q (w 0x2dae4b7855296d3 0x1225b8c3691155 0x20c14e4b738112 0x49e06e80e1024e) (w 0x16545808947043d 0x2dde00c843c96eb 0x145c42e82350f39 0x2dee4f6847296f3))) (q (q (w 0x2dec4dd865d0fb1 0xdac402835f16c6 0xda4340836906fe 0x1ec25bec36b100a) (w 0xda45be83f5125e 0x186c1b588050702 0x2df62dc8472925f 0x2dfe5b1864d0e4a)) (q (w 0xdac402892f0fb2 0x24be1b4861b06fe 0x20125c0c3751009 0x16e43e6872506e6) (w 0x2d8c32684730b9a 0x1e7240ac369102a 0x193448d84730b9a 0x24bc40a491b96c6)))))) (q (q (q (q (q (w 0x22c240ac61b0662 0x186c4d648b186d2 0xf944f38472925f 0xd343268b63125e) (w 0xda406c82bf102a 0x2e0c31189229707 0x20fa40ac8151162 0xe0c3d24923934a)) (q (w 0x13023d7cb030f5e 0x14a221cc0b90872 0x197c4d2c43909ce 0xd845bd8005020a) (w 0x12c30d892307ea 0xda440a83310f5e 0x9344f486a69607 0x464244848f0906))) (q (q (w 0x1402e8b7b1606 0x12c1b083f3020a 0x248c1b483f50e4a 0x205419887af0c36) (w 0x1f741b588128233 0xe343e6424d900a 0x93408c89071026 0x20ca08cc8150662)) (q (w 0x1ffc23986210bd2 0x279c15082608913 0x142398061046a 0x17a43d542618d02) (w 0x9843d084730c42 0x19741b48489071e 0x122631187fe84c3 0x24ba353c6230f41)))) (q (q (q (w 0xf944d6426184c2 0x205430d82610f43 0x36415f8119069a 0x1eae08c892e84c3) (w 0xa8424881051349 0x1454090436386c6 0x2b5c4ee877d020a 0x1a040028363045e)) (q (w 0xafc1a680650cbe 0x12241c786a701b2 0x46440a83690f56 0xd3430d87a104c2) (w 0x98606c82bf0232 0x98440283770911 0x1f22130c119102a 0x12241c683638c46))) (q (q (w 0x46640a811904c2 0xe04130c6230fe1 0xe0c13044918d4e 0xcd445886818912) (w 0x9823d0c119068e 0xd1c3d0836306fe 0xb0a08cc119066a 0x186c41d426190ca)) (q (w 0x1e8621b847286c7 0x1fca3d5c61f105d 0xba42ae47c98c46 0x1f7631187fa8f9b) (w 0x192a3f9c6230fe9 0x227a2abc4c10aae 0x20562ab885d0b92 0x20ce3de87d10f65))))) (q (q (q (q (w 0x2052458c3b91155 0x1c6a29ac5350c52 0x64429a88331162 0x1c6e27387f28a6b) (w 0x1fce311861f0ff1 0x14d23fcc62b0b32 0xb14161809b014a 0x205646287aa8a6b)) (q (w 0x208c41481cd15c5 0x14d2419c5fb0be6 0x46417e85fd0be6 0x208630f88208a6b) (w 0x1eb4491c8b10fa9 0x1b3c55f8295125f 0x73426f89a58066 0xbf42f98b690f7e))) (q (q (w 0x2054315857b0232 0x26b641c87ab057e 0xafc29a88631065 0x18ac2bd89ad102a) (w 0x22542ad45359072 0x1114314877f095e 0x1dfe3d5854b09d6 0x73440c8b671349)) (q (w 0x20ce15f85f30f7e 0x14d426784eb0efe 0xd8c08c82fd1072 0x1dfe31187f68a6b) (w 0x14d629a83350fb9 0x2afc04d88fd0f59 0x13642fe85f31336 0x21842048553084a)))) (q (q (q (w 0xb0c01986ed0d9e 0x1efc0e688231032 0x17f42f985971052 0x15ec08c82fd0bf6) (w 0x19cc15f88150c56 0x1fe208cc7ab0a6a 0x14d208cc119066a 0x46608c84e71296)) (q (w 0x46440783310fb9 0x14d658983608233 0xda412683f51655 0x15bc32e424d8c7e) (w 0xdac40283f505e6 0x133c4198b068fef 0x166445485970626 0x1fe608c862f0c5a))) (q (q (w 0x46431683630fee 0x1a0445584908fef 0x1fdc20087f906d2 0x2a5c41144918f56) (w 0x124624881190fef 0x1f3a3fcca971041 0xddc1c6880507e6 0x23c0bf88ab103a)) (q (w 0xfac532841b156e 0xda408c80d90f92 0x186c40f84911012 0x23e08c862d0b2e) (w 0x11cc1c585cd0fb1 0x2c145c0417f8f62 0xfce406877f0f52 0xa3c3d28af30d4d))))))))) (q (q (q (q (q (q (q (q (w 0x1b441638205014a 0x68c2a7874d0de2 0x17ec2fe85f30066 0xe2c2e687b2858f) (w 0xb1a3cdc79b08e6 0x5fc1f9879b062e 0x19345b188ab0b7e 0x5fe1b4861b01b2)) (q (w 0x14b430d83f7107d 0xfce56a88ec858f 0x932244c8130912 0x14a2126c36907e6) (w 0xf9420e865f02be 0x201412686810d4e 0xb1c2448377071e 0x23c0bf836901b2))) (q (q (w 0x12442cc88a90a5a 0x23e08c862d0af6 0x5fe08c8b690c59 0x9364068ac10efd) (w 0x192c28b86b90f59 0x1adc430854f0b7e 0x68c16186ef0dda 0xfce2fd85fd0be6)) (q (w 0x1ee43118ac10f6d 0x15ec1b1824d07e6 0x2c3c56087c487e7 0x3641f983170f1e) (w 0xeb43d643f38c36 0x49c1f580a50836 0x29b440787dd0faa 0x218410082691072)))) (q (q (q (w 0x1bb414786b70d1e 0x68c16186cf0dde 0x17ec2fe85f30066 0x15ec163824d0f7e) (w 0x22a4047817f07e6 0x18bc26784910b32 0x1efa047c1190c5a 0x18b42cc808f062e)) (q (w 0x209a047c7ab0232 0x2b044054127952e 0x1244317871b152e 0x464047862d024e) (w 0x46404787f90c36 0x2062047c617106e 0x187c41841198b1e 0x5fe21a84c0824f))) (q (q (w 0x22d2126c89910ad 0x2d8c23942c783de 0x10e628a843887e7 0x122628985cf0c95) (w 0x2332248c1730a81 0xfd417d45f39132 0x20a42c488188bf7 0x49e30b81268d03)) (q (w 0x1e92353c5c90ac1 0x201a35cc80306ea 0xdac3d146cf86d6 0x204a35cc6b90702) (w 0xe0c40146cf8d9e 0x1b3e15f86cf14ba 0x15d238dc5e90af1 0x14623bfc579127a))))) (q (q (q (q (w 0x27b423985198baa 0x21dc04787928f1f 0x1e6e27388c4811f 0x2b1a047c08f106d) (w 0x17b43bf47a38a2e 0x1ea61d1864c8f4b 0x1f7204ac0950155 0x58c03a408f811e)) (q (w 0x71c2b040ab82ea 0x2bbc11047b18876 0x7b457747b783da 0x23e30b808e8f8b) (w 0x20e23e4c5cb0ac1 0x20401a47cf8ce2 0x186c3f6403588aa 0x228416a4081811e))) (q (q (w 0xbea3ecc8df05ae 0x121f8c1f107e2 0x5c02647ed8162 0x1bc09980e90ff3) (w 0x1fac1c387c69007 0x1cd41614809920e 0x1b4c1164735969a 0x202e40182d88da7)) (q (w 0xbec1af828303e9 0xbec0c6835e9027 0x20564e084c6831b 0x204a3ccc37f0f31) (w 0xa0c578418d831a 0x207e54e89409027 0x2086303860b0fd5 0x26e216ac39f05a9)))) (q (q (q (w 0x1604536482786fe 0xad456f48318a86 0x164c2f947358e6a 0x20ce30889408be7) (w 0x1d5241fc3a30f8d 0x1d5630284d10882 0x134622084d10989 0x184430085ff04c1)) (q (w 0x17fe158881e84c3 0x180621985a108d1 0x2c0447f481f808e 0x2d447b48638b2a) (w 0xb0247ec333112b 0xcdc31748ff8352 0xf3c1e487ee866f 0xb940668aca920f))) (q (q (w 0x1564326493d85c6 0x15cc0c48a6a8ab3 0xc7c3fe49a58aee 0xc3440849ad860e) (w 0x10f23f8c9ad0fe2 0x76c4fe4811803a 0x27a609c8106935b 0xafc30788211079)) (q (w 0x1f5c1b887ca93db 0x1f5e2ce88cc8f97 0xd961af89e906c9 0x2de411a892b0ca5) (w 0x2b62495c3a306ca 0x17dc2aa49e98c22 0x19b440745518aa2 0x17de1bf88828aab)))))) (q (q (q (q (q (w 0x2d522aac5551045 0xcfc44a429f853e 0x11262b1844893fb 0x20ea52ec0311595) (w 0x223c4a445558aaa 0x29ae1a588c294cb 0x1f52536c5d50ca5 0x1c244284ab78f1e)) (q (w 0xc4c14a819b0816 0x214613a85688e13 0xb5a560c32b05ad 0xa544ff4ac78682) (w 0x2b66193869a95ab 0x12003c00700b1 0x9a43704059816e 0x285c00f8848816f))) (q (q (w 0x20141cf835f1582 0xcc2c782048dc3 0xc7418f87949093 0x55e0ab869e9583) (w 0x2b7e2a185811445 0xb5616a88a10d31 0x1ed2450c04101e1 0x20e2146cb0d051a)) (q (w 0x1bc06b4ae38cce 0x268e0e189a295df 0x1ea2578c511123d 0x1f9a3e3c7c7115e) (w 0xdfc48d48af951a 0x254a48dc3690702 0x150c14a819f16d6 0x19345b18b7c951b)))) (q (q (q (w 0x2bce1e0890706be 0xd92536c50f14d9 0x2912581c5db0b72 0x29161d187a914da) (w 0x55a536c059158d 0x20fc3e341578296 0xae615c82e48f8f 0x7ca20cc1070831)) (q (w 0x123440841f38506 0x14e61d585389023 0x1c42386c08f0e19 0xea44be4711811e) (w 0x181630f8604907f 0x2d0228cc3b90a31 0x68c4744b05811e 0x20061b7880091d3))) (q (q (w 0x17da4d6c5811359 0xe943c745f78622 0x253e047894e8f1f 0x22da3a9c08f0ea5) (w 0x18443ae48b7811e 0x200e09e88028ebb 0x1a3aac61f0ea9 0xe9455b400780f2)) (q (w 0x536064814c956f 0x1eda55dc5811575 0x23c2ff47b7865a 0x134630f84d08bff) (w 0x202a384c37f0e11 0x188c352413d827a 0x202e311893c8d4b 0x53249ec6211359))))) (q (q (q (q (w 0x185455d414d89aa 0xf041e486e0935b 0xc7418987b48dc3 0x2c40e482d89577) (w 0x2c3e27388c68163 0x20dc43ac8750f25 0x20dc1a187929657 0x22643254b2b9656)) (q (w 0x2d362cc862a9683 0x1fea5aac4f50aa9 0x1d0c41a4b69879e 0x246c5bcc87b16d7) (w 0x17fa5bdc8390ff6 0x2da45bd4b7d8c76 0x2da620086550aaa 0x1efa2ffc6110bfd))) (q (q (w 0x1e4c3f3887716d2 0x202a5b4c6671656 0x14c4f480cf0852 0x1b7443087d50e22) (w 0x2d9c2df83a310d2 0x1eb437386ed1032 0x21ec53188570c9e 0x142c49083cf055e)) (q (w 0x68c41c87fb105e 0x2dee32a84010aaa 0x1b4a015c02b14b9 0x814369c2950532) (w 0x2d9c2ff85450056 0x74c04b81291032 0x1c3438886eb14c6 0x1bb434787fb105e)))) (q (q (q (w 0xd541ab808f10d2 0x68c4a086e70dfa 0x241c31d82b10c22 0x20e204bcb7b100a) (w 0x19542aa80971236 0x21dc3df8401051a 0x1e4c3f3866716d2 0xd2c31740979656)) (q (w 0x19542008b55012e 0x174442b40978f26 0x20a2146c2af0bee 0x22bc2aa4097812e) (w 0xb0a2e8c6550802 0x1d3c426856b0c06 0x66c0ff86c90d96 0x183c1c1808f052a))) (q (q (w 0x2d1c14645f78622 0x1bd437b884d0d56 0x76c41a85870882 0x23c3fd8819079e) (w 0x21dc51a87bf0a96 0x1954200855515c6 0xa363c980970ba2 0x2d542aac8c5105d)) (q (w 0x1e4c14684010caa 0x2d5404b8a6b012e 0x25e32a84010f26 0x2cc0bf428d906e) (w 0x17460e886048167 0x2b4a333ca9911ed 0x2943a948af8e5a 0xc262008308920f))))))) (q (q (q (q (q (q (w 0x1ac248dc0cb14ad 0x135440b4a579556 0x251c002481789b2 0x1a34394849e94bb) (w 0xc2437087e6893f 0x2a0c17d47298626 0x194c1af8b1316a6 0x242628b83a51212)) (q (w 0x1eca3cec92b0f39 0x24223d9c7bb148a 0x1b84579478f8f1e 0x1f6c3c7879e8f77) (w 0x1f1c3cfc37f070a 0xe043ce47c781b2 0x3643cf87c7156e 0xf3c1e083690f76))) (q (q (w 0x1b841cf8af28f3f 0x1eee4c282c08dc3 0x1eec3e3c0a50f59 0x24843df803309b2) (w 0x1f9c20387290f7a 0x1eea3dec79f0dc2 0x1e7426c80a513d6 0x1ef43d98ab70066)) (q (w 0x19b439483c10fce 0x20643cf86e1080e 0x19b63368822880f 0x139c31783350ff5) (w 0x101e1e784070cda 0x11040528a5701c1 0x1eb441180330a3e 0x2bfc3df8819105e)))) (q (q (q (w 0x287c40b84450caa 0x1ca406c878f049a 0x1b8432a80810fce 0xf3c3fd83c1080e) (w 0xa3457183c9100a 0x1b8637882c08103 0x101c0408ab50ff5 0xa341e483cf100a)) (q (w 0x22b4581408195c6 0x24845b1864d0c9e 0x29438443c9873e 0x1eb43ea861102a2) (w 0x2bc43df87e71052 0xf243368a870746 0xf3e05287ba8793 0x101e14a8a8b13fd))) (q (q (w 0x32c0a889a91269 0x1fec3d6803309b2 0x2c3c18489170f7e 0x37a184c8190cda) (w 0x99c36984090192 0x1adc3478355040a 0x1b9c37786ed0dfa 0x18444a085450a8e)) (q (w 0x7341b582b10bfe 0x2d9c26c87e71052 0xc2455d863b0066 0x68c41943098f7e) (w 0x68c2c68a2906d7 0x201418488188813 0x204571828d0792 0xc24126866c8613))))) (q (q (q (q (w 0xdb4203424d95c6 0x54405288b68613 0xf261a08a9686db 0x19b2203c0bb158d) (w 0x1a622ffc24d0792 0xdb234cc39f1172 0x1f9c3d684d90196 0xcd457887fb1032)) (q (w 0x1a921b6c4e70c5e 0x20bc30882af0a86 0x18ec41487e70ff6 0xcd45a6836d100a) (w 0xa34273862f05fa 0x17fc126808115c6 0x167c54f40818cda 0x206336824d0102))) (q (q (w 0x20da126c39f0c9d 0xcc18440818102 0xdb62ce88d28613 0x1eb43ea81510e09) (w 0x201441787bf0ff6 0x231c48b839f076a 0x298c278828d0792 0x17fe3f3808115c6)) (q (w 0x1eb43a680a50dc1 0x20142df83a5144a 0x18442a18b7d10ae 0x7343df8829105e) (w 0xa3418982bf06d2 0x13c457189790bfe 0x2042788acf0102 0x23ea040c081146a)))) (q (q (q (w 0x204336428d8b3a 0xa2406989a08103 0xa2619588b500e6 0x234024801711a5) (w 0x5e219846908ca 0x2a1a024c07b0221 0x5a03dcae30102 0x19b2040c4eb0b3a)) (q (w 0x1cdc262407b80f6 0x131603d883688cb 0x13122ffcaad0ecd 0x2a7443c466d8cd6) (w 0xe1c49446a58562 0x8a449c43878f96 0x16ec54146d3857a 0x1c2606582a68dc3))) (q (q (w 0x1522394c13b0a51 0x17ba0c9c19303aa 0x11ca143c5bb050e 0x2d8c2a4c64d0b6e) (w 0x1d1c4a7478f8cba 0x24042e7855a8f3b 0x1ece1fa82f28f3f 0x7d2354c6a908a9)) (q (w 0x19c441b42898512 0x18bc2d1834c8f7b 0x1a923e5c4f10c56 0x226441446a58c72) (w 0x215e24284a89067 0x1fbe15782b10fdd 0x191a456c3a516fd 0xb5245cc11108fe)))))) (q (q (q (q (q (w 0x37a16ac3410956 0x32c45b44ab8d66 0x23ee1748560916f 0x242631388731439) (w 0xbea48bc8bb0cbd 0xe7420342fb87f6 0x1c26384885e880f 0x24a628d85e1137d)) (q (w 0x24ae1e08b450cba 0x6a406582610991 0xabc26c84410a86 0x1f9c40c882f1052) (w 0x20e45a689bd1646 0x2d342bd859f0fe6 0x3642738a9f0f96 0x1fec41189858802))) (q (q (w 0x1efc20388090faa 0xf244c24407906e 0x1efc41187fb0faa 0xe1e41b8407070e) (w 0xf262e281a904a5 0xbfa1c3cb07070d 0x1f9a203c6110352 0x101c414480995f6)) (q (w 0xf0c02786f5109a 0x1b9c434804e930b 0x2d044c28808937f 0xe1c28b8921100a) (w 0x20261c38b710ff6 0x248a4c2cb2f0c95 0x1fda1c3c3871012 0x2c1c1c38837066a)))) (q (q (q (w 0x1d9412948098f7e 0x1f9c41786110352 0x192c2df88291032 0x18b42d18aa90a2e) (w 0x201419a8ab50faa 0x202457d87bf115a 0x197a1c3c387106e 0xb2a3b2c65d1252)) (q (w 0xd043f380cb014a 0x16643fb8819105e 0x208a404c7fb0b46 0x20260a88809153e) (w 0xe1c41b86730f5a 0x123c2ee48ad9072 0x27ae40088049253 0x1be435586bf154d))) (q (q (w 0x110415b89890dee 0x2064402892b0196 0x133c41482d50a86 0x1fcc417857b0b46) (w 0x2d94437862f1566 0x1a5216ac7fb0682 0x36c5a286b10a36 0x188c0a88695916e)) (q (w 0x205c3f9c0a50196 0x21be29685a30fce 0x18ac26787f30fcd 0xb543fd880910de) (w 0x22b441b83870f5a 0x1a5606586948fe7 0x133c27387e3014a 0x1efa3f1c62302a2))))) (q (q (q (q (w 0xcd433347f38fe6 0x170c2e387208ccf 0x36c12982770192 0x21844d986050ace) (w 0xbc396874f0d6e 0x1eec37386ef0dda 0x2940d486110582 0x150c22086670fce)) (q (w 0x1f544148819070a 0x1fdc41787ab0f5a 0x3644c58ab51562 0x18d454b8817143e) (w 0xe1c19a862d0af6 0x9de3df88370fe6 0xa621480290d51 0x217a1c3c5430ec9))) (q (q (w 0x41c39c42a7854e 0x11b403581028acf 0x1c1c133822d0536 0x1b5433f86e306ae) (w 0x1b0c1aa81830d06 0x213417f82af0c72 0x183c1e1804f0dea 0x2a5c1a087e680d7)) (q (w 0x2092081c8371296 0x40c3f58341152e 0x172c2ae4103906e 0x183c308882a8307) (w 0x6ec2cf87cc84cf 0x28841ae865c8537 0xa7c132812304ba 0x85458c84c11022)))) (q (q (q (w 0x18ac3e58b4d0426 0x100406c8a970a1a 0xa6c1d0804b057e 0x40c13b88370766) (w 0x97627388228247 0x48e41b8123160e 0xd9a132c3c1009d 0xa6e23885ef045e)) (q (w 0x11cc11a85b704bd 0x197c32e88bb0536 0x217c3a1826484bf 0x1a542d1881684cb) (w 0x287c04787f50c56 0xa7e4db80048537 0x149c23985eb00e9 0x197c32e805d00c6))) (q (q (w 0x1f1c132405d84be 0x10043d7829f00ba 0x8541098211169a 0x18ac2cf8267152e) (w 0x29414d405d8ff6 0x9dc02e8b070f4e 0x1760818123106e 0x139c15f87e30f4d)) (q (w 0x1fd2031c837160e 0x139c03187ff0ce6 0x40c41b812300ba 0x18e0658b0480bb) (w 0x48e08e897b0a75 0x48c0a2806b1071 0x29c04f84c11022 0x100436780630136)))))))) (q (q (q (q (q (q (q (w 0x1f1c286810d04ce 0x167c13387fb00c6 0x364273862b0f96 0xafc41b82770482) (w 0x40c200805d100a 0x2a5c4a5405d8766 0xbc2035c837066a 0x1b9c060874f0ba2)) (q (w 0x2092081c9990596 0x17419a8a9700d6 0x1a9202ec7bf106e 0xb543f3406b811e) (w 0x1f9a091c83700ba 0x17413b812315b2 0x84649687a88247 0x54405284d50d29))) (q (q (w 0x23c3fd87ad1012 0x2dc20542139162 0x3243a7870b0c0a 0x1b9c42983c1005e) (w 0x2664081899b0596 0x206440b8611014a 0x20a43d6882f143e 0x2ad45588a970c6a)) (q (w 0x1ae410982b1066a 0x10040918211100a 0x9dc41b88b10482 0x287202ec7bf00ba) (w 0x17205bc2b70786 0x1d6c2f341038f9e 0x8160d182048247 0xbca109c32505e5)))) (q (q (q (w 0xc9c47b42158312 0x99614a87be84bf 0x17144ff896f0aa1 0x9de2c68295033e) (w 0x1e9214dc3c30dc9 0x138c4a741eb83d6 0xb562c4829f8636 0x279219ac6d112a5)) (q (w 0x1384313435d89c6 0x11b651888928767 0xa2619582891169 0x163639c88130bf5) (w 0xf822e8c43108e5 0xf861d08ad7045e 0xb0a2f3c3e316a5 0x17be15881a906e6))) (q (q (w 0xadc38086fb0449 0x76c4e9894c844b 0x199e0cd82af0602 0x63a34ac51f0995) (w 0xa1c32e46a5847e 0x23ac16446a986be 0x293c58546b98c22 0x127429746cf856e)) (q (w 0x162c313449d8e56 0x1b8e25788c48dab 0x4b2372c6111101 0x148407a84cb0e62) (w 0x1cae0528b3c8a43 0x1cc64348a5107b5 0x10223adc6390ebd 0x3fc09644098066))))) (q (q (q (q (w 0x55c15d8523078e 0x1c3c37f87130d1a 0x7640ea867b085a 0x6940ff847b005a) (w 0x1d742a9820514c2 0x6a415885430b02 0x2184347885306e6 0x102430885ef0dda)) (q (w 0x11f42a840ff852a 0x14aa096c5c70496 0xdfc47f41418282 0x72c0c4877e82af) (w 0x140f384128397 0x18942bd88430aea 0x182c30487e483b3 0x11f606589068577))) (q (q (w 0x251c5474523962a 0xb0a2d0c8d50b42 0x1c243c9468d8fde 0x1c3c1c787ac8e1f) (w 0x181443682528e1f 0x1be435f84d08c0b 0x5600a857089a3 0x24e407a80f9140d)) (q (w 0x195a2b8c63b06ae 0x5d41f146578f02 0x2c4235fc4230836 0x256a218c5150862) (w 0xf3a28ac8e10eee 0x15bc2d4476582a6 0x1e96107805c8f03 0xf861d083e10241)))) (q (q (q (w 0x45e0018117017d 0x1e9e2df84250aa1 0x27123d4c89d0c95 0x1eae211841d07d2) (w 0xd723d7c0f506ad 0x22c2bf47bb8c12 0x13dc2d4457f80de 0x36a3e3c9f70c5a)) (q (w 0x2d5a063c0c7028e 0x162c1d947cb829e 0xcc1e747e38c12 0xac41ac43cf89be) (w 0x16243a382d48fcb 0xec44ed42d58636 0x1fce1a286be8b13 0x1fd615883770585))) (q (q (w 0x1772404c3df06bd 0xe6432748138916 0x107415483e2902f 0x13b440f48258846) (w 0x21b61d78b3e903f 0x12e625c84bf01e1 0xd8225fc0ab0ec5 0x220632f886f9176)) (q (w 0x183c345874b1105 0xaac1f1468b8b8a 0xd141cc86bf083a 0x1efc20187fa8e97) (w 0x20843f444038f26 0x7143e447e98c1e 0x1f2601989f8838b 0x2276573807f0401)))))) (q (q (q (q (q (w 0xd3a243c4870951 0x22b620f841d054a 0x22c60cd858515e9 0x20b245ac19b129d) (w 0xabc18286e50352 0x1ba618586e8916f 0x192a462c3e50cbd 0xd1c31748eb8a26)) (q (w 0x22a6454882e920f 0x16922d5c5630b55 0x158c2d345a58ac6 0x210e2b188428b4f) (w 0x20ba2b9c573105d 0x15d441745778aee 0x15e62bc882e8aeb 0x7da0fac56303e9))) (q (q (w 0x164c41741f78ac6 0x165e2cb882e8b27 0x20ba2cdc59b105d 0x165441745998b32) (w 0x16462c8882e8b2b 0x20ba2d4c5630b51 0x17a441741ed83da 0x17b62f6882e8bd3)) (q (w 0x20ba2b7c56f105d 0x79c41741ef83de 0x7c60f8882e83cf 0x20ba11dc23b105d) (w 0x1dcc417492b9292 0x252650c882e8ee7 0x20ba4a2c945105d 0x2aa4417494b9562)))) (q (q (q (w 0x25ee531882e92b7 0x20ba4cdcaaf105d 0x250c41749b7942a 0x274e59a882e9287) (w 0x20ba4edc56316d9 0x17cc41749e596ea 0x1dfe3bf882e8be7 0x20ba3dbc7b7105d)) (q (w 0x1a8c417471b8e36 0x1dae3b5882e8d47 0x20ba093c563024d 0x1f1441742c7858e) (w 0xfc61f8882e8f8b 0x6324d2c9a5105d 0x218c417418d8ac6 0x27e6532882e90c7))) (q (q (w 0x20ba503cb3b105d 0x158c354497992f2 0xa262b182888d53 0x1632371c6e3105d) (w 0x258c417458d8ac6 0x1e6e3cd882e92c7 0x20ba0e5c1cb105d 0x158c14341eb83d6)) (q (w 0x1f1e2b187c6850f 0x217a2b1c5631425 0x2a42417c0a5071e 0x11d42394a13814a) (w 0x20a4212842f0d4e 0x66c2c7829e885f 0x26e214fc3730562 0x16442af44758716))))) (q (q (q (q (w 0x15c61bc85708d4f 0x1c945418283097d 0xa0e19787b316a6 0x2d4c5418b130bf5) (w 0xa0e14181cf0e4a 0x2c8225fc87f13b9 0x19bc41147b38662 0x1ecc41b8931097e)) (q (w 0x203c392828304a2 0x1c9459788388e4b 0xa0e40782830482 0x2ae2392c397122d) (w 0x2a0c58f85fb065e 0x1ce61ca87250e72 0xa0c39c872514f1 0x51c3984283901e))) (q (q (w 0x217c38786e7029e 0x29429180cb09b6 0x183c157808f01b2 0x1c9626b89608e1f) (w 0x24a42ee84850a81 0x208c2db817909d2 0x1c3c33787930cba 0x1eb41ca83690caa)) (q (w 0x18941cc8839072e 0xf9414187fb060a 0x203c40283930fce 0x139c20a85408e1f) (w 0x1cac398c8230fee 0x217c24286ef0d6e 0x29458d89290bba 0x260c32e87930b6e)))) (q (q (q (w 0xa0c3fd870f106e 0x1eb41ca836907ca 0xe4c3f3860f072e 0x203c40283991072) (w 0x1ce64e2834e8e1f 0x946128822f097d 0x1a9a25fc48f08e5 0x1ece2ec89bb0316)) (q (w 0x122c3d982510e51 0x23745af86a908e6 0x279c32e83f30cbe 0x1ca446e47b387ca) (w 0x221c4374729901e 0x271411e834f0316 0x14cc20e841f04f6 0x279c394825109d2))) (q (q (w 0xa0c3d988dd0276 0x107a0c5c80f07ca 0x44c057841d0e72 0x62c26088bb0176) (w 0x4ec239848f0916 0xa0c3d988dd13ce 0xf9432f880f07ca 0x1c3c4078b5f101e)) (q (w 0x27cc41b4113900a 0x1502128c8390317 0x12141fb84e710fe 0x17642eb822f091e) (w 0x8be12888390b72 0x278a128c5b916dd 0x94411e8073050a 0x16e4001880f045e))))))) (q (q (q (q (q (q (w 0x4940b983f6845f 0x16e441c84730926 0x203c11784bf0172 0x8be2dc83f30b72) (w 0x1e4a128c9f31071 0xa1641b82839306 0x9441428b1b08f9 0x20e415f860f071e)) (q (w 0x70c2ec447d8ff6 0xc54c82db111e 0x2e425f8b508a67 0xf8c1ef847d0f5a) (w 0xd7c29987e70782 0xfce117880f07e6 0x179a23ec0b906c9 0x14341fb44bf96a2))) (q (q (w 0x20e423e8365097e 0x145c05c84be88fb 0x14ce5438822897f 0xfcc23e84bf06c9) (w 0xd92117c80f045e 0x100a1f9c33d12fa 0xfdc55188a91322 0x141b2804b0bb2)) (q (w 0x20dc06c88390bce 0x16e44048251050a 0xfdc4a8879a88fb 0xa341c688190066) (w 0xd1c3ea85d90f7e 0x141b2847d0096 0xa141f987e70c1e 0x1fec41c8251106e)))) (q (q (q (w 0x1b9223ec5b91012 0x20da25fc2af137e 0x179e1f985d78cd2 0xe2c372c9210f59) (w 0x1fec2f387e7097e 0x20da25fc5331012 0x12fc58d830f07e6 0x228a1f9c8090ff6)) (q (w 0x19a414244bf8676 0x20cc597853307e6 0x16e45a983c108fa 0x217440b43f39076) (w 0x2014407822f07e6 0x9042ec447d8226 0x1eb402587d48bcf 0xfda387c38f071a))) (q (q (w 0x94441b8729952e 0x12c1b247399072 0x122c26042318462 0x12421b2c473091e) (w 0x177424283f70962 0xafc05f804b1252 0x111420189b68097 0x12c1b284eb0c52)) (q (w 0x20dc1988349068e 0x1441c83f304a2 0x12c501818a8097 0x203c11787391072) (w 0x12e089880508fa 0x209435f81630ef9 0x9ac03f80368227 0x20d409589531096))))) (q (q (q (q (w 0xc04157808f05ce 0x1c3c402403783b6 0x4c4357407f86ee 0x1c0a098c41d04fa) (w 0x28ac3fd4163908e 0x199441d422f8196 0x74417883eb06cb 0x1f544de81a90c0a)) (q (w 0x20e41d687e71646 0xd1c4718b2711e6 0xd1c47a42f19052 0xbc4ca43f387ee) (w 0x13fc2818720805f 0x3f427d872e87ef 0x14bc24c87211366 0x179432b43f787ee))) (q (q (w 0x195a1ebc63b07ae 0xbc1fb85e31266 0x18ec0a987190e7e 0x147c457844107ae) (w 0x17ba017c90d100a 0x1f5423286110de2 0x26844d5851b0fce 0x20ec1f5865f041e)) (q (w 0x1eb41f98839005e 0x187c22082f1100a 0x167c2cc890d1052 0x32c11787fb0af6) (w 0x1e4c40c88230192 0x133c27784eb09ce 0xbe1a380c1120e 0x16fc4de88551071)))) (q (q (q (w 0x23641d68b308193 0x20ea117c4010faa 0x203c3c984c500ba 0x189417e83470696) (w 0xe6444042f183f2 0xd1c4ad43d787ca 0xfde2e487d687e7 0x25e2232c3750591)) (q (w 0xccc3b5448f89ee 0x12662df893a8923 0x1082258c38b11fd 0xe643f944e79396) (w 0x15ec0c8894e89f7 0x3bc1108219099e 0xfb448980ab0082 0x1d4c17180c103a2))) (q (q (w 0xd14305808f0782 0x9ec0974503860a 0xd7c0e787ab1642 0xb0a097c39907be) (w 0x30a13dc2b106ea 0x30e07080dd029e 0x2ac0ba83e71215 0x1044e5890a86bf)) (q (w 0x12d41af80f107cf 0x24721afc345095a 0xcb409744ad808e 0x1e7c11d8472825f) (w 0x14be2c988cc8477 0x167e31e80fd06ad 0x1e92058c3290161 0x223c45945c983f2)))))) (q (q (q (q (q (w 0x17961a187c68bc7 0x52302c0fd021d 0x4141f0401581a2 0x416150877d049e) (w 0x22da042c0850445 0x15da111c38d0b8a 0x112440f424f83a2 0xf2630783c88543)) (q (w 0x1eda1f0c4ed08d5 0x228231ec59b008e 0xadc3ad465782ea 0x1afe4e582f28d5f) (w 0xb62387c33911ed 0x18fc0814719864a 0x6e60dc8a768207 0x239a354c3f50d51))) (q (q (w 0x38e05581e901c6 0x268a273c04109cd 0x28ac4d2472f817a 0x1b8c35347398b22) (w 0xe00180be8dc7 0x1112089c3950225 0x135c569473f92f6 0x1e6e27189608eb7)) (q (w 0x1d6e3ad89c10e49 0x1e9643d8a271279 0x208a3d9cb4f1045 0x13c441147c792ce) (w 0x1396272882289e3 0x208a0b9c1731045 0x142c41144f589ea 0x13a627488228a17)))) (q (q (q (w 0x208a288c5111045 0x5b4411417182e2 0x1436286882282db 0x208a250c4a11045) (w 0x1424411450f8a1e 0x149e29388228a13 0x208a298c5311045 0x128c41144a5894a)) (q (w 0x13ce27988228947 0x208a0bcc1791045 0x594411416782ce 0x5860b0882282cb) (w 0x208a0bdc17b1045 0x1504411417782ee 0x14de29b88228a83 0x208a29dc53b1045))) (q (q (w 0x14fc411453d8a7a 0x14a629685288a7f 0x1fa2253c52d094d 0x13b4059452d8c7e) (w 0xdae188836a8167 0x13a203c37f080d 0x18442f7404f8606 0x1eae19687aa8bdf)) (q (w 0x17223ebc60f0fe9 0xd1432b45c981b2 0x186e30d86948caf 0x1c9234ac3030e55) (w 0xd1407147258c3e 0x1cae1838a0a81c7 0x1452204c3130811 0x161c3e445158c1a))))) (q (q (q (q (w 0x1d6e30f875a8b0f 0x2b723e4c3071519 0xc7418447e98c22 0xa9e18182a68613) (w 0x1c2207fc31101fd 0xc5c1e747098606 0x1a2e0cd868a879f 0x148a0a4c1490a41)) (q (w 0x7e40814521857e 0x148e18586ce8207 0x1b3e27981790a81 0x25a23f9c3ab0a65) (w 0x5e407647f58646 0x205e29386609013 0x272c4e280450431 0x6bc0f2895f05ee))) (q (q (w 0x5ec29f41af864e 0x59c03a42f7894a 0x189c11287709047 0x180c16f856a844b) (w 0x20964e4894e85bf 0x280205fc10d017d 0x133c2a0486f80e6 0x22061d58a4090ff)) (q (w 0x69c07e80f91419 0xb2457b83550da6 0xb2615886f10e02 0x1ea2443c07d02b9) (w 0x25aa3d4c4890a16 0x13d44fb48a189e2 0x10b438987229147 0x1c8e1d589a68e27)))) (q (q (q (w 0xd443dc862500f5 0x2d419d80ec80f7 0x560378014915f 0x22ee05a888f05b1) (w 0x2336219850d1621 0xf1c33e810106ad 0x2c113800700f2 0x92412589e9025a)) (q (w 0x1a3c36e8861040a 0xac437386ed0dfa 0x68c188826106d6 0x23c45e884a800f) (w 0x5cc20f4079855e 0x6a45924101872e 0x59c0bd80748cfb 0x1df4489841a917b))) (q (q (w 0x197a46ec16702f6 0x15ca1fec3fd0a4e 0x59c4e248f3888a 0x23fe19c841b083a) (w 0x216607c80fd10b1 0x23fe1c983e511fd 0x18ce2d184f10c65 0x2712483c17100e9)) (q (w 0x17fa40bc563102e 0x17fe2c187250882 0x2502485c1a915e9 0x192a48bc29b0e86) (w 0x24fc2df891d8a16 0x4400782c09263 0x24ce05d88f68023 0x250606d809b11ed)))))))))) (q (q (q (q (q (q (w 0x24aa4a8c25d118d 0x23c4cb495b9602 0x259e05580f092c3 0x27406f81471595) (w 0x30e0e980c3140a 0x374153807d07b5 0x217c37786b7018e 0x1f61708275014a)) (q (w 0x31e19681ed163d 0x74e0d485c505a9 0x67c418896f0b0d 0x221c06e42758616) (w 0xa6453842a781b6 0xc414c820485ab 0x221e0bc84208b0f 0x25a641c83b70fcd))) (q (q (w 0x8ae11582270e41 0x25be02384ed01e1 0x2aa4bec5950f7d 0x33426349918546) (w 0x1f540828804898f 0x13cc4f741058f5a 0x265e1cf8532932b 0x26864198407165d)) (q (w 0x26124d1c2a11085 0x150c41449858a16 0x26ae21a8004934f 0x26ce0cd858f129d) (w 0x216c4138b6b0ff5 0x209e1e082bf0faa 0x26de3e786750f51 0x19242a0845b0b59)))) (q (q (q (w 0x17a43b981450aea 0x209c1ad840b0e36 0x214c38583690782 0x6a420981ff03a2) (w 0x20a40ab86ed0d1e 0xeec3df87d504ca 0x20621adc401057e 0x23bc392842508d2)) (q (w 0x189435184490b4e 0x1af4003445b9052 0x43428883a5100a 0x133c012845b06b6) (w 0x104c1328627040a 0x182c04786250f7e 0x19ac41d87cf0cea 0x218434781a906d2))) (q (q (w 0x55c42687690dda 0x26dc41483150faa 0x1e8c3d3864a84cb 0x1fea1adc4db0f26) (w 0x5b44e18793143a 0x12b20b8c3c102e2 0x18c3a987930182 0x182c4e184a90ff6)) (q (w 0x2b82031c3c1062a 0x18c25288190d02 0x182c04781710a82 0x26dc335883b062a) (w 0x19d43e7851108e2 0x139434040638562 0x19d418a84cf129e 0xd6c3134171936e))))) (q (q (q (q (w 0x5c403186a31086 0x14441d288050562 0x1f3c33a860b011e 0x6a41b4866b1076) (w 0x1bb443086e710d2 0x1f540ab884d0ed2 0x9944db8829062a 0x20a449886a280c7)) (q (w 0xd6e252854084cb 0x1e4c40c81770a16 0x182c312852109ae 0x17a42ba445b8ff6) (w 0x116c4a7857b1086 0xabc171817103a2 0xf0442d83f90ff6 0x18c3d683bb04ca))) (q (q (w 0x1b9c376886910c2 0xafc3ea81a902ae 0x19d418a8401011e 0x20a4335883b0f9e) (w 0x1dfa031c369136e 0x129429f426583da 0x24b448e446982ee 0x18e3e7867500c6)) (q (w 0x1502256c50f08e5 0x136c251879302ee 0xd9a2bac4cf08e6 0x41c1dd83f9046e) (w 0x24742188005125a 0x135c3c988190166 0x149c03a847309b6 0x2472059c4ad0aea)))) (q (q (q (w 0x41e29b8473090a 0x20ec20084cf0166 0x19d43e784ad0cd6 0x18c25681068167) (w 0x1f52083c6750f9e 0x26640ab88050746 0x11408d817c82af 0x11ac2608541008e)) (q (w 0x11cc48e8901090a 0x20ec20081070a4e 0x15ec33a84ad0cd6 0x189c34086250826) (w 0x20a40ab884d0ed2 0x23c18a860b0f9e 0x26dc15f80630166 0x1da4313868109ca))) (q (q (w 0x18c0598157109a 0xc54305808f057e 0x26dc41487cf0cea 0x6a41588170808b) (w 0xee41d287d5100a 0xda44db88290f9e 0x294274879280c7 0x11433a80630f5a)) (q (w 0x1504252868080c7 0xabc0bb845b129e 0x19743fd83c107f2 0xeec23985b71666) (w 0x2cbc49689010352 0x1e4c285891d0982 0x100415f87ad014a 0x20ec3e78675062a)))))) (w 0xda44db88290cd6 0x2ce03180450136 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,33549388792942766262992900),(1,810737553594581141),(3,147019264522474940432515640894023675486236),(8,11363505130768479723525),(9,128450877253388956818538501),(10,534850550051491080441796223129),(11,70126147119322284827148440),(20,17282012686473387559693595313042538501),(21,22064925534484117701410825),(23,136902151053335),(26,54503702640835042062978554688285376516),(27,3457018417376734261557510067379293882989871108),(28,62870636635070970534658181),(34,851246854389014548),(36,703177749821777115434740514833),(37,130304744882234),(39,1396149973036736537),(41,742796666782169733297973993489),(44,99516675235989),(46,9408379945285042110489),(49,977385031108927541),(53,37783211948967465159401492),(54,222654191878160),(60,2109620679594700226072283042725896),(61,58035265456556974279745576),(62,11510618956992403515073220961651784474384878772249),(63,89618586771509),(64,9187509983536232071320),(66,70124486732194071404748941),(71,974901),(74,1254504712646833643524),(75,1121466134257213464),(76,15975105562108967944211),(85,106114550341785),(88,1031424932129742981),(89,851266099600695349),(91,11437526296992921608217),(95,810731505810702365),(97,3122224116493155027079628161115244237298925572),(99,869297544702009446),(100,1026926830060150829),(113,58337423097463289532391577),(114,109961968525449),(127,255046175868076077116215861273),(128,7121298999197236961376),(129,9408600654652736208921),(130,8117436684470956949532),(137,869297544769151129),(138,12885926009),(139,6973679997415737983125),(140,109959283810345),(145,4649079464410648657936),(147,16643973223),(150,7221280614359363798183568682098724),(151,1139516821147672745),(152,58337681405931764204232855),(155,869297544702009501),(158,495233748711255771530059260052),(160,17047478463),(164,2393564520197469328746881833213974),(166,4353868481347715276808),(172,693275741697817789794676293649),(174,29016581061176261829951504),(176,88521357631584),(177,869297544769216681),(178,88521357598816),(179,106113677910112),(180,16913006713),(182,88521223381088),(185,106113677893728),(187,88520954880096),(188,106113677860960),(189,106113677795424),(191,990910678767403141),(193,1058473471150235812),(195,124825206662251983023669283),(197,17047683197),(198,57430913249740347497693287),(201,15237474508084322050083),(203,107598678076773038303813667),(210,732891939054749633958316810245),(213,107598235323386771469148165),(215,7416460412976784285859),(217,99517413482653),(220,842272647731814553),(222,6936804533563372544133),(226,1058471819668267181),(229,71939498793110549451530342),(230,125356406538277),(231,869298094726373530),(233,2535600812474589766042053245247513),(236,1071982064499105897),(243,92919941062758),(245,140199477977190),(246,100616656707686),(247,100616522457190),(248,100617059360870),(249,100067035119783),(250,783718705347706983),(251,819750800968704103),(258,732891939054749636707565772808),(262,16644571261),(263,1148554805519777849),(264,16980074669),(265,869299193969549478),(266,855785096552423587),(271,574464631308560197744541761668),(273,37783396438949290068844589),(274,14982209459453337181839588474415134744475551072311),(277,27203635112165480195145744),(279,9408708773486366269484),(280,103366643785891),(281,1058441031329284259),(285,77078356097894927505367142),(294,139102986395829),(295,127556637212711),(296,17047715961),(297,107598678076772488548261924),(298,114912388489360),(300,11437427216151650689062),(302,16711884896),(303,100617462030484),(304,304565894498710806495960145956),(305,311998672632262966569907691561),(306,130854166012006),(307,138553766879285),(314,309516143387771241327747211289),(315,2535551286409799707734708096147464),(317,93091568020694714965852189),(319,1121502422638190758),(321,16711688216),(322,12952993816),(323,16040419431),(324,75262384594585546225025127),(326,16711983305),(333,93695551342179360338010153),(334,2361403943108284235792),(335,36572699533718812222627865),(336,1031434826929086567),(339,381132203472411016442488642173822348476436),(348,973114566983039885194119266308),(349,125356406153333),(352,11363464596172608667668),(355,828762947690102886),(356,4828284219197355630301539591338040054834765844),(357,31132533331930635839914004),(362,6003850765341303988623667343007752),(367,886400735277397584968231051287),(372,15906676909),(374,12885942397),(376,16711622825),(379,8191327256760424734816),(380,7010591510957521100953),(381,1148518522038829206),(383,93091568047718511887687716),(388,2048704128861886609078791503609881),(410,1072087207587488929472143761444),(411,136903694672025),(429,8117540280463371935840),(430,930967483902603383739142045721),(431,995401632803266713),(433,2080887),(434,17046675553),(437,11363649248705535975465),(438,136904567234724),(451,631406847849362328707794395161),(473,930967483902603385390020100121),(484,107599010095646715792498733),(487,1967574488935790530401647559155737),(489,1783460091014864912),(491,1148557006153932956),(493,38083524784860919274651664),(494,38083487868852574695440400),(496,8560226109437798195336),(497,106115691405456),(499,869295344739098761),(504,842273747377504358),(505,136902151053414),(507,1139547610694852809),(508,140200551866512),(510,140200014766176),(511,125907840114851),(513,900819992307761255),(515,11363649248705267540013),(516,250085953230197253612597747737),(521,136354744041577),(524,8818602117611753029788),(535,11954629660636179111940),(540,118761014403205),(547,128106528039079),(548,1630311),(552,292185285143112391167757066308),(560,1049447025274388617),(562,762606125225517592552111579156),(564,8191327256757740380256),(566,886442144159622435785209733161),(567,222658218901580),(570,93089354384378223936118804),(574,1139541010469617722),(579,114912388055181),(580,16980418765),(583,136902687793254),(584,855784545856987238),(588,139101174456429),(589,257520847316024669460018413585),(590,65139311441830143932997760618265313296),(591,3542139695506580029456),(592,114912724066400),(593,114912723607648),(594,114912455172192),(595,114912656949345),(597,125731532119097580047220744),(600,93091014604860054992822292),(601,136904768544952),(603,869297544769118365),(604,8154348190872022229128),(607,139101174407321),(610,8523808833),(611,12618104422856315559955),(612,302093037177397444883348078614),(616,1400676115471384649),(626,14564270176),(627,477900472504160116484682752137),(628,14563876960),(632,136903761928288),(633,119310501748832),(634,136903761535072),(637,9334921798841265365145),(641,28319437831028782846133358319997957222068501495828),(644,14832738400),(645,16980353120),(646,14832345184),(647,139103053652064),(648,139103053258848),(650,1032479775680835256241600561188),(652,139101979648157),(656,5030488226941050578894585420029977),(657,51509978307092269850572739081467461636),(659,140202699120736),(660,14966571105),(662,136351522463861),(663,129757741654118),(664,122610378874976),(665,16980082784),(666,855787295844008087),(668,1139516820744904867),(669,999920078052130912),(670,999920077515260000),(671,999917878492004448),(672,990910679237263456),(676,139104261603516),(678,107598678076774687773073476),(680,13134568226422339960868),(682,136904567357542),(683,9335101965919057543316),(684,1139538814198841509),(689,131407344443495),(691,9408681751338913349788),(695,131407277252710),(696,52174774854100010145721826332565962756),(697,130857454583910),(699,127556637737062),(700,130855172620390),(703,65288783480761550248288401),(707,6003850764737136267254479316131857),(708,9334921792793481552025),(710,77075920906967278381351015),(712,136904835899494),(713,128108474212454),(714,128108473950310),(715,136904835670118),(716,136904835407974),(717,128106594902118),(719,94904034426425971558465565),(720,15369576617),(722,1117020815994978407),(724,1049464070926041191),(725,1117020814115668071),(728,124826092412252982573097010),(740,9408960966815872720921),(744,15705120965),(747,16644038753),(748,138554371768492),(751,11363739317399145652249),(753,127558718529717),(754,9187505468939475034215),(755,138554371768365),(756,140203773485158),(758,140203772993638),(759,11363649245406799765549),(761,139103590490214),(763,2535558723117052854100721871953958),(765,1148520721598955670),(767,299617157098880735777294721080),(768,8449581673792694198408),(770,703177750965524802444242165780),(781,12618144956902229458966),(792,136904768561336),(793,1121506820483260512),(794,136902688047273),(798,7416460412975978848358),(811,7969862727489610219665),(819,309516445692932055387276156969),(822,1040449),(829,2804229396312455528452),(830,93091900341335957780733997),(831,216056316706820),(832,125357748330601),(833,218255339962372),(834,217706389553168),(835,224852409729028),(836,224853215133712),(837,2535558722513401578516302172364841),(838,762627285965543622970643488804),(839,3481897),(840,3514653),(841,3547417),(842,10330613560681330614297),(844,1139530015287214261),(845,1139511872942612649),(846,15827531609519291531283),(847,215507366297616),(848,15237235799160585879571),(849,140203504681062),(850,70729023419972130977382563),(851,1121522214451314790),(852,1148521271623344231),(853,3481959),(854,3514697),(855,124826203092717423957598263),(859,3514649),(860,2109620692288900978903601092263956),(861,930967483902603376592316465193),(863,869295895434543248),(864,869298094457921684),(865,3416379),(866,30829600855720030204313616),(867,3350823),(870,3449129),(871,8117504251668567629920),(872,3547433),(873,94905362591999278646140963),(874,930967483902603383740148678697),(876,3416365),(878,3481901),(879,3547437),(880,131403183644839),(881,136904566931558),(882,16980074524),(884,2048741264040418498981349084528648),(885,93696104717478324525719593),(888,3547445),(889,2547993),(893,3547447),(894,3383611),(895,3219781),(896,3547451),(897,869297544769216676),(898,31132238197548901095252000),(899,19647258443769187041280025),(900,287228687696096761582297751572),(902,11437260579666835972134),(903,106115020169364),(904,11437260579666835972118),(905,3911115109379162546180),(908,869295345544495252),(909,1148547110884655206),(910,55617303037778584380014728),(911,131403519107230),(912,3911115109377417396240),(913,9334921795542260678804),(914,13872496542763081867320),(915,224307486343244),(916,139654688342141),(917,267426182052032287033119842345),(918,3383639),(919,102816485318789),(920,9187469454987541061728),(921,31435871668053105524916249),(922,983017482760617136584497897501),(924,75264081771615265467179110),(925,109961364316249),(927,16711737446),(928,3514721),(929,2548021),(931,299614134341569300789526421540),(932,3449189),(933,9334921798840795529369),(935,3383655),(937,287220829678273771193210421268),(938,31133566534280436378812438),(940,869299193029795985),(941,4464634540025644130360),(942,267426182052009765736313929769),(943,15237560108917600305202),(944,58337681405925716353327257),(945,7121285486199130292377),(946,1967611627137079826317532117278728),(949,855785096552456294),(954,93091568025197764837482537),(955,3416445),(956,12215083159),(958,106114751766686),(960,8818593131304091713703),(967,140204712640700),(972,90673421260580225223573545),(973,930967483902603384838653673497),(974,2454438988526135712069999804194852),(975,139103792046285),(976,15705350341),(978,33249260523578037876727849),(980,16980418656),(981,869298094457823392),(983,777463219196383572383053897757),(984,129757741424773),(985,136902151168096),(987,70124818805112594830000230),(989,113643491687321266400198681),(990,16644022337),(994,7121267468501817434214),(995,136901546942560),(996,2353017036685331531935163225579561),(997,693273020434064475570141577233),(998,127558718169252),(999,16912425025),(1000,1026915276597567525),(1001,881488572200419183259267137589),(1003,11363757331797856657444),(1004,103366442524841),(1006,1491063),(1009,930967483902535827544567259161),(1010,94905178115550792137392154),(1012,7221300421399992323735570958688292),(1014,99516675203221),(1015,102266795630643),(1016,1116998272918429737),(1017,139101174407264),(1018,693282995252812038763859615764),(1019,16711614560),(1020,900812295524974729),(1024,2398342472200047796249),(1025,495233748711197223085636001940),(1028,65289115531148881464295520),(1029,6287700498623880060233175256924164),(1032,125357748953229),(1033,1135037413930344620),(1034,1697921937013669910),(1035,631420149317290389704482283616),(1039,1031434828875374745),(1040,138550545686645),(1041,869290396399829088),(1042,3691814532291647267390386076008484),(1046,11400632832487955669028),(1047,762608847411554063419445583897),(1048,13134644787066249257001),(1049,16980484196),(1050,11437445230550093045801),(1055,106115221594269),(1056,819754099502686233),(1057,125352446599271),(1058,1540284403572727833),(1059,12148088997),(1060,732897075956465328004574511129),(1061,732891939054745133107468615688),(1062,3416373),(1063,3088693),(1064,886400735498763035597200678959),(1065,3449141),(1066,139104060186805),(1067,130306155282576),(1068,32039338390617948640468996),(1070,16980459741),(1071,93091568025198314727579668),(1072,3481957),(1073,8449433037409784758374),(1074,93393799696301145501483044),(1075,1697253593662491852804),(1076,3383607),(1077,2089249140121793214143371439054880),(1078,139103993077933),(1079,97318323159199),(1080,136904768413877),(1081,3088695),(1082,16711614488),(1083,16711606425),(1084,11363757331797856657428),(1085,11363649245956488470569),(1086,16711590041),(1087,990906277969002585),(1088,1139516820879220900),(1089,762606125262424593148619890729),(1090,7261870194180952373614738944606230),(1091,7121298997547969486944),(1092,136904768495769),(1093,1031425481885687961),(1094,140202632290487),(1095,15369412773),(1096,886400735498763035597200613417),(1097,108203177889075699699343401),(1098,101167217844377),(1099,139104060145821),(1100,16980484325),(1101,113945612425733335698423846),(1102,402914429401438954348542712692005646139409),(1103,129757741818020),(1104,136904567234656),(1105,136901345615968),(1106,129757741351061),(1107,136904768397465),(1108,136904567095398),(1109,16980082845),(1110,5030515483991691649145729809907864),(1111,7969862734087149789334),(1112,299612622593814306417486962729),(1113,127558718529700),(1114,2454429080168605373436202959872041),(1115,299614134304675797248877436973),(1116,517276387849280121866105240771376858767380),(1117,125906430894233),(1118,106114550341728),(1119,125906699329684),(1120,11437553315291949621286),(1121,1121522215793655977),(1122,140202632290491),(1123,136903694672053),(1124,990910678432129177),(1125,129757741654185),(1126,1031434826123780192),(1127,1121523864054538393),(1128,1031430429889437869),(1129,127558718398628),(1130,125907571646628),(1131,139103590375597),(1132,97318120980524),(1133,139103590424749),(1134,77076142290422958401003616),(1135,846777897163497635),(1136,3416421),(1137,9335174003719402758301),(1138,8560158545546373832840),(1139,869295345141883030),(1140,32644797613767974376046633),(1141,16980476109),(1142,140203706032311),(1144,55617081744409742328225928),(1145,130857454600294),(1146,1148524020201087126),(1147,101167217844372),(1148,3088681),(1149,125907236135076),(1150,100617462030489),(1151,9408708775136439115872),(1152,16980222149),(1153,846776247359135892),(1154,136902688120985),(1155,783714856452989024),(1156,20106967047813607907204522637326172185),(1157,299612925305010659529708707885),(1158,869297544769233046),(1159,136902688121001),(1160,8560118009301034098824),(1161,140200686117008),(1162,16980123805),(1163,2353014549318908094284751444451364),(1164,1031445275444060308),(1165,15237542078023329046553),(1166,16980476000),(1167,139102986395805),(1168,16980074653),(1169,16979828780),(1170,67102393593621030745907350),(1171,1031425481885687956),(1172,1135037413930541228),(1173,125907571605606),(1175,16978903068),(1177,101167217844381),(1178,11437553315291949621270),(1179,107900909315477521983488036),(1180,94905362591999278646181930),(1181,139104060186811),(1182,13208364209366676987945),(1183,13134626775416653520932),(1184,5679530305667053472052832903569430),(1185,140200685985894),(1186,869295343665283174),(1187,127558718136453),(1188,1121526064956604518),(1189,136901479964774),(1190,93091900048575593386975268),(1191,299612924825269210624536494116),(1192,136901480063072),(1193,732891636823294734149783724068),(1194,113643491624268672593748021),(1195,7261870194180952373618037546737705),(1196,93091568020694714965925929),(1197,125907571646566),(1198,732891939128536610253557800968),(1199,855785096552456355),(1200,11437233557519181594646),(1201,1062975417483559014),(1202,1139540462862344365),(1203,65289115531160426537713800),(1204,103914385932340),(1205,136904567357641),(1206,7121298999747529744541),(1207,7416419872882147139732),(1208,16783288479585856710620094892066676758),(1209,125907840041101),(1210,1139536612759609513),(1211,93998447118591790729068600),(1212,136903694819430),(1213,16711753830),(1214,128108473401384),(1215,930967483902603385389416095785),(1216,16711491737),(1217,16711688345),(1218,16979329068),(1219,16783288447400322568032357254172934152),(1220,11437260579666835947545),(1221,828762948092846232),(1222,11363649243207575085076),(1223,93091900048576693099929636),(1224,869292046204280985),(1225,7121271974300132548756),(1226,60755311598650549368684640),(1227,139100771754080),(1228,93091568047717962198982676),(1229,855784545454309478),(1230,2353026940205645760928668862193700),(1231,70729171052472615723876506),(1232,11364333890407298949173),(1233,7416352310089025921127),(1234,8560181062994285076582),(1235,15301664867),(1236,93997229354213564211183624),(1237,13490495650),(1238,299614134304675812642107269161),(1239,84628054252212832490913800),(1240,846777347407552660),(1241,2454389461553876417712546782748713),(1242,70125113957525223174881425),(1243,15368921153),(1246,125352715067437),(1250,106114751733918),(1251,824258248618221716),(1252,819747499278802997),(1253,106115691372688),(1254,58337607600932823378354320),(1255,7121289990347640987785),(1256,762607638485752462089067536425),(1257,1031433177661751398),(1258,19275915448145364442792380209073258516),(1259,12483272827),(1260,36573732681995178113146921),(1261,125355600715879),(1263,819738703185780789),(1264,828762947824410776),(1266,69218382699322255382610022),(1268,107598382910851808959569961),(1269,6862481559635523510297),(1270,138555109056565),(1272,756688308402593845),(1273,17046675577),(1274,59156893081821415007425472583243833380),(1276,125907571744870),(1277,17113669727),(1278,12148088985),(1279,732891031327367254858969456648),(1281,136901613322292),(1283,1031433178601300070),(1284,767561209928672056132652630020),(1287,14905446618409539559458),(1288,846777897163530403),(1289,693275741697817796392014520342),(1291,1121499673590669476),(1293,65288783480757152201777297),(1294,11437526295343385690137),(1297,881448370804924729788666847273),(1298,13134568225872584024105),(1301,136904768495799),(1302,7121289990349184671904),(1303,9187347846801814560928),(1305,14647174191377277050914),(1307,1121496924676415511),(1308,463910897484898329),(1309,12148121765),(1310,732891938021731961982089986073),(1311,84628054292737532555853841),(1313,17114710079),(1315,103370168168561748736720984),(1316,732891937394493123879929782280),(1317,1148524020201087142),(1318,1148524020133961894),(1319,93696104717478324525588505),(1321,767558489956262898957153591337),(1322,6287839149721668752245907385352196),(1324,103915996815404),(1325,103915995889692),(1326,127558718136482),(1327,9408708773487171707040),(1328,107598678072269438676475945),(1331,703177749821822150881258446868),(1332,1121496924677243028),(1334,9187325324954447397021),(1335,126034796609696959604080676),(1337,9408960980014106779808),(1338,140203504681135),(1340,1067482317055287450),(1341,693273020434064477219677478917),(1342,2231322579062277784232364159156265),(1343,136903694753973),(1344,136903694753975),(1346,17114194087),(1348,15369347237),(1353,1044961021121700003),(1354,16712007833),(1356,12148031637),(1357,10872889493),(1360,93393873249063318258499606),(1362,136904567234713),(1370,136904567087273),(1374,855784545655701656),(1375,287228687880555185774088364040),(1376,1116976274834137129),(1377,136904566972569),(1378,7969862735736215904406),(1380,125907571744937),(1381,16624242828372074685399044),(1382,103367511472574634463404054),(1384,20106967047814817423504619951154987044),(1386,732891031327407791653662302216),(1387,106114550341789),(1389,299612925305010656780795355165),(1391,107598678076772488548032553),(1394,4021714505177285935108),(1396,16980123821),(1397,113643491687329514817781785),(1398,58337460022481032725184665),(1399,12215050385),(1402,36573843362459620370456612),(1403,777463219196379063835288641562),(1404,1031427681110368419),(1406,13221798050),(1408,15369314469),(1411,16912228417),(1412,10604470301),(1414,864791195288018997),(1417,10403119255),(1418,1116992775226073113),(1419,139103993372860),(1421,100067638190105),(1422,9408708773486836170896),(1423,869297544769233062),(1426,93091900341310668879011876),(1428,1116991674909138969),(1430,1148519072331587753),(1431,16980484140),(1433,140203705983159),(1435,1860043276858998806),(1436,139104060186781),(1441,1540282755513245718),(1444,1860043275852242969),(1445,869299193969320086),(1449,1067482317055295675),(1452,1031427680908894356),(1453,136904567169193),(1454,918842637422821517),(1456,12483518609),(1457,16980222140),(1459,125357748199465),(1465,756693258285949060),(1467,1026932878649893001),(1468,31133566376635756515336233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472318,get4 s2472318 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472318 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a042f4843503b1 0x24042a8893f08e6 0x247426085bf084a 0x17bc37688611052) (w 0xe943ea88050352 0x18c05983b90a22 0x19d418a80450136 0x20a4335883b0f9e)) (q (w 0x129403a4045936e 0x1f3c022853280c7 0x9041dd40458cea 0x41e419864a8167) (w 0x46e0bb816500e9 0x15820abc1b111a9 0xe6429941659512 0x3ac19780d682e3))) (q (q (w 0x954037808d01e2 0xc143a9417d8982 0x25d43f341d98c16 0x182430588391052) (w 0x38c27342378c0e 0x20ea18ac3330432 0xe9641b83a38cd2 0x17c423884a709d1)) (q (w 0x6c01c80f104ca 0x1f1431e8005003e 0xfac4a2817500e2 0x192a00dc3330922) (w 0xe94274403986be 0x1eac1df80af01e2 0x1edc2cc80c70666 0x72c2f885b70072)))) (q (q (q (w 0x12441f5801b035a 0x25140ba807110c6 0x1044a2401b908e 0x86200dc01b0073) (w 0x7b43e2801b0072 0x2644071401b8666 0xbbc3ac80748073 0x1401d80e901a2)) (q (w 0xccc0f481e51536 0x103c17c403b8072 0x1eac1998315138a 0x3ba01cc03b0072) (w 0x15c201dc04709e6 0xac423240e38da6 0x239c05580e882eb 0x21dc41b40e98666))) (q (q (w 0x6b431285a4835b 0x72e01c81b10036 0x7960bc84e901e1 0x6c01c81c10b49) (w 0x120e0c1ad0c4a 0x15020e0c1c10396 0x72e19981790972 0x257a0f4c3a30359)) (q (w 0x11740e581e907d6 0xccc276803915fa 0x7a61998a4a8397 0x119c19984a50d7d) (w 0x6e00d844909da 0x72c00d81e90749 0x189401c820b0382 0x2bb4488401b835a))))) (q (q (q (q (w 0x62601c83330312 0x1d411082ef0eb1 0x7c07480d1138a 0x239401c8333000a) (w 0x6e1f3801b0312 0x1c8201cc4f5066d 0x1c9a074c0fd01ea 0x13b407640fd8d8e)) (q (w 0x2d417a8133027a 0x15e2099c32901a2 0x2342a0413d888a 0x1c6c352418981e2) (w 0x272c4e289b4835b 0x166c3b5832d07d2 0x5cc1df41c183da 0x10820e5c4210836))) (q (q (w 0x208c21041e982f6 0x4fc47a41e983d2 0x38e15b80e2827f 0x5b4274850d0a75) (w 0x99627488088443 0x2202177c4f112f1 0x193217cc3ab0ab2 0x76c4b04315965e)) (q (w 0x93e12780788667 0xdb445f82cd0c61 0x26ac26043378b3a 0x2a621afc50b09ca) (w 0x211c16c80b51316 0x44572436d864e 0x1fa44fa82b3056a 0x1cc4cf40118586)))) (q (q (q (w 0x106a039c0d31626 0x149c29e41318262 0x272c29584688567 0x13cc20e83eb07d2) (w 0xeac36043b982f2 0x163c1918a3c8777 0x18642c2889087cf 0x354293892487d3)) (q (w 0x3410040d5938a 0x149c11040098012 0x10c628d875a801b 0x15820bec17d0a81) (w 0x2d243b344358bba 0x57405180c288b7 0xadc52786eb05ce 0x37c06e876710d2))) (q (q (w 0x15e2061c7710d26 0x1444327415d8b76 0x3c00580e088cb 0xf34172400f885a) (w 0x10b62d985b085cb 0x14ec2a0852700c5 0x10c4b34063917a 0x3c2234c33b016a)) (q (w 0x1502235c4f302f2 0x26443a544918a1a 0x19741f78528894f 0xf9432e44ad8cb6) (w 0x137c26e87948973 0x22ac1d8880e89cf 0x2c544ef87948a6f 0x27c43ca4559857e)))))) (q (q (q (q (q (w 0x63a2b8c2bf1652 0x11142d581ef02ba 0x1e84219843b000a 0x576447855d0ac2) (w 0x21622bac161120d 0xde431d8af70da6 0x1efc178862c8b1f 0xb24054858e8b33)) (q (w 0xb261b9863b0e02 0x12c213cc27910a1 0x213c1d9459b814a 0x177c40243b38c16) (w 0x108c1f789c48b4b 0xebc3ea45a7883a 0xfb4151841a8b63 0x2ae1a285a70156))) (q (q (w 0xd9a2d9c8310fa9 0x197c32e813b050e 0x149c4e2428787f2 0x17c61ca87d487f3) (w 0x18c635182eb0e35 0x1a9a31eca390fb5 0x14a2324cb5b0e72 0xcc409fc88d027e)) (q (w 0x178452182588d4b 0x21a43a7856d0ad6 0x7b44f242598c42 0xd1e1a388c283db) (w 0x15ae15b83d51271 0x18860f483f90cbd 0x1e1a35ec345110d 0x6ec3ea46bf80ba)))) (q (q (q (w 0x4741d68b5c8377 0x14ac037813b023e 0x14ec2a084c10902 0x4ee12e81730a1a) (w 0x15da360c97b16cd 0x76c2bd81d10e7e 0x6d60da87d48d8f 0x203a363c6c7106d)) (q (w 0x1c0641d86d3898a 0x12ce25989f90699 0x2be444787ed05a5 0x1ce61d587278676) (w 0x1d2e3278b1710b9 0x1d6e503895b0889 0x15020e2c1c50fa9 0x272c20d476b8946))) (q (q (w 0x636589818c8ee7 0xa221dac3b50fa9 0x13ac2d4428993c2 0x23b42b782f28eff) (w 0x2a6442387228f47 0x17e431345398a72 0x186406584db05ce 0x1d3c3b387570df6)) (q (w 0x203441988548e47 0x1db444986268f4f 0x1864364868f0e9e 0x1f523b6c585061a) (w 0x224c4bb47ab8f9a 0x32c26d8723110a 0x76c2c2830d0c32 0x1ce440747238f26))))) (q (q (q (q (w 0x1ce630588390fce 0x1ce441587a70575 0x19bc31386090cea 0x1c8c2c2830d0c32) (w 0x1d3c49e88288577 0x1f9a39cc2bb0ece 0x1c9e39c87230e4e 0x1c9c3ef80b5117d)) (q (w 0x1f9a393c7390e46 0x20e440787a78756 0x203a3dbc7270cde 0x1f54337883911b6) (w 0x1bc43db88830f8b 0xc342c288930ee2 0x1d9c3a783e90c06 0x1ce21f4c7390576))) (q (q (w 0x66c39347398f8a 0x1ede1f4873906d2 0x1bc41ed89590e4d 0xda4442812b0ee2) (w 0x186444e83e90e72 0x1edc0ff826b1126 0x1d3c4ab81db0eda 0x1d9c434830d0b0a)) (q (w 0x9ae33a86690576 0x1f5215dc33b1175 0x2401b43e991f6 0x9ae269826a8013) (w 0x1c9e220889b0e49 0x24741b487a51065 0x1fca39cc26b0a66 0x1caa3b6c7e704d6)))) (q (q (q (w 0x16fc4198b2f0786 0x142c126864b100a 0x1ce43f3876d101e 0x244c6424d84d6) (w 0x1d5c37886fb0da2 0x260ed893d0346 0x22c2126c24d1071 0x64447d46fb871a)) (q (w 0x161437d8af50faa 0x59617481648df7 0x1d3c4b084c30ad9 0x1f5444186e710d2) (w 0x1eb41c786fb02ca 0x20641578433119a 0x1c9c004882904d6 0x36430c81db0c0e))) (q (q (w 0x2618685850e46 0x93237dc52701ad 0x297c2d940098012 0x24f43a889f311c2) (w 0x9343f388290676 0x1c8c13581790012 0x1c8c15d87e684d7 0x932004c00904d6)) (q (w 0x132004c009022a 0x3ac22f808d0032 0x143405785410982 0x1fc002401989d2) (w 0x1fe25384fa809b 0x8e60f18239031d 0x97428f802f1599 0x18bc2d184cf1032))))))) (q (q (q (q (q (q (w 0x7e417883f30b32 0x54c1e7424d8e6e 0x2064277825d0f26 0x692135c62f09d6) (w 0x15ac2c786c7048a 0x21a437e868f1182 0x1fec37386ed07aa 0xd2419885ef0f26)) (q (w 0x9343df826b05fa 0x171c2e181a9011e 0x24ec40282b106e6 0x195438085c51072) (w 0x1e4a122c5bf106e 0xf5405287fb10ee 0x91437882c902ea 0x20141588b390f5a))) (q (q (w 0x17142e388391276 0x6a430885bf0b86 0x5d641b86550e02 0x29b2122c88d1075) (w 0x93617883a911be 0x14fc29d84830951 0x171443285ee84d7 0x15ec2a188390352)) (q (w 0x2454117882904ce 0x20ec5ad862d07e6 0x99e12687e705e2 0x26c32a86650275) (w 0x245441c413b90f2 0x24d437a884d0276 0xa0c3f3830304ce 0x1fda09dc02f049a)))) (q (q (q (w 0x1f9c02786f30d2a 0x93617888390a72 0x294181860f0ea5 0xd2633287f68593) (w 0x18941ea8285049a 0x93609d87ad05e2 0x5261e981490d09 0x27404c87371089)) (q (w 0xa40a4868301f2 0x54c24d81df03ba 0x133c3c984410e66 0x83c41488190af6) (w 0x18b4317898107e6 0x20ec5ad87f70c6a 0x4ec3ee87ad049a 0xbc17882dd056e))) (q (q (w 0x186c28d82448053 0x29341b240998996 0x1c6441c820b0277 0x36c3f3809b0a72) (w 0x26439b86931426 0xbc51587f702a6 0x187c00d879309b2 0x18d440c894b0882)) (q (w 0xd2441c409985e2 0x2643d688e304ce 0x1844264414985e2 0x150c220863b0562) (w 0x14e409d883883bb 0x1d540e881dd0fce 0x2ad43fb88290a3e 0x206426c802f07e6))))) (q (q (q (q (w 0x20ec3c982f10c6a 0x6c0a4820f06c6 0x1ca2014c0290ff6 0x20e43d68099041e) (w 0xbc400d812f026e 0x20a204cc029100a 0xd1c40c88610792 0x217c12e86330dda)) (q (w 0x20e43ea860f0cca 0x1fec1b48399072a 0x29404c8b1b07e6 0x12dc3d681630fce) (w 0x4de014880505e2 0x206420e81450595 0xe3c16486330782 0x12c49d88390cca))) (q (q (w 0x1fec0178401026e 0x29404c8b1b07e6 0x12dc3d681630fce 0xbe014880505e2) (w 0x20a440c857b070d 0x2d6c31a862d07ca 0x2014178802f1076 0xfcc04c87fb0052)) (q (w 0x1e4a014c2f110ea 0x189438085c91302 0xb4a014c029101e 0x12017c969108e) (w 0x1143f3409991be 0x6c47e8137901e 0x1d8209dc029106e 0x19f441c4149875a)))) (q (q (q (w 0xf040a487d50a6e 0x1dc443486f10e22 0x1a0440c89550ece 0x5ac562896f0182) (w 0x20dc0228305101e 0x4ec3fd854b0052 0x52647b87e68277 0x135c485413b8276)) (q (w 0x1a041b483ad0faa 0x11440788190a96 0x203c00d87fb139a 0x3c40208149008a) (w 0x4ec0b6899501da 0x273209dc029106e 0x20dc022880f02d6 0x19bc41b41498052))) (q (q (w 0x221c00689c483bb 0xf0441d81dd001b 0x1fec1828711126a 0x20dc022880f0036) (w 0x3441d41df8052 0x6c3fd83c107aa 0x18e404a8356801b 0xb0c0cc81a7058a)) (q (w 0x2540ee800c812b 0x77c37a884d0d86 0xe5c41c87d5100a 0x5241b483b1075a) (w 0x30430580d9021a 0x6c3fd82af060a 0xa441b8045101e 0x203c0b5865701da)))))) (q (q (q (q (q (w 0x360148837008a 0x20a400689270fcd 0xbc3f3400d8276 0x36274800c805f) (w 0x20dc0228671005d 0xf040e5402f8052 0x15dc0e8820705c6 0x1b9c2bd858310d2)) (q (w 0x18640c882c3129e 0x3204ac2af060a 0x3601488370cde 0x2ac41d80290bad) (w 0x20e4017880f0762 0x4e44e2413b801a 0x14442c4841d023e 0x3441c83b10276))) (q (q (w 0x2bc017880f02d6 0xcfc1a28136801b 0x360148837001a 0x25a4081866d1075) (w 0x20dc022800d0f26 0xa43de402f8052 0x40c45588388207 0x19d441b402f805e)) (q (w 0xbc40741398052 0x77209dc2fd005f 0x244c20f41498052 0x49402f81a793e6) (w 0xeb40a4850d02e6 0x4ec0148837054a 0x123404380688293 0x762608541003a)))) (q (q (q (w 0x69c24382b31389 0x742728b6113e6 0xa441b8125023e 0x4ec0b9850d0292) (w 0x21e22d8724803b 0x8244b188130abd 0x21c351859513a6 0x206422281d31052)) (q (w 0x1f5441c860b05fa 0x69e014883709b6 0x250c41489bd116d 0x69c27280631232) (w 0xce43f38029106e 0x1f5441c832d0ff6 0x143400e840d04a2 0x343c98029106e))) (q (q (w 0x4ec19c87e706ee 0x19bc40288390292 0x7641c8029106e 0x136c50e83d1054d) (w 0x1adc527866f0196 0xb1437386ef10d2 0x20e41bb801d0136 0xbf40068793021a)) (q (w 0x20dc305808f0802 0xcb43fd82af0052 0x201409d83390fce 0x7609d84010a6e) (w 0x5cc1f280d50201 0x225c41c866f13e6 0x741a983970096 0x10040068029106e))))) (q (q (q (q (w 0x25b200ec13b065a 0x203c56b83b107da 0xc8401740d5803a 0xa441b80d50802) (w 0x1f62017c00d0f26 0x1644c940d5803a 0xea400e88df108e 0xbc41c8103101e)) (q (w 0x203c337817280b3 0x20e402c87e7008a 0xbe0148837005e 0x169a02cc01d045d) (w 0x72a080c02f003a 0x4ee1f5865f07f2 0x74c04a85611051 0x95440c8445090a))) (q (q (w 0x14ec29e84e50952 0x72c4e282ab0a4e 0xbc26d837b0c0e 0x19bc09d87fb0a1a) (w 0x20dc00687930fce 0x90408083a90052 0x24541a9883900b2 0x21408e4095803a)) (q (w 0x189c0c880f30af6 0x1b0c3b387d706ae 0x1bd4434809b109a 0x103c489804f03b2) (w 0x1fec06580950782 0x19bc28684db0276 0x1f9c047831b0562 0x9041bd81010752)))) (q (q (q (w 0x1e4c1a9863900b2 0x181c017801d001a 0xa441b89151072 0x3425b8804801b) (w 0x25a406a400d803a 0x203c02287e70206 0x360148837001a 0xbe014883713e6)) (q (w 0xa441b800d0745 0xbc41c83b108ca 0x11449987e6801b 0x20dc00e800d101e) (w 0xdb43f3400d8052 0xa441b880f008a 0x1be435b8940803b 0x1f9c26d80b70196))) (q (q (w 0x1eb40a88321008a 0x1fec0148837001a 0x764078805003a 0x203c02288950fcd) (w 0x1e4a017c029106e 0x20da00ec02f003a 0x203c017c0290f9e 0x8740f3835e809f)) (q (w 0x942bd86811086 0x1d9c30480df0c4e 0x21a414788290d6e 0x32c38387a90df2) (w 0x186402784db016e 0xb343c987fb02a2 0xbf419f8327059e 0x1eb4402836f003a)))))))) (q (q (q (q (q (q (q (w 0x203c02287e7001a 0x26200ec029106e 0xba012c33f037a 0x4e4407801d0a66) (w 0x210c0e0401d901e 0x20e2017c32d0d02 0xdf43ea87e70d36 0x343d6837906ea)) (q (w 0xfac5968620809f 0x160c40c4059865a 0xce40278804810b 0xf54290404f803a) (w 0x343d6837505ba 0xa441b860b100a 0xa426d8836812b 0x210c46588188133))) (q (q (w 0x11cc2df85e90f36 0x20dc27e85090c8e 0x1da4429877b0052 0x160c2bb40b7909a) (w 0x14ec2728819088a 0xa441b8661016e 0x159422140b78af6 0x2dc28d84cb089e)) (q (w 0x1c5c3c286790c72 0x1b9c3968401100a 0x20dc313801d1076 0x74442687690052) (w 0x2dc1e88688816f 0xb9c06e8145029e 0x287406587090782 0x186452780950132)))) (q (q (q (w 0x1bbc35b86e710d2 0x343d68375058a 0x182c40282b7060a 0x14ea04ac029106e) (w 0x27141df85270a16 0x2ac0bc84e9054a 0x26428186bc8133 0xb143738869057e)) (q (w 0x15da04cc60b060a 0x108410b84450e4a 0x23040e8860b003a 0x20dc18288051076) (w 0x14ec0a088190052 0xec07782510a16 0x26441d89350182 0x1e4c274834502f2))) (q (q (w 0x21344348769012a 0xadc00e82c50dce 0x343d683750c16 0xa441b8305100a) (w 0x13a4285817c8077 0x244c128409582f2 0x273c1df82a50842 0x195c0148837057e)) (q (w 0x79404a826509d2 0x1e4c0bc834512de 0x26c00687ad014a 0x158201dc01d0076) (w 0x12ec25e853d10ae 0x2714155852704d6 0x39447840958842 0x87a04cc417117a))))) (q (q (q (q (w 0x8942bd858303ce 0x20ec04c80950782 0x206418784e30cc6 0x2a6405a88d50f26) (w 0x1f640278619017a 0x18e401488370c0e 0x7419c85391072 0xec3f381bf100a)) (q (w 0xec3f38339124e 0x1c3c3f34095803a 0x6b204cc01d0076 0x111404381e703d6) (w 0xb4454c86071032 0x1e4c18786631076 0x1f641d38099016a 0x7419c85391072))) (q (q (w 0xa441b803b0fce 0x118424a8472810f 0x19c10c821b08c6 0x1c415181e30472) (w 0x139425a800d00c6 0xb44331883b010e 0x26405e8a99016a 0x20e41d380950bb2)) (q (w 0x1f9c19c85390fb2 0x7401488370076 0x340d780028077 0x2baa001c01d0036) (w 0xc6c41d8613046e 0x20142ef884d0ed2 0x343d68029106e 0xec3fd801b0f26)))) (q (q (q (w 0x29740174063803a 0x2a643f380630af6 0xa441b80590006 0xe00e803b0ff6) (w 0xd743cd81ed1051 0xc6c2ef884d0ed2 0x1e4c11b800d0f5a 0x7419688190036)) (q (w 0x20dc41d8613100a 0x14e412840678052 0xc02c80670fce 0xec3fd8029106e) (w 0x198c41c4003803a 0x112c03387e70776 0x20ec0018029106e 0x7401d87fb00b2))) (q (q (w 0xcb400188f680cf 0xe00e803b0ff6 0x15ec0178b0111a5 0x206400187e700c6) (w 0x164014883700ce 0xe00e803b0ff6 0x1eb41ba804f0fcd 0x20e2017c805001a)) (q (w 0x20dc29c803b8cde 0x13e001801d0052 0x17bc414897d0475 0x7e405583af0faa) (w 0x13c3f38805003a 0x54c052870880c7 0x343d6806789c2 0x1f9c305802f0006)))))) (q (q (q (q (q (w 0x21e0148837009e 0x1214340804707c1 0x11cc32584891202 0x15ec25685e910ba) (w 0x740018029106e 0xc2698626808f 0x1f9c182860b011e 0x2560148837009e)) (q (w 0x2543b886f100c5 0x20e40438793008e 0xc14001866f074a 0xa441b804f0fce) (w 0x160c2208034808f 0x1a5c40c842f09ba 0x1a1c33f88d50e2a 0x2a40c881991052))) (q (q (w 0x217c13d85ef0142 0x1dc43b786f10d5a 0x201400687ad03f2 0xc14305802f0006) (w 0xa441b804f0fce 0x1e4c05583af0faa 0x268c0424035803a 0x252031c029106e)) (q (w 0xe8c3c98063006a 0x11c01488370006 0xa441b80030076 0xc00687ad00ce) (w 0x13c3f3860b005e 0x20ea017c029106e 0x1fec1968669027e 0x20dc00e8003005e)))) (q (q (q (w 0xe7c3ec40038052 0xa441b80450fce 0x11f449d401d8006 0x74407839906a6) (w 0xe2c45b401d8006 0x19342df8833165e 0x343d68029106e 0xc09787fb0732)) (q (w 0x7440783390fce 0x7601488370cd6 0xc00683d7101d 0x19d4299402f9076) (w 0xd602287e7073e 0xa441b801d005e 0x21a44b0401d8006 0x1484065807d0dce))) (q (q (w 0xc1a987fb10be 0x136c00687ad014a 0x164023c029106e 0x203c47f87e7071e) (w 0x19c433789f30cc6 0x181c001800d0f5a 0xa441b801d1072 0x203c0df8702809f)) (q (w 0xbf418d83210fce 0xc0148837009e 0x1f9c0b1880e809f 0xc17e831b0642) (w 0x58a02cc029106e 0x740b480030672 0x20b2033c029106e 0x1f60d484b1137a))))) (q (q (q (q (w 0x181c41d86a9008d 0x1f43ea8395071e 0x13c4148059014a 0x343d6801d1072) (w 0x19c3f38045101e 0x198c0018029106e 0xa441b801d1072 0x13e3318836803b)) (q (w 0xa1c4e240598052 0xd140f288870082 0xc1f2801d0f26 0x16441d809b0cde) (w 0xa441b8045101e 0x135c40f88188083 0x21343b486270892 0x1854414804110be))) (q (q (w 0x343d6838f0c0e 0x743c9801b0ff6 0xa441b8045101e 0x19bc46c88868083) (w 0x20ec1f280410b8a 0x203c1a2800300b2 0x1e4c0148837008a 0x743c98063003a)) (q (w 0x18e0dc80028083 0x18c3ea888b1379 0x1e4c02087e7067e 0x44c3ea4041803a) (w 0x11440783450006 0xa441b80670fce 0x14fa031c01d0f26 0x149c23884e90952)))) (q (q (q (w 0x11244e28817103e 0x19bc3ac81790d7a 0xc02c883b07ca 0xe3c03188b71052) (w 0x1fec020800d0f5a 0x1f9c022880f0036 0x1e4c014883700ce 0x1fc0014041803a)) (q (w 0xa441b8045101e 0x20e400e879300b3 0xe7c01240638082 0x10441c80630fce) (w 0x9600e87930006 0xc14407801b0ff5 0x9403387e7008a 0xa441b801d0f26))) (q (q (w 0x96014818a803b 0xf9433789430c41 0xd1402c8839004a 0xa441b8045101e) (w 0x1f9a012c01d0006 0x11a012c02513fa 0x23fc3f38b1b071e 0x27cc331880f018e)) (q (w 0x20dc30386710cde 0xc00687ad0052 0x360128793003a 0x203c00681711071) (w 0x19a4017401d8006 0x20dc0068839003a 0x3441c80350052 0xe0018029106e))))))) (q (q (q (q (q (q (w 0x4c2006c02d1491 0xf7c58f890d0726 0x961d387d4803b 0x1f52014c3a10fa9) (w 0xaa43ea402f875a 0x1060e387d4806b 0x1f52023c1c30fa9 0x9041df40598736)) (q (w 0x19e12083bc80c7 0x1f5203ec5d50fa9 0x1943ea407f8ba6 0x216120823e80cb) (w 0xab2043c2410479 0x90403440958482 0x18603087d480d3 0x1f5204cc2410bb5))) (q (q (w 0x17343ea40ab8b96 0x31e12d87d4816f 0x1f5206ac2410bb9 0x95c3ea40dd846a) (w 0x17e02f87d481cb 0x1f4a080c9650fa9 0x1d8c3ea41038482 0x4be3be87d48227)) (q (w 0x1f5209cc2410fa1 0x29cc3ea413b91a2 0x50654487d4827f 0x1f520a4ca2f0fa9) (w 0x6cc3ea416387fe 0x62e17487d482d3 0x1f520ccc5190fa9 0x235c3ea41a79476)))) (q (q (q (w 0x6be12086e0835b 0x1f520c1c1830fa9 0x240c3ea41b38422 0x6f611987d48373) (w 0x1f520e0c2411251 0x21b43ea41c3915a 0x72e50887d4838f 0x1f520e9ca2d0fa9)) (q (w 0x1cbc3ea41d98462 0x78e120886e83bf 0x1f520f5c7b10fa9 0x90421a41ed91ba) (w 0x1ce1208072840f 0x1f52104cae90fa9 0x2bf416d416582ca 0x143405d81690982))) (q (q (w 0x120b4c25d14b2 0x77e0ef820b83b2 0xed4299420f900a 0x189419e87008423) (w 0x7b409f42178fee 0x4fe10b833d004a 0x11c00241ed901e 0x48a023c1b905b6)) (q (w 0x24f414c82930b6a 0x1eb441480f51002 0x25ac20141b98caa 0xd541ab87930372) (w 0x1bd437b86c30d56 0x1afc15b83c30536 0x1fec1b886390c4a 0xd0412e81690373))))) (q (q (q (q (w 0xd0c195821705fa 0x26a210cc1ed0fee 0x1364065898902a2 0x1e4c3d6821b8066) (w 0x1fec15b83c31032 0x5a4195821912f6 0xd041a181ed0d7e 0x189410b87f705fa)) (q (w 0x28e440e4169841e 0x14cc0b4883883db 0x97419581b882d3 0x296402c8805101e) (w 0x228c17e813f02d2 0x20e410b87f70682 0x20620dcc169076a 0xadc1e187930436))) (q (q (w 0x6e44bd8a5b0ff6 0xcac1a0880f0d7e 0x201445187f705fa 0x85c09f816900b2) (w 0xed418a413f8c4a 0x77a0dcc83902d3 0x2a640bf405980b2 0x19cc0dc417f800a)) (q (w 0x7b43cb413f827e 0x72c54c41b98ffe 0x4fc407833d0397 0x9440741df808e) (w 0x242209fc13f03be 0x1efa0efc619061e 0xa344d341ed8006 0x29bc359420f92f2)))) (q (q (q (w 0x2b2c21c8159009a 0x1c6c3d6814d08e6 0x744053809f014a 0x20a40e680790dd2) (w 0x100c22280330b22 0x135400181ed1032 0xabc307857b0fba 0x1363c987fb0196)) (q (w 0x238443d86450a9d 0x73417386f5109a 0xa3410781db1052 0xabc065804d12f2) (w 0x1fec3ee857b0c1e 0x2a0431582fd1406 0xc0f6862f14fe 0x203c4c187931076))) (q (q (w 0x100a026c6650ce6 0x28aa03cc0030d4a 0x5361f583310f46 0x1f9c0e687650f59) (w 0x78c1b4813f005e 0x1bc09a8b1d083a 0x135432c85290006 0x1fec18588190066)) (q (w 0x22a40f68793029a 0x20ec4c180790bda 0x54c28a84aa842f 0xdec41f87ad0a0a) (w 0x7b409f80c9033e 0x18b42bd89830f26 0x56429140c99052 0x1b9c37788690d6e)))))) (q (q (q (q (q (w 0x1ba43eb80a7013e 0x3243f381cd013f 0xc10b88c5100a 0x1f7440c803309aa) (w 0x5343fd830b0196 0x22a441481ed0f26 0x29e41d898300f2 0x27e18581a3013d)) (q (w 0x201404f80c90fcd 0x22a441480a70972 0x1f7440c803309aa 0x5343fd830b0196) (w 0x260c3c9883b00f2 0x93c414409f83da 0x2064019844516ce 0x29e0f6830b0196))) (q (q (w 0x18a405384af0c91 0x5343fd809f1406 0x134275844500f2 0x19cc40789830f26) (w 0x1502026c6651076 0x27ec2b6407981ce 0x1bdc355844109a2 0x66c48b409f83b6)) (q (w 0xdec09f87e6814f 0x33c17240c986ee 0x54c1c583ce81cf 0xabc3fd414d8336) (w 0x32c01986e882b3 0xf545bc4217814a 0x13fc28e849c8433 0x3e00787130dfe)))) (q (q (q (w 0x276062809d01b5 0x3161a881cb05ad 0x14520e5c1b507d1 0x86e0cf85c50722) (w 0x164439f89a50dc5 0x87e149895c843b 0x11a112c3cd0e41 0x19d448e422f816a)) (q (w 0x1c603884688463 0x2562119c88f0e31 0x16c429942358c16 0x8e6097841e846f) (w 0x8ee40281a304f5 0x1eb211ec33d0fed 0x2ec3d6417382e6 0x8fe28687ac8177))) (q (q (w 0xdfc1c585370f59 0x936005884a8483 0x1eb2017c02f0f59 0x1f423940af815e) (w 0x3b64e780ec849f 0x1b52128c16d0f59 0x956308808f0632 0x72a12bc4f714fd)) (q (w 0x1afc41d41cb8866 0xcac19e807b0f72 0x2b4203dc62505fa 0x96e2be86150c12) (w 0x136c18d82410f39 0x1fbc41242658352 0x3a209cc1f90272 0x3a61aa8af7044e))))) (q (q (q (q (w 0x89e37386fd0ad5 0x2bf2133c3191365 0x89c3eb426b842a 0x34c4cd422786ee) (w 0x21a4065833284f7 0xa1605284750dce 0x29d2143c25d0921 0x1284239429987f6)) (q (w 0xa9606c873a8547 0xb62153c38d0ee9 0x20e2154c0b50676 0x15c11542ab9066) (w 0x16f202bc24b0492 0x50449541f383e6 0x8ae1c98b528283 0xc0443d87431181))) (q (q (w 0x15e02980568497 0x3c6021817701e1 0x3c2092c1250f59 0x1de407540f189e6) (w 0x61c0fe824881d7 0x151c11482bd032e 0x29423a4177833e 0x7f626e8266830f)) (q (w 0x201206ec0dd0b79 0x1eb4003850b123e 0xab61ce87ac8453 0xb8a014c0290f59) (w 0x9bc51942b38786 0x84c09882f4857b 0x15442c4131864a 0x294a02ac10f0222)))) (q (q (q (w 0xe0c41c410f8796 0xdfc0cc84728223 0x6661c087ad0222 0xda40cc80b7112d) (w 0x4441c087ad06fe 0x66605b82308223 0x20dc41483f71031 0x1adc3a0800e8463)) (q (w 0x1bbc23d8027005a 0x184411d875d130e 0x8c40e689db0d72 0x13ac4bd828d041e) (w 0xac42d782bf0896 0x7e43d680a5100a 0x3e3c984d5106e 0xf3c0c8889f0399))) (q (q (w 0x1740fc800f1032 0x55432587930626 0x664262883b123a 0x1eb408882bf016e) (w 0x23aa007c1b31246 0x3e007847300fa 0x604002402781b2 0x6060228836816f)) (q (w 0x115c0a58477093d 0x11040708a3f08aa 0x1ab435b821f09b2 0xcc376868f0dde) (w 0x1b1405c80b68333 0x38455f814b0f5a 0xa4c26c809b0626 0x73420485870402))))))))) (q (q (q (q (q (q (q (q (w 0xcc0cc85551052 0xb7412e862b0af6 0x1740fc87f7069a 0xafc02284c51076) (w 0x1bbc35b840101b2 0x26c4cc86ed0d1e 0x83c03540b78626 0x183c18980b71032)) (q (w 0x1ae0c0825d0136 0x7d435481170b19 0x34c2fd8a850ade 0x1ac4028b3307fa) (w 0x9743fb862b069a 0x7e406c82bf0802 0x604189883b00ba 0x1ae3398045098a))) (q (q (w 0xff4599841908e5 0xd34286850907ea 0x100412e87f70982 0xafc33988371076) (w 0x20ec02e81f901b2 0x20140358313098a 0x9743de40b7808a 0x143408bc4c101c3)) (q (w 0xc4c43c80a50f5a 0x52e33980b700d6 0x1ae339806b022d 0x18c2070c67301c1) (w 0x83c40c84450332 0x18ac1a6857b0ebe 0x29407087bd0fee 0x143428487ad08e6)))) (q (q (q (w 0x19cc0a586e700d6 0x100405b82b10c72 0x7e406c808f057e 0xc4c262883b00ba) (w 0x102a035c60f008a 0x1eba05bc293078a 0x141c45c40e1878e 0x1c842808604822f)) (q (w 0x1dec05b80e1022e 0x214c37e86910e16 0x18e44cc86e70dde 0x20ec02e81110562) (w 0x183c0228313098a 0x159a05bc151014a 0x2dc4028b330b76 0xa641fe807500ee))) (q (q (w 0x7e43fb834d0b5e 0xc4c262883b00ba 0x100406c82bf008a 0x136455f40b7821a) (w 0x17440e688190066 0x7e4035860f0f42 0xc4c262883b00ba 0x2de05b82bf008a)) (q (w 0x20a440c803304ed 0x38621287a10ba2 0x111426c84510c61 0x125c22e851b1032) (w 0xa642ba85410a76 0x15ec3fb84251076 0x45e286825d0c56 0x15d40b080d305f5))))) (q (q (q (q (w 0x1204002828703de 0x174423985a90872 0x2dc3d681170f42 0x9743fb862b069a) (w 0x36404782bf0802 0x131441d805d03f2 0x1ef403580450626 0x1ae41c86731072)) (q (w 0x4ac07b82b50d41 0xf740ea87130cf6 0x15a40d2800d0aa6 0x178413c85c70b86) (w 0x83c512858112a6 0x18444bd865d09d6 0x20ec0478829106e 0x1b9c3a780a50336))) (q (q (w 0x61c37688610d1e 0x17414a88190782 0x131441d806b004e 0x20da05bc313008a) (w 0x2cc3c740f7851a 0x206407b80b706a6 0x214c385840b0782 0x10043d6814d030e)) (q (w 0x9c14a8111057e 0x131441d805d00d6 0x2ce0ad80450626 0x1c07f86c1106d) (w 0x9c14a81111066 0x131441d805d00d6 0x4342df80450626 0x248440285170c96)))) (q (q (q (w 0x192c44c80b300d6 0x1e03580b30a2e 0x1e6456f81970579 0x1b74430878303fe) (w 0x61c37686770d1e 0xd342bd82dd0452 0x184412e87f70c56 0x44415f8829106e)) (q (w 0x66c31f81f901b2 0xc4c02e8027052a 0x1c48e85bf0802 0x114262883b00d6) (w 0x11607d869c804f 0x1c48e8899004d 0x9e3c9800780d6 0x21341e0846d05fd))) (q (q (w 0x1b24365886b0e9e 0x76c3d681ff02aa 0x41c3fd8517055e 0x21dc31585550af6) (w 0x66c14a802709de 0x1ea42a581110622 0x1c31280971076 0x27c40c405d83da)) (q (w 0x15ec0f687fb0536 0x874402862b161a 0x13bc55288771586 0x1ea402e800f035a) (w 0x25c41d808f0802 0x202ec0070c4a 0x1bec00c400184e6 0x200cc16d0442)))))) (q (q (q (q (q (w 0x1b0c16283550142 0x65453e86f5109a 0xf0c14d84410342 0x183c31c80a7122e) (w 0x44441c88190ff6 0x643d687ef100a 0xbf42aa862b0af6 0x1f1c1a5805d1142)) (q (w 0x20ec01384f50072 0x7b40038625012e 0x6600c87ac8003 0x1ae08780e70d09) (w 0x1e82018c03105a9 0x15b42f0816501ba 0xc403586f70d56 0x1b2437387350316))) (q (q (w 0x23c22085f704b2 0x15ec3e382fd0222 0x228440c80010c56 0xabc02e88390c1e) (w 0x155401c87fb03b6 0x25c41d802709ea 0x640f680070c4a 0x20ec3e380390696)) (q (w 0x9c0038625012e 0x2322000c05d160e 0x27e409e401989d2 0x17618f81ec8063) (w 0x104a035c13f106d 0xd0403d40978006 0x27e2a582aa80f7 0xa6a053c11105fd)))) (q (q (q (w 0x188c26340b3860e 0x76192801c816f 0x8d206ec3010665 0xc5c0c340f78632) (w 0x41e191884881ff 0x1f8a087c0030805 0x182c4e841178646 0x52e27187f48257)) (q (w 0xee20b0c5fd05bd 0xe3c164416d865e 0x61e308823a8303 0xaca073c62301cd) (w 0xc0c4174195856e 0x6862c087c88333 0x161a0d6c38d0d15 0x187c2ff41cd8622))) (q (q (w 0x85e26c821683eb 0x27d20efc4db03bd 0x4fc062421d8c22 0x463088010818b) (w 0xda071c37901c5 0xde407440378346 0x87e1fa883a81d3 0x20ea110c3eb1075)) (q (w 0x17b441d422987ca 0x8d61fd883a8463 0x20ea11dc3ed1075 0x17ac41d425987de) (w 0xa1e2f4883a84e7 0x20ea146c5271075 0x197441d42998cc2 0xaae32f883a8537))))) (q (q (q (q (w 0x14aa159c65b1075 0x1943d642b58caa 0x2b605687ac80cb 0x1eb215ec3a90f59) (w 0xedc3d642c38762 0xb261cb87ac858b 0x1eb2165c5170f59 0x5bc3d6416b82d6)) (q (w 0x2e605c87ac82df 0x1eb202dc05b0f59 0x17c3d6406180c2 0x57e0af87ac80bf) (w 0x1eb2166c5110f59 0x4743d6411f823e 0x48609087ac823b 0x18a084c10d0211))) (q (q (w 0x4340334063821a 0x285c195828880cf 0x4f6143813c821b 0x193a144c5290565) (w 0x87c14c42d18596 0xb7e26c89ae85ab 0xb96057823f0981 0x23ca174c21f0535)) (q (w 0x24dc4f442f18b6e 0x2e400242fb8346 0x1bc4470801085ff 0x482008c7710ed2) (w 0xb0c168405f80be 0x1ed418687da8603 0x3dc3c643039392 0x1f9a189c7870f12)))) (q (q (q (w 0xa6a18ac80506e6 0x8ec03a431f8442 0xaf4211432184b2 0x243ff432782e6) (w 0xadc0ef432d8f86 0x8ae114822a83bf 0xa6a199c1d10279 0xa3414c4339846a)) (q (w 0x214c3a4821c867f 0x38c21580e8843b 0x204409240e987aa 0x2ec52d80468683) (w 0xb5e05d82d68687 0x2c221a0c34105c9 0x25fa1a3c36700de 0x8842104349811e))) (q (q (w 0x108411880948697 0x23e44ff40958536 0xd3601983230f76 0x7ce14381f30af1) (w 0x27141a8c28d0555 0xf0414d435d8842 0x6be0d782f286bf 0x1d2168c2c505a1)) (q (w 0x9ac00c40f181e2 0x9ae05a89c70652 0xacc14d82590a51 0xb5e15e82d68567) (w 0x57c0b7812f0ee5 0x88409841d383a6 0x189c43982e68263 0xc3c30c84db0196))))))) (q (q (q (q (q (q (w 0xd8e118829a85cf 0xa1c239436580ea 0x1c6276807086db 0x5e427980ed08d5) (w 0xdbe04587f881db 0xa6a1b8c321083d 0x1e426043738452 0x4ba03cc48b090a)) (q (w 0xdd6155841f051a 0x184002437b8452 0x2bc030c12503b2 0xa61288029047e) (w 0x17e11f810b00bd 0x8fc27480af0681 0xd0612c812e83b3 0x74a1bec423083a))) (q (q (w 0x3721bfc02f0662 0x1aea06ec97b0196 0x664152884d0ed2 0xa3406b4381811e) (w 0xe1e14682448707 0x42c22e88110239 0x1504315828d0052 0x8fc05782e50a76)) (q (w 0x7b2014c4f504a2 0xabc17d439596ce 0x21dc17287fb084a 0x13d4306839503da) (w 0xe5e41485c50222 0xb942a0845d0c55 0x13d40148397047e 0xa641b8251101e)))) (q (q (q (w 0x1f9c128c8a3106d 0x472014c029072f 0x454014410b8216 0x456162864e8053) (w 0x1f9c451883d059a 0xb1614385bc823b 0x276c5b382ef106d 0x201415882fa8737)) (q (w 0x20e448e86e50b7e 0xe6c27482e5084a 0x47408888290c22 0x4760f6880f0052) (w 0x4da014c0291071 0x47401482cd022a 0x47601387e68053 0x1f9a1cec80f0686))) (q (q (w 0xb343c98115000e 0xb36014839c822b 0x6842cb844503e5 0x13043fd842501c2) (w 0x9743fb862b0656 0x8fc05d87930f7a 0x183408a82cd0bce 0xa440780270fce)) (q (w 0x203c08a88391052 0x185c1a640278052 0x9c0f64029852a 0x38603587e6804f) (w 0xe5a08ac80f0622 0x68640780270622 0x684166c7f71581 0x686407802705fa))))) (q (q (q (q (w 0x9c0d0805d101d 0xce613983388343 0x1ee402e87f70f81 0x9e01382fd0342) (w 0xd9a0d0c5430d5d 0x6be174821f035e 0x3c611a80f10879 0x15a1a6c3110fcd)) (q (w 0x1d3443486df01ce 0xadc1c282950e8a 0x2dc22684cc80af 0x1cf435080fb0a4a) (w 0xac34480a1019a 0x23c10281ff03ae 0x2de39682af0346 0x127c22c84c308a5))) (q (q (w 0x2a400989e908fe 0x1c4440581fb0852 0x2dc14984050e1a 0x1a3c37786ad039a) (w 0xabc07386ed10c2 0x183405386e710d2 0x93413140138346 0x20644bd803703b6)) (q (w 0x1b9c43488370026 0x183405386ed0d1e 0x18ac3fd857b0346 0x3643f3883710ee) (w 0x2c240d7401389d2 0x4cc4d88067006f 0x4a053c0b50652 0x203c013882904a2)))) (q (q (q (w 0x228c05387f08027 0x4c18887e7022a 0x4e31f880f004e 0x2d405381a7138d) (w 0x203c3388012814f 0x2a607380b68027 0x2de41e88770ffd 0x21a434780a91031)) (q (w 0x1b9c37682ef00a6 0x268415788e90db6 0x16fc14a87fb043a 0x20dc48e89850072) (w 0x4440d1839b1072 0x4c40780271052 0x62403a4039872e 0x4cc13582350236))) (q (q (w 0x2dc3fe80b50a16 0xc4418387e70f8e 0x13a4407803905fa 0x2a609b80398026) (w 0x167a05bc0131071 0x15443a280570dfa 0x10941e182b7033e 0x20142df8b2f06d2)) (q (w 0x265c48e85330032 0x2a42c580b70a16 0x9c407803900ba 0x29c3ff40399052) (w 0x9ac01080f080af 0x122c1948133138e 0x142c48e87fb0032 0x2a405a803900ae)))))) (q (q (q (q (q (w 0x472009c0270026 0x66407801300d6 0x140420582710449 0x1c2c029824914c2) (w 0x109c36c88e10436 0x2b5413b86cb0d9a 0xbbc2bd88190066 0x5441c4825d0c56)) (q (w 0x183414a819f133a 0x1e4c00c88370b8a 0x9c40780131052 0x20dc4a887fa8033) (w 0x4c08e80190073 0xbf41664019901e 0x15c338801880af 0x20f200cc80f0026))) (q (q (w 0x17609f80c5076a 0x27aa053c4d912e1 0xa5401c8839132e 0x47400c879300ba) (w 0xe64078013004e 0x47401c8951106d 0x20e201cc80f0026 0x64407811d0422)) (q (w 0x5dc33d405d8026 0x29ec04e812d0aa2 0x1da434986df11c2 0x136c31387670ee2) (w 0x18240a880290c2e 0xe1414a819f0b16 0x265c48e88050b7e 0x20a402b87931072)))) (q (q (q (w 0x47400c803900ba 0x7b4013880f0026 0x662e0854c8027 0x1fda009c0030025) (w 0xd7c205402780f6 0xe619781d28053 0xa34097805f06e1 0x8fc12e837b0a76)) (q (w 0x15e0098173005e 0x150408f845f01d5 0x13a405781d905ca 0x17611f801302e6) (w 0xd3c0e183410845 0xbc1a1805700ba 0x4ba02bc01302e6 0x15c110841f070e))) (q (q (w 0x1760098173005e 0x1074401836f0e39 0xcec169832701da 0x17e15e8173015a) (w 0x11cc251832106c9 0x1d744bd844503e6 0x15043d9838d0b8a 0x14ec14687f705fa)) (q (w 0x20e40b9823f04ba 0x179c41481ed055e 0x1ecc3fd801300ba 0x117c5bb407b8026) (w 0xb942a081e50902 0x5cc27480af065e 0x1ec41b409d847e 0x269416d407b8fce))))) (q (q (q (q (w 0x1a2054c5ad088a 0x129425082db0042 0x8627285410982 0x8440d82750151) (w 0x1f0441e87fd0f2a 0x4c402f8125047a 0x8fc03d82bd0176 0x4c414817300ba)) (q (w 0x17614180128043 0x1f9c02e82171031 0x3744148013047a 0x68c16086e710d2) (w 0xe3c3fb82fd1052 0x8f43f3805d014a 0x4c3d987fb0026 0x20dc41c802103da))) (q (q (w 0x17614681428043 0x252034c0250261 0x2bbc457407b8642 0xda04ac17909d2) (w 0x108420e806303c6 0xde0bc832f0442 0xd84031c28d1611 0x15a054c3930556)) (q (w 0x1294367405785ba 0x8b40058018815b 0x2b2c14e86d7040a 0x3e4094818500da) (w 0xd5438687110dd6 0x1bf4347886106ae 0x1b9c376863910d2 0xe3c1578187100a)))) (q (q (q (w 0x8a419080770fce 0x186430484010782 0xb14239400b8b16 0x24c28480e5018e) (w 0xd9425280430d9e 0x135c40c81a1083e 0xda44ec86190c12 0x241b64019883e)) (q (w 0xa6429d85e10a12 0x10c14680188087 0x61c40286e709d2 0x10841a7841f0be2) (w 0xc0c00587e70c4a 0x5e43c9401985ba 0x15c00980210032 0xa3402140199052))) (q (q (w 0x133c00c812f02ce 0x2c3f3838f13b2 0xc0c02b80131052 0x2e0f682dd0042) (w 0x940bc833b06f9 0x2e009800b0f26 0x11cc00cc2870535 0x2e005883880af)) (q (w 0x298409484f90e41 0xd5c23c86eb0e22 0xbec43486fd10c2 0x1b9c3768641100a) (w 0xabc4c781ad071a 0x1f9a036c19f0b8a 0x15443a686f1054e 0x17c27482e5084a)))))))) (q (q (q (q (q (q (w 0x162c2e282dd0c12 0x4c414819f0042 0x1f9a02fc00b0f26 0x1dc03682dd012a) (w 0xf0400982290642 0x182430c830d0b16 0x2c3c988290042 0x135c250881880db)) (q (w 0x6427e854108e6 0x162c11181ad15b6 0x24e18684e902f2 0x1f9c0218383115d) (w 0x13a4009817905ba 0x8441480130126 0x2c02f806d0f26 0x1fea005c83903da))) (q (q (w 0xcbc3fd40438442 0x5e4146812f0842 0x17c12287fa80bf 0x107a02fc0130086) (w 0x1e4a036c173005e 0x4a02fc00b00be 0x1fea021c00b0086 0x24e0058013013a)) (q (w 0x1d404580b503c9 0x84c5a5827d01a2 0x1fec19780370842 0x17c00580430126) (w 0x2e3c9801302f2 0x146c26d80cb1685 0x133c17b82a48087 0xa740d28a5480bf)))) (q (q (q (w 0x22e15b8a4f0dd6 0x189c3b3872d0085 0xc8c2c5860909b6 0x22c40240438c32) (w 0x1d9c3b888690da2 0x1864021805f0c4e 0xc8c2c586090802 0xc8403b82290782)) (q (w 0x10e41480130ff6 0xe3c15784db129d 0x1b4191858b0346 0x107c012834e80bf) (w 0x32c06d408b8842 0x1dc434980470136 0x1f9c01284db0c4e 0xc8c2c5860900be))) (q (q (w 0x4bc04581450c2e 0x1fec31280d9051a 0x20a400980430556 0x1da426d8254804b) (w 0xe3c05282c1109a 0x4bc03683230346 0x2c0128221051a 0x1f9c41480130042)) (q (w 0x84005802500d2 0x4c01282450026 0x960f6800b0042 0x21a4021c9890ff5) (w 0x136c31387470ece 0x67c2c585c50c12 0x88430b83c10646 0x32c40a8626808f))))) (q (q (q (q (w 0x162c30487fb09b6 0x20a428d86170646 0x4c41480470556 0x1f9c1928a4680bf) (w 0x1dc439686f1129a 0x185c3a386270ece 0x162c2e2860909b6 0x11c28d8323033e)) (q (w 0x9402f88290026 0x17c12280210016 0x9400580210026 0x286a005c83903da) (w 0x860bd84e9068a 0x960b982c9083d 0x2a023c0cb0301 0xd6c152400b8006))) (q (q (w 0x5e41ae405f899e 0x22e312809680d3 0x2c009840d0a65 0x4c2d883748127) (w 0x16dc04c40958016 0x24742858079012f 0x5e404a829b09d2 0x1e600980930016)) (q (w 0x27614685310471 0x2de00582370025 0x316327850f0a91 0x1cc2063c28503d9) (w 0x11cc03a850f0946 0xa3406380190462 0xeac3f382c30536 0xd3c3fd80130016)))) (q (q (q (w 0xbf414d80c50756 0x4c04980790f26 0x25a03cc0b70016 0x1e4155409796c6) (w 0x9cc12740798126 0x25404e88bd0ca2 0x88418f82450b62 0x1932049c0130016)) (q (w 0x14cc0054095812e 0x276285800a812f 0x1dc437885ef0fcd 0x20dc30486170c4e) (w 0x150426784e5072a 0x24742db8099090a 0xe6420a8805013a 0xc7c1928093012e))) (q (q (w 0x4c41480790662 0x1e600182fd0016 0x3ba049c8370fee 0x142c2a080d7011a) (w 0x1f6a046c79309d2 0x24742df81df04ca 0x23404588290c12 0x96419084110126)) (q (w 0x16c403c83c10442 0x25c1cc83ab100a 0xa6a046c00b0026 0x13a42bf80750502) (w 0x1e4c0bc842103c6 0x23404b85b100f2 0x25a04cc0130016 0x99400580130f4e)))))) (q (q (q (q (w 0x22c04c891d0b7e 0x20a404b85b10126 0x1502049c0130016 0x1d404884e90a16) (w 0x2460bc834b0502 0x266122828d063e 0x18b454084f10f01 0x15c41cd89d4816f)) (q (w 0x7a414780b70f82 0x29417981d10516 0x6a415880990f26 0x16c403c87e70c22) (w 0xe641d582c3100a 0xc7c0468829012e 0x266009800b0126 0xa3418f80790121))) (q (q (w 0x4c0058093048a 0x1bc42ef87e68123 0x1d402f86270ee2 0x2ca4145809d117a) (w 0x185c048879305e6 0x26431286090116 0x24c122831f051a 0xb0c1cc8805011a)) (q (w 0x4c41480970756 0x2e00180790016 0x1e22009c80f160e 0x25ec199400f801e) (w 0x21dc3fd80b3032a 0x23c1a6883708e6 0x192c28981b3100a 0x1b9c43487e7165e)))) (q (q (q (w 0x20a43f381b3030e 0x24bc33a834d0026 0x4c407800b001e 0xed41178792801f) (w 0x40a007c013001e 0x13bc260862b084a 0xdac3768861106e 0x1b9432588050b7e)) (q (w 0x1f9c3c982cb015e 0x203c414800f0026 0x17e407800b0cea 0xac39080a10089) (w 0xf341708819039a 0x4b4205848f03ae 0x254c10281ff14c2 0x1a3c36e88610e16))) (q (w 0x101c37786ed10a6 0x18ac3fd857b055e 0x67c14a84ef10ee 0x1e4c41b8611070a) (w 0x5541a688290fce 0x2c02f86750016 0x7c80f001e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136904566120501),(1,169),(3,4362510361),(4,544996034964021289),(5,15301853280),(6,732891937394493123879929847825),(7,8412580087704513224728),(8,933438225419053302684089491492),(9,138553767493758),(10,534850550051491080441796223129),(11,70126147119322284827148440),(12,129205367980134),(13,106115154387097),(14,106115422937269),(16,7121262960503069745248),(18,7121298999197236461596),(19,1121495823218901032),(20,792353560877782719911027933216),(23,106115556016156),(24,1071982617543622758),(26,106114751537196),(27,41874596825418817007988711929342697501),(28,7121289989797414535196),(29,16912425057),(32,125905155432492),(33,11437801014920722399257),(35,4611965271844411645977),(36,703177749821777115434740514833),(37,130304744882234),(38,16711131233),(39,16644038781),(41,742796666782169733297973993489),(42,386578382959300113187698798991781612724244),(43,112162937749606),(44,12550840364),(45,79724056453148),(46,57429880105955486069669984),(48,66497856896837420581224476),(49,1004387937511276573),(50,112709404557340),(51,9298023808194400591901),(52,58337681387909117746593888),(53,12147687468),(54,7121298993144553373724),(56,905329640121507985),(57,70729171052466017311842349),(61,477900471950685722933180809261),(62,139104127393836),(63,130307497500716),(64,9187509983536232071320),(66,1053944579064422445),(67,1053937981793255469),(69,15301812329),(71,974901),(74,1139542112666615853),(79,15906676860),(83,2048704126141286925042070294044694),(84,58337681401426511886286877),(85,130307900350508),(86,8117472722070445105248),(87,10268876828),(88,1031424932129742981),(92,10000310300),(93,12147925020),(95,810731505810702365),(97,34437948204259165020753987008126679154742609969160),(100,136897586765883),(106,1135037413930401837),(112,8053489708),(113,6368991071057130167259431679688708),(116,3501389879884580791183245384953058223531991056),(123,11363739317399145783337),(126,162185079373900),(127,11363433064927097757721),(128,1139540462862344236),(130,8117436684470956949532),(131,89464975092337560468619289),(132,12483518493),(133,66497782988262836293173276),(134,75262569071040629803516007),(135,109963377836135),(137,7121285486198257819692),(139,113643491687321268010688537),(140,109959283810345),(142,12080840769),(143,8117414157133414563868),(144,8117414157133414498332),(145,4649079464410648657936),(147,16643973223),(149,93091752492637402220044329),(151,106114751643692),(152,869298094457921662),(155,12886376569),(156,37886770858703129731698235090246410281),(157,1031430429889437740),(158,1058455874735947878),(159,16711589932),(160,125907571097644),(164,9187347846801814454316),(165,84629271813875194875027476),(166,29319144589005041095122969),(171,125907571646627),(172,12214247475),(174,9150648035978360823976),(175,106113677910044),(176,108202698242185890940477463),(177,125907840032812),(178,15369535532),(180,16980025388),(181,106113677860892),(182,7416460415725697441888),(183,106113677795356),(184,139101174456416),(185,106113677393948),(186,4686013486607672713261),(188,106113677860960),(190,544758906659393423114151034976),(191,990910678767673506),(193,1058473471150161964),(195,93094150754016218652680221),(197,15906676780),(198,470474041341872926701439352935),(201,15237474508084322050083),(203,107598678076773038303813667),(204,93091900318792670742028313),(211,12148056108),(213,107598235323386771469148165),(218,125905155678252),(220,76169706153089825214619689),(221,125905424130092),(222,1058437182904361004),(224,1135037413930541101),(226,1058471819668267052),(227,139103993077804),(229,125907571597356),(231,869298094726373530),(238,16644022369),(243,92919941062758),(245,129757741097004),(246,40),(247,100616522457190),(248,100617059360870),(249,71335294218790557849731174),(250,36574286183420223587688504),(251,819750800968704103),(254,299610808651682561162725400617),(258,732891939054749636707565772808),(259,76170960743384612085202989),(260,16980123692),(261,103366643449900),(262,16644571261),(263,136903694819427),(265,869299193969549478),(266,855785096552423587),(267,30528070417631267571081241),(268,314467903544854217831882334249),(271,105015911309438),(272,106115691372670),(275,314474551087317579503073837092),(276,106115691405438),(277,8744815142966182453374),(280,131403384602726),(281,1031430429822328980),(283,139101173710892),(285,106115691307134),(286,136902151151712),(287,14831845404),(288,139092314988589),(290,122058744193150),(293,314467297569306890674326806566),(297,107598678076772488548261924),(298,13872496534515737862185),(299,1121506821087338649),(300,106115691176062),(301,36573991003988746660413476),(302,16711884896),(303,100617462030484),(304,304565894498710806495960145956),(307,299608088568588428247082311721),(316,108203214755541699262930991),(317,7010586996362240524390),(319,1121502422638190758),(323,131407411134566),(324,130852487938145),(326,122606217838688),(332,130856783429758),(333,15973466238),(334,2361403943108284235792),(335,36572699533718812222627865),(336,1031434826929086567),(337,128656887849056),(338,109959283679257),(339,93091900318792670742159401),(340,106115020128409),(341,14899724414),(342,103916399665180),(345,130854836748385),(346,14966571135),(348,973114566983039885194119266308),(349,125907034874009),(350,106115557138460),(352,11363464596172608667668),(353,139101174472732),(355,828762947690102886),(356,106115557187612),(357,16980353052),(360,16980025372),(362,1071978769655718014),(363,106115221594140),(367,84627500849890621204365320),(370,972885281919991836),(371,36574286156372234322886681),(372,130854434562174),(374,12885942397),(375,136902687375456),(376,1067482319873966182),(380,9335101965917245333685),(381,19275996696640530594842796034907062313),(383,10872856604),(384,16980123676),(385,819754099503210553),(388,2048704128861886609078791503609881),(393,762627285891990884438325436440),(394,102266661478445),(399,130854837215358),(400,106115691053182),(406,76169042007237383523516519),(410,1072087207587488929472143761444),(411,1121522214786998420),(412,129204898619518),(415,1071961175590158432),(417,12147064860),(419,855786744947286045),(420,113643491678315717419507753),(421,7121271975400449507454),(424,104464275980384),(433,104465349722214),(434,855770800283697254),(438,131405330759782),(441,130854837248126),(442,58337681405918566641565740),(447,1121502422368616476),(448,272246665178643696277142628482482675359769),(451,869295344067788896),(458,15302459497),(473,765083518638308381506966822937),(477,1139516820879220884),(493,38083524784860919274651664),(497,106115691405456),(499,89464975092333711976595481),(504,842273747377504358),(505,136902151053414),(534,15237542093419243724850),(536,8227792856207959072824),(547,128106528039079),(548,1630311),(567,222658218901580),(588,139101174456429),(594,114912455172192),(601,41376927454870847589478084065042301030),(607,139101174407321),(610,8523808833),(626,14564270176),(627,1116976276981882953),(628,14563876960),(632,136903761928288),(633,119310501748832),(644,14832738400),(645,16980353120),(660,14966571105),(662,136351522463861),(663,129757741654118),(665,16980082784),(666,855787295844008087),(669,999920078052130912),(672,990910679237263456),(683,9335101965919057543316),(684,1116992773347024949),(689,131407344443495),(695,131407277252710),(696,1116985076765630517),(697,130857454583910),(699,127556637737062),(700,130855172620390),(712,136904835899494),(713,128108474212454),(714,128108473950310),(717,93091014604860054992822297),(720,15369576617),(722,11364032085459785195545),(724,1049464070926041191),(725,1117020814115668071),(747,16644038753),(753,127558718529717),(754,9187505468939475034215),(760,106115557187628),(761,139103590490214),(768,8449581673792694198408),(798,55012766084243060171284505),(819,309516445692932055387276156969),(822,1040449),(838,762627285965543622970643488804),(839,3481897),(840,3514653),(841,3547417),(844,1139530015287214261),(847,215507366297616),(851,1121522214451314790),(859,3514649),(861,930967483902603376592316465193),(865,3416379),(870,3449129),(872,3547433),(873,12885942392),(876,3416365),(878,3481901),(885,93696104717478324525719593),(888,3547445),(894,3383611),(898,31132238197548901095252000),(908,869295345544495252),(911,131403519107230),(914,13872496542763081867320),(925,109961364316249),(927,16711737446),(933,16980418748),(935,3383655),(941,125906363687014),(942,267426182052009765736313929769),(949,8117540282662395191392),(954,93091568025197764837482537),(955,3416445),(959,9187528012779423596647),(974,2454438988526135712069999804194852),(975,139103792046285),(976,15705350341),(980,16980418656),(981,127558718095404),(985,136902151168096),(990,16644022337),(997,693273020434064475570141577233),(999,16912425025),(1003,11363757331797856657444),(1010,94905178115550792137392154),(1015,102266795630643),(1017,139101174407264),(1040,138550545686645),(1042,3691814532291647267390386076008484),(1050,11437445230550093045801),(1056,819754099502686233),(1061,732891939054745133107468615688),(1062,3416373),(1063,3088693),(1065,3449141),(1066,139104060186805),(1068,32039338390617948640468996),(1070,16980459741),(1072,3481957),(1075,1697253593662491852804),(1076,3383607),(1080,136904768413877),(1086,16711590041),(1087,990906277969002585),(1092,136904768495769),(1095,15369412773),(1100,16980484325),(1106,129757741351061),(1107,136904768397465),(1108,136904567095398),(1112,299612622593814306417486962729),(1113,127558718529700),(1114,2454429080168605373436202959872041),(1119,125906699329684),(1123,136903694672053),(1127,1121523864054538393),(1136,3416421),(1154,136902688120985),(1159,136902688121001),(1164,1031445275444060308),(1165,15237542078023329046553),(1166,16980476000),(1173,125907571605606),(1181,139104060186811),(1186,869295343665283174),(1187,127558718136453),(1188,1121526064956604518),(1192,136901480063072),(1193,732891636823294734149783724068),(1196,93091568020694714965925929),(1201,1062975417483559014),(1203,65289115531160426537713800),(1208,16783288479585856710620094892066676758),(1209,125907840041101),(1212,136903694819430),(1213,16711753830),(1217,16711688345),(1219,16783288447400322568032357254172934152),(1223,93091900048576693099929636),(1229,855784545454309478),(1230,2353026940205645760928668862193700),(1234,8560181062994285076582),(1238,299614134304675812642107269161),(1251,824258248618221716),(1252,819747499278802997),(1257,1031433177661751398),(1259,12483272827),(1268,107598382910851808959569961),(1270,138555109056565),(1272,756688308402593845),(1276,125907571744870),(1279,732891031327367254858969456648),(1281,136901613322292),(1284,767561209928672056132652630020),(1287,14905446618409539559458),(1297,881448370804924729788666847273),(1298,13134568225872584024105),(1301,136904768495799),(1307,1121496924676415511),(1319,93696104717478324525588505),(1322,6287839149721668752245907385352196),(1328,107598678072269438676475945),(1331,703177749821822150881258446868),(1332,1121496924677243028),(1340,1067482317055287450),(1341,693273020434064477219677478917),(1344,136903694753975),(1353,1044961021121700003),(1354,16712007833),(1356,12148031637),(1357,10872889493),(1360,93393873249063318258499606),(1374,855784545655701656),(1380,125907571744937),(1391,107598678076772488548032553),(1397,113643491687329514817781785),(1402,36573843362459620370456612),(1426,93091900341310668879011876),(1428,1116991674909138969),(1435,1860043276858998806),(1452,1031427680908894356),(1459,125357748199465),(1465,756693258285949060),(1468,31133566376635756515336233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472318 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1e4c007887d106d 0x3e005880f0cea 0x206426f80cb12e1 0xa2015c82912f6) (w 0x1b341cf870b012a 0xac3828953100a 0xa5418e800b02b6 0x1c3f38169033e)) (q (w 0x28dc18440299052 0x1a6440c8805014e 0x1fec463832b09d6 0xc74005815b0052) (w 0x1f9c0b4819f052a 0xe1441b8829000e 0x1c3f382d102d2 0x3e0078013101e))) (q (q (w 0x2c009c675101d 0x189a007c1ed001e 0xc545bc40298022 0xae3f383c10452) (w 0x1ffa022c983106d 0x1dc412387c3066a 0x96c31388250b8a 0x6a430a857d0c12)) (q (w 0xc64180815909a6 0xb0c20e405f83da 0x17c110832f0076 0x2c41480450fce) (w 0x1e6007816b0006 0xa2046c905106d 0x1824005838b09a6 0x20a40cf86150afa)))) (q (q (q (w 0x4426982548053 0xe2c18c857d0896 0x7b43f3819f011a 0x20a4005800f00f2) (w 0x3c12b88368023 0x1c419040798022 0xc344ce828f0836 0x16fc1d586090676)) (q (w 0xeac09887fb10aa 0x1e40f6819f0076 0x44007800b1052 0x3c2d488888023) (w 0x7b40fc8011106e 0x884197841c80e3 0x20a40b582c300be 0x17e0fc800f0016))) (q (q (w 0x13744d684990271 0x15f41c5800f0052 0xa600588290632 0xc7c2f081f51031) (w 0x150c18c805f0052 0x20a400786090022 0xec03881ed0fce 0x3a008c00b00e2)) (q (w 0x20da014c011097e 0x7e42f2805f8076 0x2c008802903da 0x106c09a871e8023) (w 0xb241b982ab083a 0x21043c540298452 0x1fbc18a802b0eba 0x16fc18f83730536))))) (q (q (q (q (w 0x20a4161864d012a 0x7b40fc87e70022 0x64c02a402b801e 0x24ec325880509fa) (w 0x298451185bf0b8e 0x1bbc376869110c2 0x3fc0a980a50dce 0x160430885430f26)) (q (w 0x20a401587e70716 0x7b4008800f0016 0x15602688388057 0x2c0158071906e) (w 0xf6c15c869e80f3 0x1e4015803a811b 0x1dfc317402b8016 0x100441b8a030c5a))) (q (q (w 0xafc0f681f9001e 0x5bc19040798056 0x1da408b87928123 0x18540f68adf11c2) (w 0x21542df80790c12 0x44007800b1052 0x24421140118056 0x57c20e402b8836)) (q (w 0xec03c40918642 0xa22008c00b0022 0xc04007407984b2 0x25e022800e8127) (w 0x1c6005809300e1 0x1e4c0a6897b1031 0x7b4008800b0133 0x25c41b87e700e2)))) (q (q (q (w 0xc64269879c80e3 0x641438078812f 0x25c2df864b10ba 0x20a40d4800b03da) (w 0x1c4008800f0116 0x2a008c0930716 0x1f9c00880710076 0xeac04a82b28023)) (q (w 0x44007800b1072 0x1c602688368023 0x4203cc00b0022 0x4600580790cde) (w 0x3a01cc02f0071 0x3e41c80110412 0x4600780710015 0xac01a8091025d))) (q (q (w 0x19bc008402b805e 0x1994005c00f0016 0x203c1808838801f 0x92008c00b098a) (w 0x295414788050782 0xcc21489ff1412 0x20641ca800d13d2 0x25e4434868f10c2)) (q (w 0xa9c3ae86e70dda 0x97454087fb02b2 0x260c3c98317009a 0x442e2838d106e) (w 0x2c262880f03da 0x1f9c0d48611011e 0x864414400d9052 0x85c3fd40118016)))))) (q (q (q (q (q (w 0x25ec3d980259032 0x1bb44308adf0132 0x5d44c1879301fe 0x1314407883703da) (w 0x20a43f386110016 0x19a4005400d801a 0x14ca038c00d006b 0x24641c80798586)) (q (w 0x19b40068035101e 0x2c00686630016 0xbec02980e88127 0x5c42df880504c2) (w 0x1c40d4800b123a 0x1b7437386fd055e 0x1dd4376886114c2 0x1824049838b0ff6))) (q (q (w 0x3404581ed1052 0x2b45128944812b 0x218448e850b0b7e 0x5b41cc81870dda) (w 0xad429d409783da 0x25c274850b002a 0xc41c8095065e 0x203c0bc80931052)) (q (w 0x1c6038800b0cda 0x34038831903d9 0x1c6006800b0cc6 0x21343b4808b15d5) (w 0x18243c9831b0b36 0x20a4005800d0c26 0x363f380710126 0x2c2628045101d)))) (q (q (q (w 0x203c19e82d6808b 0x3441b800b098a 0x14c53d80e280e3 0x1be436c86c30d6e) (w 0xadc1ea80430dea 0xde40f682dd0616 0x4341638a988087 0x135402187fb0776)) (q (w 0xeac42a85bf0096 0x20dc19e80031072 0x2c262880f001a 0x54c41481ed033e) (w 0x1994022879300e2 0x10e00586690016 0x20e2022c6630015 0x2c336880f0fe6))) (q (q (w 0x20da029c043001a 0x2c262880f047a 0x14a006c00d0086 0x20e2006c00d008a) (w 0x1160068043846e 0xd0a029c00b0cc6 0xc343c54071801a 0x943c9408b8646)) (q (w 0x20da012c1ed1052 0x53c024409384fe 0x782024ca67053a 0x153c0cb854501fa) (w 0x20a40d1860d0c86 0x1f9204ac5010a0e 0x170442c846f141e 0x150c12981d50356))))) (q (q (q (q (w 0x1242838501012a 0x9416e8093100a 0x81410081d104d2 0x1bf4348868f10c2) (w 0xb0437386ef0dda 0x206418b80a50066 0x1004006838f0f26 0x11431b860d00a6)) (q (w 0x7b40d18b670016 0x8fc03040259052 0x82a024c173005e 0x3401780490172) (w 0x21fc4c34049804a 0x47c032809b0952 0x3cc03b80830242 0x293c1ab8205053a))) (q (q (w 0x9bc43486fd0d1e 0x89c12586e70dda 0x20141bb87d707aa 0x10043fd81590092) (w 0x2d9c00580450c6e 0x8fc41481a3011e 0x940b9800d005e 0x1e4c40c8033062e)) (q (w 0xdfc41b404983da 0x14c00680250092 0x12602c87e6804b 0x14c006802501c1) (w 0x212c016829c804b 0x76c4a9827907b2 0x1d3c3478581106a 0x1bb4177820f10d2)))) (q (q (q (w 0x68c0cc88370dce 0x20a4022860d0802 0x2c30e802509ca 0x14c3c987fb0616) (w 0x34024800d03da 0x2c1ea8046805b 0x1fec016880501c2 0x114029800d0f26)) (q (w 0xb43d98836805b 0x41420f402d80a6 0x11e017835307c6 0x11c40280c90021) (w 0x5244bd84a50ff6 0x1c43f388370a82 0xb411f802f02e6 0x14c022802509ca))) (q (q (w 0x20da008c1ed001a 0x46008898300a6 0x44005866d101d 0x42012c0350023) (w 0x402007c839001e 0x1b4c006807d0a26 0x71c239800b004a 0x3400586d3001e)) (q (w 0x3609d800b804a 0x232007c2290151 0x30c06f80a3028e 0x21a406582df0f96) (w 0xcc3b886930ece 0x9645f800a8023 0x42016c0bb057a 0x1aec3b388690dd6))))))) (q (q (q (q (q (q (w 0x1fec40c88050c32 0x181c2008663001e 0x27e415280d90116 0x1f9c016800b0cde) (w 0x352007c83703da 0x157c2b98437050e 0x2c2ca81bf12c6 0x223c2ca87aa8023)) (q (w 0x1114008402d8016 0x832008c00b13f2 0x4f2007c839001e 0x15743d081f3088e) (w 0x274a017c00b0ac2 0x251c002844503ce 0xd600585a10b2a 0x1e4a022c2bb0015))) (q (q (w 0x2c3f3800f0576 0x11e4fc800a801f 0x832012c2ad0049 0x4ba007c839001e) (w 0x16740054015802a 0x14e219800a8093 0x2a02cc5610015 0x10ec00540618ab6)) (q (w 0x1c621b800a80cb 0x2a03bc5cf0015 0x6dc005407d80fe 0x20e0e4800a80ff) (w 0x2a045c1b10015 0x2ac005408d8abe 0x2564a3800a8127 0x2a04bc8990015)))) (q (q (q (w 0x58c005409992e6 0x2862f9800a813b 0x2a051c7a10015 0x22cc00540a78aae) (w 0x2ae300800a8153 0x2a059c88f0015 0x5c00540818102 0x2de564800a802f)) (q (w 0x2a05cc1830015 0x22a400540c38d4e 0x31e2c8800a818b 0x2a064c9490015) (w 0x24ac00540cb9232 0x35e2c9800a819b 0x2a06cc79f0015 0x2c400540db8b2a))) (q (q (w 0x376150800a8163 0x2a070c5e30015 0x14bc00540e382ba 0x39e19b800a81cb) (w 0x2a074c1570015 0xbe400540eb840e 0x3be3a5800a81db 0x2a078c1c50015)) (q (w 0x59400540f3836a 0x3f60c5800a81f7 0x2a080c1eb0015 0x6ec00541038966) (w 0x106020800a820b 0x2a086c1cb0015 0x168400541118466 0x45e3ad800a822b))))) (q (q (q (q (w 0x2a08dcb590015 0x2a4c005411f8282 0x6000800a8243 0x2a018c0310015) (w 0x2294005409f813e 0x2e3d4800a824b 0xc941638a990221 0x4a603f80048223)) (q (w 0x4b605a80b10e32 0x44600787e70222 0x232099c0830009 0x92041c0650106) (w 0x6f423940258176 0x271a09dc09d0273 0x2c605a80b10252 0x28c239807d00b1))) (q (q (w 0x1f404980e280fb 0x42a016c1a7005a 0x8c028808900de 0xcfc03a407d80ca) (w 0xa1c2bc81f105d6 0x1f404c805b01d6 0x11c222825f05b2 0x2cc03280bb047e)) (q (w 0x142012c025000a 0xfc40118087068e 0x8e23980730926 0xa1c53c806305a9) (w 0x38c00280650046 0x97c16d8067043e 0x19bc0998025008e 0x20dc1768a99005a)))) (q (q (q (w 0x8c414380848047 0x2ec08d82ad0062 0x87c1a8827a804b 0x19bc012811b00ce) (w 0x7bc03f818f0276 0x87c29a899a804b 0xc41678231010a 0x7bc03f818f058e)) (q (w 0xb41438030805b 0x1fc0f7813b004a 0x2c41768023106e 0x3c3f381111072) (w 0x8e19e80c4801f 0x9606381030101 0x32403882f101a9 0x1b4c00880250186))) (q (q (w 0x229c011813f0c4a 0x31c0418129018e 0x3c3f380c710e2 0x2e4051808c801f) (w 0x20641c087928023 0x20e2011c1ed0ff6 0x3cc0024025809e 0xc60458004805b)) (q (w 0x7b2008c0db0021 0x41400840478232 0xa9427387908023 0x106020802c80a3) (w 0x2542bb81e70009 0xac1a7844501b6 0x156415f8023019a 0x27b415f8137019a)))))) (q (q (q (q (q (w 0x7b202dc00f004a 0xe3439d8af50336 0x3340078063808e 0x16e3fd883700b6) (w 0x16a011c0230055 0x254018402b8082 0x136c48d403181b6 0x269421f808f0f26)) (q (w 0x263c01886e701ae 0xc62ac80630322 0x640780010fcd 0xac02d80310ff5) (w 0xae41b863f001e 0x20640f6814d0fcd 0x90415788b48063 0x20e2020c1ed0fce))) (q (q (w 0x27c072405b8056 0x5a4104813680c7 0x19e1d580ee80cb 0x102009c0130fce) (w 0x11c009830f057e 0x134c01580630ff6 0x2472009c79300ca 0x4c005402b813e)) (q (w 0x4e2009c83700b6 0x16e04e81ef01e6 0x38a031c19100b1 0x19a40054065822e) (w 0x194a039c02500e3 0x20da03ec2cb0586 0x25c032407380e6 0x40402d80048107)))) (q (q (q (w 0x2af202dc01301fa 0x91418f828d0ade 0x88400c80a300c2 0x1502030c01300e6) (w 0x121400f80bf02e6 0x139423981c10196 0x3fc164401f819a 0x1dc402588050de2)) (q (w 0x11c40c8627053e 0x18400f82a503da 0xc6c00389ed011e 0x4c03982210032) (w 0x16c007803b057e 0x1e4c0078007101e 0x1943f3401f906e 0xee00f80970026))) (q (q (w 0x11e072803100f9 0x1cc009822100ad 0xafc104804700ee 0x11e00f87930076) (w 0x6448e807708e5 0x11c003880f0442 0x1e4c01d8007101e 0x1e0098073003e)) (q (w 0x1cfc1f989a50151 0x31c51540138c56 0x4e00380c70026 0x4c00080e10c55) (w 0xdd2003c007018e 0xba009c2290be2 0x47c07e8101005a 0x7b2008c0250022))))) (q (q (q (q (w 0x2c9200fc7fb0eea 0xb604783051542 0x11cc03a85090ed5 0x641558363051a) (w 0x1c27481790452 0x9441b82bf026e 0xd92017c00f00be 0x2b429d8321051a)) (q (w 0xee003817909d2 0x13f4023c9d70c8d 0x1a34429877b0076 0x39406685bf0322) (w 0x12e26b82668077 0xe3401d81ed1032 0xd441c89c90fde 0x3c4f68011106e))) (q (q (w 0x3e012805f005e 0x3c008c20d1071 0x45c08f8014801f 0xda00ac007065e) (w 0x28c1728015025a 0x13a40bc80190842 0x1c197822100be 0x440078117004a)) (q (w 0x4da008c209001f 0x3c008883702d2 0x56038800e8023 0x111406c836d0ae5) (w 0x66007811501b6 0x2172012c0a1001d 0x25c007864b03e6 0x5400c8025088a)))) (q (q (q (w 0x1bc03d4015801e 0xcbc1228529026a 0x4dc08b8011000e 0x3a008c0150cd2) (w 0x4400540198106 0x20dc00780150032 0x3c0638a94801f 0x27c43c44007800e)) (q (w 0x2564402400f9652 0x34402e401183da 0xb9a00ac12f0212 0x66157858503b6) (w 0x1c164818d039d 0xbe40383df004b 0x130201ac1150605 0x139411f810d05fe))) (q (q (w 0x1da41a4403b80a6 0xb0426d8057909a 0x139411f80cb0136 0x1f9c1c6819b0f26) (w 0x7e42c2800f0076 0x1c410805f03da 0xee02f803a80b7 0xba00cc019000d)) (q (w 0xd243b886f101ee 0x643ff858509b6 0x1c3cb81150f86 0x208402d87eb0076) (w 0x2ec0654019906e 0x17c00c84e5047e 0x2bc11f80ca8033 0x6602f801909e6)))))))) (q (q (q (q (q (q (w 0x2ac074803f0009 0x6422484eb0102 0x13c4315402f800e 0x644c1802e8077) (w 0xbe48780808033 0x260c02f80070892 0x3f4031403f80be 0x1dc437880ff0582)) (q (w 0x1e4c26d80a50c4e 0x7e42b88127106e 0x15ec3f3838f000e 0x14b40f681f9002e) (w 0xfc27280530032 0x7da02dc0070892 0x63c18f829b0476 0x17600385b90b6e))) (q (q (w 0xa8c2338b730a81 0x2cc05e805900ba 0x139402980cb02fe 0x8ac023405d816e) (w 0x1ddc05980590b7e 0x3c431383910ed2 0x11cc30384db0646 0x49c02988370f26)) (q (w 0x112405b80170af6 0x17427e8509000e 0x112402d81ed009e 0x1c01f801909ca) (w 0x33c2168122802f 0x1b9c016829704da 0x24157866703b6 0xdc0cd87fb003e)))) (q (q (q (w 0x7b407d838f0b0a 0x37400386150fce 0x1c00c803f00a6 0xd2c08980148033) (w 0x561978221006e 0x14b40278019106d 0x6c00a4019802e 0x11400c401582f2)) (q (w 0xea00bc839002e 0x5e01f80170092 0x3c2c283b301fd 0xc0f687930fce) (w 0x82418080070c2a 0x5a00cc837002e 0x5a00cc01900ce 0x6600c801f8016))) (q (q (w 0x7b42c284d30081 0x82400380350ff6 0xf44b3402d802e 0x217454d80050672) (w 0x19a4110864b042a 0x14c276809700b2 0x64016832f002e 0x7c00c8045106e)) (q (w 0x124467802e800b 0x1600380050892 0x1fec1c584dd1161 0x143f381ed1032) (w 0x1c02f83010412 0x7f430181f4802f 0x1784305838b0632 0xc7c3f381ed1032))))) (q (q (q (q (w 0xc041048005002e 0x20dc003805f0bae 0x661108024802f 0x7e3e180f7100d) (w 0x3fa012c0170121 0x943f3860b00ae 0x1e4c15285850086 0x960038005002e)) (q (w 0xe2c40282b10095 0x10c41c807902e2 0x198c00288190fce 0x1e22016c01703da) (w 0xbe00387e10c7a 0x4aa011c0050045 0xbc011838d02b2 0x189c3b886f1069e))) (q (q (w 0x7b40fc800f0b0a 0x14016873b0c2a 0x158a011c0070a5a 0xa340c882990172) (w 0x1b4147812f020e 0x42017c0070442 0x1e4c2d5802f0032 0x1dc436886f11032)) (q (w 0x7e400785850c4e 0x5c39d861503da 0xb4011852d000a 0x1692008c0070fce) (w 0x161431387710de2 0x7d200cc0070c2a 0xc4c30182e90bc2 0x7e407f812b0f22)))) (q (q (q (w 0x161431387710de2 0xbe003873b0c2a 0x640a581450025 0xbc40c8793014a) (w 0x8c3f38011071e 0x3c31387710d26 0x18540f681f90b0a 0x1400b802d0e76)) (q (w 0x7b2007c0070a5a 0x1faa007c00f004a 0x4e00b80118016 0xb8c1e084310531) (w 0x2cdc434874f02c2 0x1c9422084d70ece 0x6600385830c2a 0x1a2010c0210641))) (q (q (w 0x6440c4023868a 0x1c0ed80090bc2 0xc0c00281ed0ff6 0xe016852d0006) (w 0xb400780210045 0x76c00c4009802e 0x207419687c30bc2 0x182c002800b000e)) (q (w 0xc00587fe8033 0xc0c0088019002e 0x5c01680030012 0x2bc11f817c8007) (w 0x1431f801509d2 0x213c00f400982f2 0x5401c80290e4a 0x14197801b103a)))))) (q (q (q (q (q (w 0xc64003860b0012 0x24009800b0f86 0xb400780030036 0x2c41e4003802e) (w 0xe00188368013 0x82402a400b80aa 0xc4180400f8006 0x3c00287930016)) (q (w 0x143d9810e8017 0x260c00380030016 0x1408740038006 0xaa4001400b800e) (w 0x2e00180b30016 0x20e2007c3ab1071 0xa008c00300ce 0x1342eb4013808a))) (q (q (w 0x28ac0768838802b 0xc00585d7002a 0xc15e8130802b 0x3d443340178016) (w 0x17d42fc835901f2 0x6741218291052e 0x1dbc1f382030d76 0x1adc37e81930d1e)) (q (w 0xc8c06f86b10d6a 0x1c2c186150066 0x2074403815303da 0x4c41b483ab0f2e) (w 0x340028051003a 0xbd4060821303a2 0x2c00183250442 0x1600a81dd002e)))) (q (q (q (w 0x1441e83ab0261 0x54005800303ba 0x3b441c804d000b 0xc19280050c5a) (w 0x260c0ee40058016 0x3c0984005800a 0xc0058015000a 0x2c3d9804e800b)) (q (w 0xe1c069400d800a 0xc192822105ea 0x4c00680050016 0x1640780038022) (w 0x19d4002400b8ce6 0x3e3388004801b 0x1f3a008c11d0009 0x3c002800d0056))) (q (q (w 0x340358010801b 0x4e0068836801f 0x39c02481211531 0x2cc53440158022) (w 0xe7c40287050ff6 0x3c002883901de 0x56c003801103da 0x3e009800b000a)) (q (w 0x2a6403f809f0249 0x1e4c008800b001e 0x163de80048017 0x1400a8951021d) (w 0x16003800b0022 0x2c002800d0011 0x142c16780a68013 0x18ac31781b90a66))))) (q (w 0x9c12e8015118e 0x2c00880050012 0x21f40004005800e 0x3441b8003000a) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h64 h73 h105 h107 h109 h120
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u43 := (R (R (R Z4143 u56 56) u107 107) u120 120)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2472318 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4049,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z994,Z1606,(R u57 Z2925 57)⟩,⟨(R u7 Z341 7),(R u71 Z1165 71),(R u101 Z1932 101),Z3321⟩,⟨Z615,Z1396,Z2339,Z3596⟩,⟨Z811,Z1512,Z2651,Z3883⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4148,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1021,(R Z1657 u128 128),(R u57 Z3014 57)⟩,⟨Z446,Z1210,Z2048,Z3385⟩,⟨Z702,Z1413,(R u43 Z2389 43),Z3663⟩,⟨Z878,Z1534,Z2689,Z3963⟩⟩,⟨⟨Z184,Z1076,(R u43 Z1773 43),(R u64 Z3161 64)⟩,⟨Z493,Z1309,(R (R u106 Z2169 106) u122 122),Z3469⟩,⟨(R u71 Z751 71),Z1435,(R Z2487 u128 128),Z3762⟩,⟨Z906,Z1553,Z2758,Z3996⟩⟩,⟨⟨Z290,Z1126,Z1860,(R (R Z3262 u123 123) u128 128)⟩,⟨Z572,Z1358,Z2242,Z3545⟩,⟨Z788,(R (R Z1496 u89 89) u125 125),(R (R Z2592 u113 113) u122 122),Z3840⟩,⟨(R Z943 u3 3),Z1581,Z2806,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4067,(R u1 Z37 1),(R u1 Z37 1)⟩,Z998,(R u64 Z1626 64),(R u57 Z2948 57)⟩,⟨(R u71 Z365 71),(R u71 Z1172 71),(R u101 Z1936 101),Z3328⟩,⟨(R (R (R Z650 u69 69) u73 73) u109 109),Z1400,(R u106 Z2366 106),Z3615⟩,⟨(R u65 Z840 65),Z1516,Z2661,Z3942⟩⟩,⟨⟨⟨Z156,(R (R Z4154 u56 56) u120 120),Z156,Z156⟩,Z1028,Z1728,Z3098⟩,⟨Z457,Z1222,(R (R Z2060 u103 103) u120 120),Z3401⟩,⟨(R u7 Z716 7),Z1423,(R (R (R Z2430 u103 103) u107 107) u109 109),Z3689⟩,⟨Z882,Z1538,(R Z2696 u120 120),Z3974⟩⟩,⟨⟨(R Z188 u67 67),Z1098,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),Z3204⟩,⟨(R u43 Z500 43),Z1313,(R u43 (R Z2194 u41 41) 43),Z3508⟩,⟨Z762,Z1439,(R u57 Z2503 57),Z3778⟩,⟨Z910,Z1557,Z2784,Z4000⟩⟩,⟨⟨(R Z296 u69 69),(R u7 Z1135 7),Z1868,(R u64 Z3270 64)⟩,⟨Z593,Z1366,(R u106 Z2262 106),Z3564⟩,⟨Z795,Z1500,Z2616,Z3859⟩,⟨Z948,Z1585,Z2843,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4076,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1005,Z1635,(R u57 Z2955 57)⟩,⟨(R u71 Z370 71),Z1183,(R u101 Z1940 101),Z3337⟩,⟨Z678,Z1405,Z2371,Z3633⟩,⟨Z864,Z1520,Z2675,Z3948⟩⟩,⟨⟨⟨Z160,Z4159,Z160,Z160⟩,Z1054,(R u106 Z1749 106),(R (R Z3102 u122 122) u123 123)⟩,⟨Z480,(R u57 Z1242 57),(R u106 (R u105 Z2147 105) 106),Z3432⟩,⟨(R u71 Z736 71),Z1427,Z2465,Z3719⟩,⟨Z894,Z1542,(R u37 Z2712 37),Z3979⟩⟩,⟨⟨(R Z192 u67 67),Z1106,Z1839,(R (R Z3208 u125 125) u128 128)⟩,⟨Z525,Z1331,(R u43 Z2228 43),Z3515⟩,⟨Z770,Z1445,Z2564,Z3786⟩,⟨Z917,Z1564,Z2797,Z4011⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1143 7),(R u101 Z1892 101),(R u64 Z3277 64)⟩,⟨Z598,(R Z1388 u89 89),Z2266,Z3570⟩,⟨Z799,Z1504,Z2630,Z3864⟩,⟨Z961,Z1590,(R (R Z2856 u103 103) u120 120),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R Z4110 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1017,Z1653,(R u57 Z3003 57)⟩,⟨(R Z410 u41 41),Z1199,Z2022,Z3353⟩,⟨Z685,Z1409,Z2375,Z3652⟩,⟨Z869,Z1530,Z2682,Z3959⟩⟩,⟨⟨⟨Z179,(R (R Z4163 u56 56) u120 120),Z179,Z179⟩,Z1062,(R u106 Z1756 106),(R u57 Z3112 57)⟩,⟨(R u106 Z484 106),(R u57 Z1250 57),(R u106 Z2154 106),Z3439⟩,⟨(R u71 Z745 71),Z1431,Z2483,Z3735⟩,⟨Z901,Z1546,(R u101 Z2736 101),Z3984⟩⟩,⟨⟨(R Z269 u5 5),Z1121,Z1844,Z3257⟩,⟨Z546,(R (R Z1338 u89 89) u122 122),(R u43 Z2232 43),Z3528⟩,⟨Z776,Z1472,Z2580,Z3823⟩,⟨Z924,Z1572,(R Z2801 u120 120),Z4016⟩⟩,⟨⟨(R u7 Z335 7),(R u7 Z1149 7),(R u37 Z1910 37),(R u64 (R Z3288 u56 56) 64)⟩,⟨Z605,(R Z1392 u123 123),(R u37 Z2285 37),Z3578⟩,⟨Z803,Z1508,(R (R Z2646 u113 113) u123 123),Z3875⟩,⟨Z970,Z1595,(R u57 Z2918 57),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4050,(R u65 Z22 65),(R u65 Z22 65)⟩,Z995,Z1608,(R u57 Z2927 57)⟩,⟨(R u7 Z342 7),(R u71 Z1167 71),(R u101 Z1933 101),Z3322⟩,⟨(R Z621 u5 5),Z1397,Z2344,Z3610⟩,⟨(R u1 Z817 1),Z1513,Z2655,Z3889⟩⟩,⟨⟨⟨Z87,(R (R Z4149 u56 56) u120 120),Z87,Z87⟩,Z1022,(R Z1658 u128 128),(R u57 (R u43 Z3015 43) 57)⟩,⟨Z451,Z1213,Z2052,Z3386⟩,⟨Z703,Z1414,(R u43 Z2395 43),Z3665⟩,⟨Z879,Z1535,Z2693,Z3964⟩⟩,⟨⟨Z185,Z1077,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u64 Z3172 64)⟩,⟨Z496,Z1310,(R u43 Z2179 43),Z3477⟩,⟨Z754,Z1436,(R u57 Z2490 57),Z3763⟩,⟨Z907,Z1554,Z2760,Z3997⟩⟩,⟨⟨Z292,Z1127,Z1863,(R u64 Z3265 64)⟩,⟨Z577,Z1363,Z2243,Z3546⟩,⟨Z790,(R Z1497 u125 125),Z2594,Z3841⟩,⟨Z944,Z1582,Z2817,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4072,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1000,Z1627,(R u57 Z2950 57)⟩,⟨(R u71 Z366 71),(R u71 Z1174 71),(R u101 Z1937 101),Z3333⟩,⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z1402,(R u106 Z2367 106),Z3616⟩,⟨(R u65 Z843 65),Z1517,Z2662,Z3943⟩⟩,⟨⟨⟨Z157,Z4156,Z157,Z157⟩,Z1032,Z1731,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨(R Z462 u42 42),Z1225,(R (R Z2061 u103 103) u120 120),Z3408⟩,⟨(R u7 Z722 7),Z1424,(R (R (R Z2434 u103 103) u107 107) u109 109),Z3690⟩,⟨Z884,Z1539,(R Z2698 u120 120),Z3975⟩⟩,⟨⟨(R Z189 u67 67),Z1102,Z1818,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u43 Z503 43),Z1314,(R u43 Z2195 43),Z3509⟩,⟨Z764,Z1440,Z2541,Z3780⟩,⟨Z912,Z1558,Z2786,Z4001⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1137 7),Z1870,(R u64 Z3271 64)⟩,⟨Z594,Z1372,(R u106 Z2263 106),Z3566⟩,⟨Z796,Z1501,Z2618,Z3861⟩,⟨Z950,Z1586,Z2847,Z4032⟩⟩⟩,⟨⟨⟨⟨Z61,Z4077,Z61,Z61⟩,Z1011,Z1638,(R u57 Z3000 57)⟩,⟨Z386,Z1187,(R u101 Z1941 101),Z3339⟩,⟨Z679,Z1406,(R u106 Z2372 106),Z3635⟩,⟨Z865,Z1527,Z2676,(R (R Z3956 u56 56) u120 120)⟩⟩,⟨⟨⟨Z161,Z4160,Z161,Z161⟩,Z1056,(R u106 Z1752 106),(R (R Z3103 u123 123) u128 128)⟩,⟨(R u106 Z481 106),(R u57 Z1244 57),(R u106 (R u105 Z2148 105) 106),Z3433⟩,⟨(R u71 Z739 71),Z1428,Z2468,Z3721⟩,⟨Z895,Z1543,(R u37 Z2714 37),Z3980⟩⟩,⟨⟨Z261,Z1107,Z1841,(R (R Z3209 u122 122) u125 125)⟩,⟨(R (R (R Z541 u67 67) u73 73) u107 107),(R Z1335 u89 89),(R u43 Z2229 43),Z3519⟩,⟨Z771,Z1447,Z2565,Z3789⟩,⟨Z919,Z1565,Z2798,Z4012⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1145 7),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u109 109),(R u64 Z3280 64)⟩,⟨Z599,(R (R Z1389 u89 89) u123 123),Z2267,Z3572⟩,⟨Z800,Z1505,(R (R Z2641 u113 113) u123 123),Z3866⟩,⟨(R Z964 u67 67),Z1591,(R u57 Z2914 57),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4111,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1018,(R Z1654 u128 128),(R u57 (R u43 Z3011 43) 57)⟩,⟨Z440,(R Z1205 u56 56),Z2029,Z3372⟩,⟨Z690,Z1410,Z2382,Z3656⟩,⟨Z875,Z1531,Z2683,Z3960⟩⟩,⟨⟨⟨Z181,(R (R Z4164 u56 56) u120 120),Z181,Z181⟩,(R Z1070 u69 69),(R u106 Z1758 106),(R u57 Z3118 57)⟩,⟨(R u106 Z485 106),(R u57 Z1251 57),(R u106 Z2156 106),Z3445⟩,⟨(R u71 Z746 71),Z1432,(R Z2484 u128 128),Z3756⟩,⟨Z903,Z1547,(R u101 Z2742 101),Z3992⟩⟩,⟨⟨Z284,Z1122,Z1850,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z569,(R (R Z1339 u89 89) u122 122),(R u43 Z2233 43),Z3530⟩,⟨Z777,Z1475,(R (R Z2588 u113 113) u122 122),Z3824⟩,⟨Z926,Z1577,(R Z2802 u120 120),Z4017⟩⟩,⟨⟨(R u7 Z337 7),(R u71 Z1158 71),(R u37 Z1911 37),Z3317⟩,⟨Z606,(R (R Z1393 u89 89) u123 123),(R Z2299 u41 41),Z3579⟩,⟨Z804,Z1509,Z2647,Z3876⟩,⟨Z976,Z1597,(R u57 Z2920 57),(R (R Z4046 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R Z4061 u56 56) u120 120),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,Z996,(R u64 Z1615 64),(R u57 (R Z2929 u41 41) 57)⟩,⟨(R u71 Z361 71),(R u71 Z1169 71),(R u101 Z1934 101),Z3325⟩,⟨Z628,Z1398,Z2345,Z3613⟩,⟨(R u1 Z823 1),Z1514,Z2656,Z3892⟩⟩,⟨⟨⟨Z141,Z4151,Z141,Z141⟩,Z1023,Z1712,Z3052⟩,⟨Z452,Z1219,Z2055,Z3388⟩,⟨Z704,Z1421,(R Z2406 u39 39),Z3668⟩,⟨Z880,Z1536,(R Z2694 u120 120),Z3965⟩⟩,⟨⟨Z186,Z1080,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R u64 Z3173 64)⟩,⟨(R u43 Z497 43),Z1311,(R u43 (R Z2191 u41 41) 43),Z3501⟩,⟨Z758,Z1437,(R u57 Z2493 57),Z3775⟩,⟨Z908,Z1555,Z2771,Z3998⟩⟩,⟨⟨Z293,Z1128,Z1865,(R u64 Z3267 64)⟩,⟨Z583,Z1364,(R u106 Z2260 106),Z3550⟩,⟨Z791,(R (R Z1498 u89 89) u125 125),Z2604,Z3854⟩,⟨Z945,Z1583,Z2824,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4073,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1001,Z1633,(R u57 Z2951 57)⟩,⟨(R u71 Z367 71),(R u71 Z1175 71),(R u101 Z1938 101),Z3334⟩,⟨Z652,Z1403,(R u106 Z2368 106),Z3620⟩,⟨(R u65 Z849 65),Z1518,Z2663,Z3944⟩⟩,⟨⟨⟨Z158,Z4157,Z158,Z158⟩,(R Z1046 u5 5),(R (R Z1734 u33 33) u42 42),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨Z478,(R Z1231 u120 120),(R u106 (R u105 Z2144 105) 106),Z3410⟩,⟨Z728,Z1425,Z2435,Z3716⟩,⟨Z891,Z1540,(R Z2699 u120 120),(R (R Z3976 u56 56) u120 120)⟩⟩,⟨⟨(R Z190 u67 67),Z1103,Z1827,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u43 Z509 43),Z1325,(R u43 (R Z2196 u41 41) 43),Z3510⟩,⟨Z765,Z1441,Z2562,Z3783⟩,⟨Z914,Z1559,Z2788,Z4002⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u7 Z1139 7),(R u37 Z1885 37),(R u64 Z3274 64)⟩,⟨Z595,Z1373,(R u106 Z2264 106),Z3568⟩,⟨Z797,Z1502,Z2619,Z3862⟩,⟨Z952,Z1588,Z2850,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4078,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1014,Z1644,(R u57 Z3001 57)⟩,⟨(R u1 Z392 1),Z1193,Z1957,Z3341⟩,⟨Z682,Z1407,(R u106 Z2373 106),Z3641⟩,⟨Z866,Z1528,Z2677,Z3957⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4161,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1058,(R u106 Z1753 106),(R (R Z3104 u122 122) u128 128)⟩,⟨(R u106 Z482 106),(R u57 Z1245 57),(R u106 (R u105 Z2150 105) 106),Z3436⟩,⟨(R u71 Z740 71),Z1429,Z2474,Z3722⟩,⟨Z897,Z1544,(R u37 Z2716 37),Z3981⟩⟩,⟨⟨Z264,Z1109,Z1842,Z3211⟩,⟨(R (R (R Z543 u67 67) u73 73) u107 107),(R (R Z1336 u89 89) u122 122),(R u43 Z2230 43),Z3521⟩,⟨Z774,Z1469,Z2567,Z3791⟩,⟨Z921,Z1566,Z2799,(R (R Z4013 u56 56) u120 120)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1146 7),Z1905,(R u64 Z3283 64)⟩,⟨Z602,(R (R Z1390 u89 89) u123 123),Z2268,Z3574⟩,⟨Z801,Z1506,(R (R Z2642 u113 113) u123 123),Z3868⟩,⟨(R Z966 u67 67),Z1592,(R u57 Z2915 57),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4112,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1019,(R Z1655 u128 128),(R u57 Z3012 57)⟩,⟨Z441,(R Z1206 u56 56),(R (R Z2034 u39 39) u56 56),Z3382⟩,⟨Z700,Z1411,(R u43 Z2383 43),Z3658⟩,⟨Z876,Z1532,Z2687,Z3961⟩⟩,⟨⟨⟨Z182,Z4165,Z182,Z182⟩,(R Z1072 u69 69),(R Z1761 u97 97),(R u57 Z3124 57)⟩,⟨(R u106 Z486 106),(R u57 Z1253 57),(R u106 Z2158 106),Z3456⟩,⟨(R u71 Z748 71),Z1433,(R Z2485 u128 128),Z3757⟩,⟨Z904,Z1550,(R (R Z2748 u113 113) u125 125),Z3993⟩⟩,⟨⟨Z285,Z1123,Z1856,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z570,Z1341,Z2240,Z3531⟩,⟨Z782,Z1487,(R (R Z2589 u113 113) u122 122),Z3830⟩,⟨Z932,Z1579,(R Z2803 u120 120),Z4018⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1161 71),(R u37 Z1912 37),Z3318⟩,⟨Z609,Z1394,Z2329,Z3589⟩,⟨Z805,Z1510,Z2649,Z3877⟩,⟨Z977,Z1598,(R u57 Z2922 57),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4063,(R u1 Z36 1),(R u1 Z36 1)⟩,Z997,(R u64 Z1616 64),(R u57 Z2947 57)⟩,⟨(R u71 Z364 71),(R u71 Z1171 71),(R u101 Z1935 101),Z3327⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z1399,Z2349,Z3614⟩,⟨Z833,Z1515,Z2657,Z3940⟩⟩,⟨⟨⟨Z155,Z4152,Z155,Z155⟩,Z1025,Z1724,Z3076⟩,⟨Z454,Z1220,(R (R Z2058 u103 103) u120 120),Z3390⟩,⟨(R u7 Z710 7),Z1422,Z2418,Z3670⟩,⟨Z881,Z1537,(R Z2695 u120 120),Z3973⟩⟩,⟨⟨Z187,Z1091,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3183⟩,⟨Z499,Z1312,(R u43 (R Z2193 u41 41) 43),Z3506⟩,⟨Z759,Z1438,(R u57 Z2497 57),Z3776⟩,⟨Z909,Z1556,Z2772,Z3999⟩⟩,⟨⟨(R Z294 u69 69),(R u7 Z1132 7),Z1866,(R u64 Z3268 64)⟩,⟨Z584,Z1365,(R u106 Z2261 106),Z3563⟩,⟨Z794,(R (R Z1499 u89 89) u125 125),Z2615,Z3858⟩,⟨Z947,Z1584,(R (R Z2830 u39 39) u56 56),(R (R Z4030 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4075 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1003,Z1634,(R u57 Z2953 57)⟩,⟨(R u71 Z368 71),Z1182,(R u101 Z1939 101),Z3335⟩,⟨Z675,Z1404,Z2369,Z3632⟩,⟨(R (R Z859 u89 89) u113 113),Z1519,Z2667,Z3945⟩⟩,⟨⟨⟨Z159,(R (R Z4158 u56 56) u120 120),Z159,Z159⟩,Z1051,(R (R Z1737 u33 33) u42 42),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R u106 Z479 106),(R u57 Z1239 57),(R u106 (R u105 Z2145 105) 106),Z3412⟩,⟨(R u71 Z733 71),Z1426,Z2457,Z3718⟩,⟨Z892,Z1541,Z2700,Z3978⟩⟩,⟨⟨(R Z191 u67 67),Z1105,Z1828,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R u43 Z512 43),Z1326,Z2223,Z3512⟩,⟨Z769,Z1444,Z2563,Z3784⟩,⟨Z916,Z1560,Z2796,Z4005⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1141 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u64 Z3276 64)⟩,⟨Z597,Z1384,(R u106 Z2265 106),Z3569⟩,⟨Z798,Z1503,Z2627,Z3863⟩,⟨Z958,Z1589,(R (R Z2855 u103 103) u120 120),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4107,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1015,Z1646,(R u57 (R u43 Z3002 43) 57)⟩,⟨(R u1 Z398 1),Z1194,Z2011,Z3352⟩,⟨Z684,Z1408,(R u106 Z2374 106),Z3651⟩,⟨Z868,Z1529,Z2681,Z3958⟩⟩,⟨⟨⟨(R Z163 u3 3),(R (R Z4162 u56 56) u120 120),(R Z163 u3 3),(R Z163 u3 3)⟩,Z1060,(R u106 Z1755 106),(R u57 Z3106 57)⟩,⟨Z483,(R u57 Z1248 57),(R u106 (R u105 Z2152 105) 106),Z3437⟩,⟨(R u71 Z742 71),Z1430,(R Z2482 u128 128),Z3724⟩,⟨Z899,Z1545,(R u101 Z2729 101),Z3982⟩⟩,⟨⟨Z267,Z1110,Z1843,Z3237⟩,⟨(R (R (R Z545 u67 67) u73 73) u107 107),(R (R Z1337 u89 89) u122 122),(R u43 Z2231 43),Z3524⟩,⟨Z775,Z1470,Z2579,Z3792⟩,⟨Z922,Z1568,(R Z2800 u120 120),Z4015⟩⟩,⟨⟨Z334,(R u7 Z1148 7),(R u37 Z1906 37),(R u64 (R Z3285 u56 56) 64)⟩,⟨Z603,(R (R Z1391 u89 89) u123 123),Z2269,Z3577⟩,⟨Z802,Z1507,(R (R Z2644 u113 113) u123 123),Z3874⟩,⟨(R Z968 u67 67),Z1594,(R u57 Z2916 57),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4113,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1020,(R Z1656 u128 128),(R u57 (R u43 Z3013 43) 57)⟩,⟨Z443,Z1209,(R (R Z2035 u39 39) u56 56),Z3384⟩,⟨Z701,Z1412,(R u43 Z2388 43),Z3661⟩,⟨Z877,Z1533,Z2688,Z3962⟩⟩,⟨⟨⟨Z183,Z4167,Z183,Z183⟩,(R Z1073 u69 69),Z1765,Z3158⟩,⟨(R Z487 u73 73),Z1288,(R u106 Z2161 106),Z3463⟩,⟨(R u71 Z749 71),Z1434,(R Z2486 u128 128),Z3758⟩,⟨Z905,Z1551,Z2753,(R (R Z3995 u56 56) u120 120)⟩⟩,⟨⟨Z287,Z1125,Z1857,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z571,Z1355,Z2241,Z3534⟩,⟨Z787,(R (R Z1495 u89 89) u125 125),(R (R Z2591 u113 113) u122 122),Z3833⟩,⟨Z935,Z1580,(R Z2805 u120 120),Z4019⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z1163 71),(R u37 Z1915 37),Z3319⟩,⟨Z611,Z1395,Z2333,Z3591⟩,⟨Z806,Z1511,Z2650,Z3881⟩,⟨Z992,Z1604,(R u57 Z2923 57),Z4048⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
