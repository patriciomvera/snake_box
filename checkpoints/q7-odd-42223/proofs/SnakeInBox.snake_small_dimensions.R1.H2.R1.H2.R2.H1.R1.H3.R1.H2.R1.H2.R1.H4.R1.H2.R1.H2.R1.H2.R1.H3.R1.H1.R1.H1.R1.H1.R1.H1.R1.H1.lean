import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2076657 : Store4 := (node (node (node (node (node (lf 286725) (lf 1400875) (lf 712787) (lf 3408183)) (node (lf 14026940553) (lf 97318390276241) (lf 1826911) (lf 3359091)) (node (lf 102815008792731) (lf 104466155389082) (lf 130857723322538) (lf 102815008792731)) (node (lf 106113677861009) (lf 869298094524989600) (lf 1711438235333001276) (lf 106113677861009))) (node (node (lf 10000375941) (lf 97318390292645) (lf 119311441649815) (lf 3227973)) (node (lf 1946361877) (lf 3959873587) (lf 106390194929471084095537184) (lf 100065759117336)) (node (lf 8117414157133615890572) (lf 106115557187757) (lf 16175194347) (lf 8117414157133615890572)) (node (lf 3020202019) (lf 1646665) (lf 3227907) (lf 3020202019))) (node (node (lf 92919001391241) (lf 4228243495) (lf 123709622509769) (lf 3539285)) (node (lf 47830433718291) (lf 855785096552431766) (lf 108203214755541699262988326) (lf 105564659515436)) (node (lf 12819095703) (lf 106115691405471) (lf 1085498367919587536) (lf 12819095703)) (node (lf 56628540203047) (lf 1925325) (lf 3293455) (lf 56628540203047))) (node (node (lf 385041) (lf 62126769446959) (lf 6510321755) (lf 3539297)) (node (lf 84628054252200188107210772) (lf 106115288719513) (lf 16175145191) (lf 117661166649416)) (node (lf 53330676293649) (lf 35738356228129) (lf 7986798679) (lf 53330676293649)) (node (lf 89462576903014139050622984) (lf 8707854109071898083468) (lf 3408169) (lf 89462576903014139050622984)))) (node (node (node (lf 1335443) (lf 10994736881380318601250) (lf 6241804309) (lf 3522871)) (node (lf 7674638256168252833928) (lf 132503030833297) (lf 1576312102422495262) (lf 3449251)) (node (lf 981871590655615122) (lf 4094124077) (lf 7584194637) (lf 981871590655615122)) (node (lf 8264866511433774596240) (lf 1459208065542299652) (lf 16040845503) (lf 8264866511433774596240))) (node (node (lf 13221798021) (lf 130304812884133) (lf 118761685827734) (lf 3424585)) (node (lf 204821) (lf 1387141674337452068) (lf 123710025179297) (lf 1245208)) (node (lf 4228128799) (lf 103916332482716) (lf 16040943791) (lf 4228128799)) (node (lf 10773096719422698307588) (lf 119310502125765) (lf 3449251) (lf 10773096719422698307588))) (node (node (lf 756688309946753156) (lf 12819243183) (lf 15101272265) (lf 3490135)) (node (lf 10256632915856673923090) (lf 104465886920854) (lf 131407277777063) (lf 109963377180726)) (node (lf 35736342749213) (lf 12953575607) (lf 1085497268139327664) (lf 35736342749213)) (node (lf 100617059377319) (lf 6241755205) (lf 3408153) (lf 100617059377319))) (node (node (lf 1433759) (lf 62126769446957) (lf 794717) (lf 3457383)) (node (lf 119307280507029) (lf 12416639129) (lf 16175145161) (lf 126458199326806)) (node (lf 88521357631641) (lf 70922862469153) (lf 1908953) (lf 88521357631641)) (node (lf 89464347826477860678565896) (lf 62128917192721) (lf 3195179) (lf 89464347826477860678565896)))) (node (node (node (lf 2483101701) (lf 129205167038635) (lf 1531274456344330260) (lf 3350935)) (node (lf 10403094675) (lf 132504104607889) (lf 15101321375) (lf 3391869)) (node (lf 121506572230797) (lf 4362575901) (lf 13429734148749316948012) (lf 121506572230797)) (node (lf 6644080675) (lf 1630279) (lf 15973728446) (lf 6644080675))) (node (node (lf 22541666230281) (lf 8707709974640019669132) (lf 5973401673) (lf 3260747)) (node (lf 86321931657363) (lf 1387141674337337364) (lf 1013431976446263456) (lf 1277980)) (node (lf 6375596055) (lf 35738356244511) (lf 70926084186161) (lf 6375596055)) (node (lf 92370051022980) (lf 8560262142083443769540) (lf 3178761) (lf 92370051022980))) (node (node (lf 42334217805837) (lf 16040452267) (lf 1008925627905540248) (lf 3277151)) (node (lf 118209782161559) (lf 3825655833) (lf 130857454854310) (lf 126456051843126)) (node (lf 53330676293663) (lf 105015911309471) (lf 974899) (lf 53330676293663)) (node (lf 127005875364007) (lf 14832771277) (lf 3195163) (lf 127005875364007))) (node (node (lf 2214731785) (lf 91882494582086001678942224) (lf 761933) (lf 3309933)) (node (lf 119307280507017) (lf 12416524441) (lf 1080992019110232232) (lf 131956428636256)) (node (lf 123705863954585) (lf 96718788228420168508112928) (lf 15571026104) (lf 123705863954585)) (node (lf 128104984289447) (lf 132506252353741) (lf 3178801) (lf 128104984289447)))) (node (node (node (lf 4630814725) (lf 90671650296583557193433100) (lf 103367511432038939215151126) (lf 3506497)) (node (lf 1677893651) (lf 450611) (lf 1008928926708973726) (lf 3506557)) (node (lf 8117288054694580748428) (lf 4362575901) (lf 130307833036972) (lf 8117288054694580748428)) (node (lf 11476983971) (lf 127008023060679) (lf 70926084087873) (lf 11476983971))) (node (node (lf 84122371432581) (lf 3288719399) (lf 6510288969) (lf 3375445)) (node (lf 85771907383428) (lf 93696104730989123407855638) (lf 1594332549051342882) (lf 105564391079976)) (node (lf 14966595743) (lf 34638576148511) (lf 111225898279994892218925104) (lf 14966595743)) (node (lf 30239321546787) (lf 8560262142083443769480) (lf 3162383) (lf 30239321546787))) (node (node (lf 112710479126669) (lf 1450033) (lf 14967087323) (lf 3408225)) (node (lf 963857191877664914) (lf 4362543129) (lf 62129454243913) (lf 117660629778496)) (node (lf 35736342732817) (lf 12819292335) (lf 811091) (lf 35736342732817)) (node (lf 1035927981531652258) (lf 15906480325) (lf 3178785) (lf 1035927981531652258))) (node (node (lf 11879456909) (lf 106114751783081) (lf 123160135155916) (lf 3441009)) (node (lf 7969822186296669536392) (lf 855787295844155546) (lf 7181459499) (lf 7969822186296669536392)) (node (lf 123705863938201) (lf 869299194305118384) (lf 8255283293) (lf 123705863938201)) (node (lf 8560081976655523119240) (lf 123709085524113) (lf 3473717) (lf 8560081976655523119240))))) (node (node (node (node (lf 141839281831940) (lf 32438747504683) (lf 745555) (lf 3424567)) (node (lf 11879587985) (lf 132503030833321) (lf 53332690034775) (lf 3424627)) (node (lf 102814874558611) (lf 1548349) (lf 1941613) (lf 102814874558611)) (node (lf 123705863905425) (lf 1613893) (lf 14020102023849020457020) (lf 123705863905425))) (node (node (lf 13221601413) (lf 103915728511147) (lf 122609976533143) (lf 3162439)) (node (lf 1946361877) (lf 4094107685) (lf 106390194929471083827036192) (lf 105563317338136)) (node (lf 1302559) (lf 106115557187741) (lf 16175194343) (lf 1302559)) (node (lf 3020234789) (lf 40136939708425) (lf 3252619) (lf 3020234789))) (node (node (lf 110511187435657) (lf 7449468967) (lf 15101272279) (lf 3359063)) (node (lf 30238650343447) (lf 104465954168998) (lf 108203214782563847118569510) (lf 1409068)) (node (lf 14966579351) (lf 12953575611) (lf 1085498367919587504) (lf 14966579351)) (node (lf 10847144907794660253730) (lf 1925339) (lf 3326223) (lf 10847144907794660253730))) (node (node (lf 148437157003280) (lf 35737416605737) (lf 6510321755) (lf 3228003)) (node (lf 84628054252196339615170568) (lf 12953526455) (lf 132506789404873) (lf 1638472)) (node (lf 87045020344130017658339344) (lf 35738356162593) (lf 7986798647) (lf 87045020344130017658339344)) (node (lf 89464347826477860678582308) (lf 1712209) (lf 3424553) (lf 89464347826477860678582308)))) (node (node (node (lf 10872832132) (lf 102816082665643) (lf 1531274456747098180) (lf 3359035)) (node (lf 1543675923) (lf 106114751733905) (lf 15101321435) (lf 3187075)) (node (lf 981886983952621714) (lf 499771) (lf 7584194605) (lf 981886983952621714)) (node (lf 2617548835) (lf 13691846853) (lf 1949918) (lf 2617548835))) (node (node (lf 7231862348606289805445) (lf 6936768500368374268044) (lf 122060220711062) (lf 3162443)) (node (lf 1946329093) (lf 1387141674337452052) (lf 1013431976714764496) (lf 100066027552796)) (node (lf 6375612447) (lf 1564735) (lf 16040911023) (lf 6375612447)) (node (lf 95119098552483) (lf 119311039013063) (lf 3482023) (lf 95119098552483))) (node (node (lf 900812294115631236) (lf 16040468655) (lf 123709622395033) (lf 3539287)) (node (lf 100615582834835) (lf 1515577) (lf 128108608413863) (lf 117659958689846)) (node (lf 53328528793629) (lf 12953575599) (lf 1007735) (lf 53328528793629)) (node (lf 127005338443943) (lf 7315497029) (lf 3424537) (lf 127005338443943))) (node (node (lf 11678236816) (lf 35737416572945) (lf 6510321693) (lf 3506535)) (node (lf 101715631349911) (lf 106115288604825) (lf 16175145129) (lf 131955757547606)) (node (lf 106113677910173) (lf 96716463925156082222497824) (lf 1908921) (lf 106113677910173)) (node (lf 101716168335525) (lf 12396644407632368042000) (lf 3244331) (lf 101716168335525)))) (node (node (node (lf 4630585349) (lf 1053937981860438178) (lf 1531274456746983444) (lf 3375425)) (node (lf 10403111059) (lf 7084346957107568115856) (lf 14967070935) (lf 3416479)) (node (lf 103914386137229) (lf 532541) (lf 132507057873069) (lf 103914386137229)) (node (lf 6644129827) (lf 56630687899719) (lf 8657969249) (lf 6644129827))) (node (node (lf 40134926016521) (lf 8707709976289488437388) (lf 5973401625) (lf 3293515)) (node (lf 86321931657349) (lf 1499191) (lf 1013430876934635680) (lf 131951865233436)) (node (lf 6375858207) (lf 35738356211759) (lf 111225898279995991999184944) (lf 6375858207)) (node (lf 94569074278532) (lf 7969930299079227113608) (lf 3178765) (lf 94569074278532))) (node (node (lf 9887797112474236461060) (lf 12819226791) (lf 1794139) (lf 3318163)) (node (lf 118209782145171) (lf 35737953558569) (lf 127558852591782) (lf 131953610063926)) (node (lf 18143888220177) (lf 12819325111) (lf 1007715) (lf 18143888220177)) (node (lf 819750800968704162) (lf 15906513101) (lf 3244315) (lf 819750800968704162))) (node (node (lf 5436088337) (lf 97318524526761) (lf 761885) (lf 3285391)) (node (lf 6789122479188201341064) (lf 864792845495894168) (lf 7315742819) (lf 1884262)) (node (lf 123708011454623) (lf 106115691421881) (lf 1007723) (lf 123708011454623)) (node (lf 128104984289417) (lf 123709085556881) (lf 3375413) (lf 128104984289417)))) (node (node (node (lf 10000343173) (lf 90673421238059478307651620) (lf 103367511405016791359471638) (lf 3522881)) (node (lf 1677893651) (lf 483379) (lf 1843297) (lf 3539325)) (node (lf 8117414157133615939732) (lf 4094009373) (lf 1957999) (lf 8117414157133615939732)) (node (lf 93469629776035) (lf 14362935495) (lf 3162371) (lf 93469629776035))) (node (node (lf 92918464454789) (lf 4228259887) (lf 6510288921) (lf 3391829)) (node (lf 85772108734596) (lf 93696104703966975552176150) (lf 1892455) (lf 117659019165736)) (node (lf 10671579287) (lf 11732412989545260630046) (lf 132507192107241) (lf 10671579287)) (node (lf 30239724216359) (lf 8560262142083443753096) (lf 3211535) (lf 30239724216359))) (node (node (lf 112711552868493) (lf 35737416622125) (lf 14967070875) (lf 3440993)) (node (lf 963870386419851410) (lf 3825541145) (lf 62129454243881) (lf 123158187999296)) (node (lf 53330676293661) (lf 12819292319) (lf 811059) (lf 53330676293661)) (node (lf 1384489) (lf 13758931085) (lf 3178789) (lf 1384489))) (node (node (lf 14026940557) (lf 132503030849705) (lf 123160135155868) (lf 3457393)) (node (lf 7969822190145161576584) (lf 104466222637226) (lf 109412288176133265261609002) (lf 7969822190145161576584)) (node (lf 106113677893777) (lf 869299194305118368) (lf 8657936477) (lf 106113677893777)) (node (lf 8560118005452542083208) (lf 132505178546321) (lf 3506485) (lf 8560118005452542083208))))) (node (node (node (node (lf 1204357) (lf 32438747488291) (lf 679955) (lf 3473719)) (node (lf 14027071633) (lf 106114751766673) (lf 53332690001951) (lf 3228023)) (node (lf 120409073885339) (lf 4362575931) (lf 7584194667) (lf 120409073885339)) (node (lf 123708011454617) (lf 5167980613) (lf 1711434935858593852) (lf 123708011454617))) (node (node (lf 11074183301) (lf 103915460059301) (lf 122060287959238) (lf 3342663)) (node (lf 1677893637) (lf 3825508373) (lf 106390194929469984315408416) (lf 117657945423896)) (node (lf 2214846491) (lf 103916399599773) (lf 16175194287) (lf 2214846491)) (node (lf 2751766533) (lf 57729796874309) (lf 3285391) (lf 2751766533))) (node (node (lf 110512261177481) (lf 7449600047) (lf 14564384969) (lf 3408215)) (node (lf 47832447000599) (lf 104465954168982) (lf 108203214782563297027211302) (lf 102266795671606)) (node (lf 14966841503) (lf 106115691372719) (lf 1085498367919390896) (lf 14966841503)) (node (lf 100616656707747) (lf 15705260236) (lf 3211543) (lf 100616656707747))) (node (node (lf 1302673) (lf 62125695672361) (lf 761947) (lf 3359079)) (node (lf 84628054252200188107210760) (lf 101717107875993) (lf 15638257865) (lf 123159664394326)) (node (lf 87046200935750735069642768) (lf 70922862583841) (lf 7986667575) (lf 87046200935750735069642768)) (node (lf 89464347826474012186542088) (lf 62128917192781) (lf 3457321) (lf 89464347826474012186542088)))) (node (node (node (lf 872488965) (lf 129204361732267) (lf 1531274456747098132) (lf 3440955)) (node (lf 1812127763) (lf 132504104607913) (lf 15101321431) (lf 3219847)) (node (lf 1286173) (lf 4094124061) (lf 62129722466349) (lf 1286173)) (node (lf 2885984291) (lf 13423386756) (lf 1949886) (lf 2885984291))) (node (node (lf 1122313) (lf 8707655931444491223180) (lf 1777753) (lf 3195211)) (node (lf 237589) (lf 1387139474911428628) (lf 1013431976714764448) (lf 105563585773596)) (node (lf 2080595991) (lf 35738356244535) (lf 1080995317913796782) (lf 2080595991)) (node (lf 95119098552453) (lf 128107132035271) (lf 3514795) (lf 95119098552453))) (node (node (lf 1155085) (lf 11745452199) (lf 15101272217) (lf 3211615)) (node (lf 118207768879251) (lf 4362543159) (lf 131407143297191) (lf 123157516910646)) (node (lf 35736342749209) (lf 12953575583) (lf 974947) (lf 35736342749209)) (node (lf 127005875314855) (lf 7315496973) (lf 3490073) (lf 127005875314855))) (node (node (lf 1187857) (lf 62126769446953) (lf 6510321741) (lf 3539303)) (node (lf 119307817394327) (lf 12953526441) (lf 132506789159081) (lf 1835104)) (node (lf 123705863954589) (lf 96718788228421268288241712) (lf 1777849) (lf 123705863954589)) (node (lf 128104447402149) (lf 123709085556937) (lf 3457325) (lf 128104447402149)))) (node (node (node (lf 2483134469) (lf 1053944579064422562) (lf 1761367) (lf 3408193)) (node (lf 84672462880915) (lf 8855234388183685070992) (lf 14967070879) (lf 3441021)) (node (lf 121508719730837) (lf 35738221912093) (lf 132507057627309) (lf 121508719730837)) (node (lf 11208532131) (lf 179227241021511) (lf 8657969217) (lf 11208532131))) (node (node (lf 40134926082057) (lf 1433647) (lf 53332287348809) (lf 3342667)) (node (lf 85772108734610) (lf 65425170161703) (lf 7181492323) (lf 94569274638376)) (node (lf 10805829783) (lf 35738356211743) (lf 111225898279995991998988336) (lf 10805829783)) (node (lf 94569275629700) (lf 8560226109437932765320) (lf 3244301) (lf 94569275629700))) (node (node (lf 95117487743109) (lf 16040452263) (lf 6241869851) (lf 3342687)) (node (lf 118209782210711) (lf 31339772715033) (lf 130857387475110) (lf 105565599039546)) (node (lf 35736342732825) (lf 12819325103) (lf 1007699) (lf 35736342732825)) (node (lf 1035923583082487970) (lf 14027432077) (lf 3277083) (lf 1035923583082487970))) (node (node (lf 9731940489) (lf 106114751783085) (lf 6241755165) (lf 3375473)) (node (lf 7969714099905612644488) (lf 94905178124558541550665770) (lf 8255283307) (lf 1966192)) (node (lf 88521223381137) (lf 106115691389105) (lf 1007707) (lf 88521223381137)) (node (lf 6789194545579406164104) (lf 132505178579089) (lf 3391797) (lf 6789194545579406164104)))) (node (node (node (lf 11074084997) (lf 90673421238059478307651596) (lf 122610110881991) (lf 3547567)) (node (lf 1946329107) (lf 417827) (lf 53332690051105) (lf 3383707)) (node (lf 8117414157133615939724) (lf 499757) (lf 62129856929839) (lf 8117414157133615939724)) (node (lf 1351717) (lf 15436677319) (lf 3187075) (lf 1351717))) (node (node (lf 92919001325701) (lf 7449485359) (lf 5973286937) (lf 3424597)) (node (lf 1237015) (lf 105015777091751) (lf 108203214782563847118798918) (lf 1376296)) (node (lf 12819095707) (lf 106115691405495) (lf 132507192074449) (lf 12819095707)) (node (lf 56628540153895) (lf 181426532859980) (lf 3244303) (lf 56628540153895))) (node (node (lf 95118293049477) (lf 35737416622121) (lf 122060556427418) (lf 3490145)) (node (lf 1253401) (lf 35737953443865) (lf 57731273269289) (lf 1572928)) (node (lf 35736342700049) (lf 7084410014100092207262) (lf 679987) (lf 35736342700049)) (node (lf 26940786663461) (lf 15906611405) (lf 3309863) (lf 26940786663461))) (node (node (lf 10805715081) (lf 132504104607919) (lf 121510666272924) (lf 3482023)) (node (lf 7969822190145161560200) (lf 104466222637210) (lf 16040960235) (lf 7969822190145161560200)) (node (lf 123705863938193) (lf 869299194305052832) (lf 1711438235333132380) (lf 123705863938193)) (node (lf 8560118009301034123400) (lf 132506252353681) (lf 3522869) (lf 8560118009301034123400))))) (node (node (node (node (lf 1335429) (lf 10994520702001000833058) (lf 6107619411) (lf 3506487)) (node (lf 14027202705) (lf 132504104607917) (lf 1576312652513886238) (lf 3252619)) (node (lf 102815008776339) (lf 4362575931) (lf 7315742765) (lf 102815008776339)) (node (lf 123708011454609) (lf 4899512325) (lf 1711438234393477180) (lf 123708011454609))) (node (node (lf 13221666949) (lf 130303739125925) (lf 122060287959190) (lf 3408201)) (node (lf 1677893637) (lf 4093943829) (lf 123710025212121) (lf 123155503644696)) (node (lf 2214846487) (lf 106115557073053) (lf 16040943847) (lf 2214846487)) (node (lf 3020201989) (lf 99135754527527676485877768) (lf 3350935) (lf 3020201989))) (node (node (lf 110512261243017) (lf 11879702699) (lf 14564384921) (lf 3473751)) (node (lf 47832446984211) (lf 101167352037526) (lf 131407277777095) (lf 105565330604086)) (node (lf 1318945) (lf 106115691372703) (lf 1085498367650955440) (lf 1318945)) (node (lf 127004935774371) (lf 1679437) (lf 3375385) (lf 127004935774371))) (node (node (lf 1433745) (lf 35737416605713) (lf 6241869853) (lf 3408231)) (node (lf 84628054252200188107194376) (lf 12416639145) (lf 15638257833) (lf 1753174)) (node (lf 87046201075363972919820304) (lf 35738221944865) (lf 1684411688424226870) (lf 87046201075363972919820304)) (node (lf 89464347826477860678582280) (lf 62128917192777) (lf 3522857) (lf 89464347826477860678582280)))) (node (node (node (lf 1409359877) (lf 102815948431523) (lf 1531272257321074708) (lf 3277119)) (node (lf 10134659219) (lf 132503030800529) (lf 123710025162911) (lf 3375485)) (node (lf 121506840682651) (lf 4362575917) (lf 7315497005) (lf 121506840682651)) (node (lf 3422855203) (lf 13691822212) (lf 1818814) (lf 3422855203))) (node (node (lf 22541666164741) (lf 8707709976289488486540) (lf 6510288983) (lf 3244363)) (node (lf 172037) (lf 1387141673934684180) (lf 1013431976714698912) (lf 117658213859356)) (node (lf 4228112407) (lf 35738356244527) (lf 1974385) (lf 4228112407)) (node (lf 94569275629730) (lf 119310502125705) (lf 3547567) (lf 94569275629730))) (node (node (lf 24740957888517) (lf 12819226795) (lf 14564270233) (lf 3244383)) (node (lf 100615985504407) (lf 3825655849) (lf 130857454854342) (lf 1490998)) (node (lf 53328528793625) (lf 105015911309487) (lf 974931) (lf 53328528793625)) (node (lf 127005875298467) (lf 14027432133) (lf 3522841) (lf 127005875298467))) (node (node (lf 2214731789) (lf 62126769446929) (lf 6510321693) (lf 3506539)) (node (lf 101715094462601) (lf 12953526425) (lf 15638012073) (lf 126458870415456)) (node (lf 106113677910169) (lf 96718788228421268288241696) (lf 15638143161) (lf 106113677910169)) (node (lf 101716705222823) (lf 132505178579145) (lf 3522861) (lf 101716705222823)))) (node (node (node (lf 2483200005) (lf 1417261) (lf 103367511432038939215151174) (lf 3440961)) (node (lf 1220629) (lf 8855301943827497287824) (lf 14967038111) (lf 3473789)) (node (lf 6936696433977169445004) (lf 4362575917) (lf 131957302051020) (lf 6936696433977169445004)) (node (lf 11476967587) (lf 179227241136199) (lf 8657838145) (lf 11476967587))) (node (node (lf 9740205152083120300036) (lf 3288719403) (lf 48934106505241) (lf 3178833)) (node (lf 83572884127876) (lf 93696104730989123407855654) (lf 6913024035) (lf 100066832859176)) (node (lf 12819112095) (lf 34638576148527) (lf 111225898279995991730552880) (lf 12819112095)) (node (lf 1368103) (lf 8560262138234951729288) (lf 3326221) (lf 1368103))) (node (node (lf 95118293082253) (lf 16040583343) (lf 6376087579) (lf 3375457)) (node (lf 819742003801809042) (lf 4362543145) (lf 1908841) (lf 1523770)) (node (lf 53328528777241) (lf 12819325087) (lf 1007667) (lf 53328528777241)) (node (lf 1035927981531660455) (lf 14832738501) (lf 3326235) (lf 1035927981531660455))) (node (node (lf 10805715085) (lf 132503030849709) (lf 123709890863261) (lf 3408241)) (node (lf 7969822190145161576596) (lf 94905178124558541550665754) (lf 7315742763) (lf 131956831289446)) (node (lf 106113677893785) (lf 106115557171377) (lf 1007675) (lf 106113677893785)) (node (lf 8560118009301034123428) (lf 132506252353737) (lf 3424565) (lf 8560118009301034123428)))) (node (node (node (lf 13221568645) (lf 90673421238059478307602444) (lf 122610110881943) (lf 3178821)) (node (lf 172051) (lf 417811) (lf 106390194929471084095537232) (lf 92369177608216)) (node (lf 8117414155484147122316) (lf 499741) (lf 62129856897071) (lf 8117414155484147122316)) (node (lf 2751766563) (lf 15436792007) (lf 3195139) (lf 2751766563))) (node (node (lf 110511187370117) (lf 4228243499) (lf 53332287234073) (lf 3490133)) (node (lf 30238247673875) (lf 105015777091735) (lf 108203214782563847118798886) (lf 126455112319016)) (node (lf 14966579355) (lf 106115691405487) (lf 132507192074417) (lf 14966579355)) (node (lf 56628540137507) (lf 1794253) (lf 3260687) (lf 56628540137507))) (node (node (lf 112711552966797) (lf 62125695688745) (lf 1810525) (lf 3514795)) (node (lf 18143619768329) (lf 106115288719529) (lf 62129453998121) (lf 126456722931776)) (node (lf 53328528744465) (lf 1581121) (lf 13651140118577370775602) (lf 53328528744465)) (node (lf 22542605918217) (lf 14832738445) (lf 3375401) (lf 22542605918217))) (node (node (lf 11879456905) (lf 106114751766697) (lf 123160135041180) (lf 3539313)) (node (lf 10404368998033204142098) (lf 103366643761306) (lf 16040943787) (lf 10404368998033204142098)) (node (lf 123708011454621) (lf 869299194036617376) (lf 1711438235333132348) (lf 123708011454621)) (node (lf 8560118009301034107016) (lf 1080978823225868432) (lf 3359031) (lf 8560118009301034107016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1aa37cc26906d9 0x17c20b6c17d02da 0x17d22f8c5b90d16 0xa3c2a346fb8d26) (w 0x15dc2bf46fd87fa 0x1c062d485f68dff 0x7f40ff819503b1 0x1c161e1847c8e07)) (q (w 0xef42d086870c5d 0x1a4c31d47078006 0x186e2d7861a8e13 0x1682385c2990555) (w 0x168e00185a18b46 0x18c2cf868d0b75 0x1a2430b470d8006 0x1c4634e85fe8e1f))) (q (q (w 0x12ba332c69d0cc9 0x1a4c348471387fa 0x160438bc6150e2b 0x1c6e38b836e8e33) (w 0x8cc11781970429 0x1c7614d82aa832f 0x1a5238fc5ad0c7d 0x161415587218e02)) (q (w 0xb641b747238536 0x1c9e05482aa8e4b 0xa3403580410e05 0x1aa381c2eb069a) (w 0x1aa394c173030e 0x68c154472b82f6 0x18c2d385c28e5b 0x8ca2e1c6250b4f)))) (q (q (q (w 0x40417e462580ae 0x16e434585b08e5f 0x157a01bc063006e 0xd2438145b18d02) (w 0x1cc623985808e07 0x1a3a399c71f0bf5 0x160434087358d3a 0x1a4c2e446818abe)) (q (w 0x38c2fac5f50e6f 0x17f62d785fc8e73 0x180a39dc1cd09a5 0x16bc30446038d12) (w 0x1cf638a86768c13 0x196239fc61506e1 0x1284348c6910d26 0x197632f865c8d27))) (q (q (w 0x1c5c1b846198c32 0xb1c0a080d88e83 0x50c2c747438586 0x16ec346862c8e8b) (w 0x171a3a3c063077a 0x4222ffc5ff0d3a 0x12342c54749827e 0x1d360c286ec8e97)) (q (w 0x1a342f4474f8dba 0x1d4637d86148bd3 0x16122e8c68d0ba1 0x103a3a9c31f08e6) (w 0xf3c1c747558802 0xbf21dbc3b9076e 0x9e403543cf8686 0x17b633e85ec8eaf))))) (q (q (q (q (w 0x1aa3acc5ab0bf1 0x1aa3adc249026e 0xd242c643418682 0x10442aa85808ebb) (w 0x1d862bb85808ebf 0x16323b1c3990851 0x1d4415847658a46 0x1d441b8476786e2)) (q (w 0x1dae22785708ed3 0x103a3b6c3130ecd 0x724035476f8e66 0x164c23484a48ee3) (w 0x7f40ca81fe8ee7 0xd2c1a6806a8eeb 0xfb61f684b28eef 0x86410f84f70411))) (q (q (w 0xbc4277876a8413 0x1dee1a982c48ef3 0xd02139c27300d5 0xd4417e433f867e) (w 0x83c17f43418202 0x1df6246858e86a3 0x1dfe1aa835700d5 0xbda1a7c34f05f5)) (q (w 0xef23c0c2a1065a 0x40c04a462d8c5a 0xd3e105834e812b 0xd061a7834100d5) (w 0x1d7a3c1c5570b01 0x16a42d686950c7e 0x18f22d4c5f70bf6 0x18f634a85ad8d12)))) (q (q (q (w 0x155c2ae85810822 0x16a623485a9055e 0x10f4155855d081d 0x100420c463f8152) (w 0x1e1634486948ebf 0x167a3c3c7210afd 0x6fc38647898d1a 0xae415b80c70382)) (q (w 0xa6c18282a8818f 0x167431583bc8f17 0x20c125806a8b3b 0x1e361fd806a8c57) (w 0x9f6148827d00d5 0x182a13dc27b00d5 0x33c03547358e6a 0x7e626681f88f1f))) (q (q (w 0x133609c808300d5 0xcec2df86730c1d 0xbac1bf433b80c6 0xaa2307c1810516) (w 0x1c0da4791863a 0x1a7432141af835e 0x190e05482b0836b 0x1e4e1bf849104f9)) (q (w 0x1e560de84dd03c9 0xcb42bf871706d9 0xd3439547178aee 0x1cae19383790702) (w 0x9a428585950e2d 0x158c0de82b68f2f 0x1e6e06882c68f33 0x1e7626f83e7074d)))))) (q (q (q (q (q (w 0x1e7e184829b0e59 0x1732387c70f0b95 0x4ec08545cd8cbe 0x1e8e02f82328f43) (w 0x16961de85a50c61 0x1522318c1c50585 0x2a420747a589da 0x10f401a80e68f4f)) (q (w 0x1eae06882c48f53 0x3823d0c0930f41 0x344214449d893a 0x18ee39b863a8f5b) (w 0x1292317c62f0779 0x1a242f1473787ce 0x16ae2d585e48bc7 0x18a3d7c05f0461))) (q (q (w 0x16bc2e745bb8b76 0x172e34485ca8b5f 0x18a2e7c43f0e6d 0x9d403545f18be2) (w 0x40417c47b1850a 0x3142b282b885f3 0x1ed639e85388f67 0x18f420647b78afe)) (q (w 0x17923ddc5850f73 0x157420645e58eb2 0xac23dec2ad0eb3 0xc2c38e47bf85b2) (w 0x1c5e18387168e3b 0x1f0606180bf0e19 0x10323e1c2990f21 0x11242b847c58aaa)))) (q (q (q (w 0x10323e4c4e90f8f 0x12dc38347cb88d2 0xc1c37f4707896a 0x1f3e18587608f9b) (w 0x1f463e5863d0b01 0xaaa3e9c2990575 0xaaa3eac29b060a 0x15c23ebc0e70bea)) (q (w 0x6dc16447d985e6 0x10ec05487d68fb7 0x1f7e17182c48fbb 0x160231ac6350779) (w 0x1f8e2bb87e188de 0x10323f2c4eb0ae1 0x1fa615587e78e66 0x133a3f5c443084d))) (q (q (w 0x2fc07147ed8a46 0x18863438620817f 0x1fbe345859b0005 0x1fc602b81750241) (w 0x101e2038483082d 0x1fce14d830b055d 0x6ac0e3820f0335 0x6ac107822a838f)) (q (w 0x84e27f82128feb 0x17de2fb87850b01 0xaaa3c2c5230b15 0x153c3f445f78bee) (w 0xefc23d47f78aa2 0x14ac268447b88fe 0xf9c29c41cb8396 0x1fe628586f488ff))))) (q (q (q (q (w 0x1aa3fdc4010835 0xf0438247fd8516 0xd641ad806a8e0b 0x1d5e14587568fff) (w 0x20063bb84910b21 0x1cb2401c48d0849 0x68c35e48058532 0xd1c1a2806a900f)) (q (w 0x20260a0806a868b 0xf12012c0250171 0x151c2a483dd09fa 0xb0c067877089fb) (w 0x10042064771858a 0x20362f281e29017 0x203e27185230a8d 0xc84408c34306f9))) (q (q (w 0x205602b81169027 0x16fa40bc2990f31 0x2b42fb45bf8ce6 0x149c2c645f7863e) (w 0x16e434585d88ce7 0x58e03181630b73 0x150a2dcc5b900c5 0x1cbc13e45d98a46)) (q (w 0xc8c40883430646 0xf441ee85449023 0x206e290858c9033 0x160240ec04701f9) (w 0xf7c11747b98f72 0x1d6415543df87ba 0x207e22c858e8eb3 0x208616181c90e51)))) (q (q (q (w 0x3fc00185a10ba5 0x83c17d45a1815e 0xa2413b806a8ba7 0x16c634e85b09047) (w 0x6a42cd868b0bb5 0x34c162459b8006 0x1d6e041875a904b 0x10a2305c69d0c15)) (q (w 0x6f40f2469d817a 0x167e2cf8002904f 0xa7c14e81a50b45 0x17de23985f69053) (w 0xe00187890b89 0x10622dfc5bf00c5 0x133a2e2c401018a 0x123425647898732))) (q (q (w 0x20b61a4837e9057 0x1aa417c7c50b01 0x944109483187f2 0x171621985c48427) (w 0x1dc23cbc3170f2d 0x1584063477185ca 0x16f62de8062818f 0xef2031c5c100c5)) (q (w 0x198c25c43bd8c66 0x13ee33784fa8973 0x159a2afc6830abd 0x19f433445678d0a) (w 0x18ce33e867a8b83 0x18a2324c65f0c91 0x1a242af46298d12 0x17be30e85ee8abf))))))) (q (q (q (q (q (q (w 0x188a2f3c61d0bcd 0x1a342cf461d8d16 0x188e346862c8b3f 0x159a25cc6870971) (w 0x194c03145678d0e 0xef632983bc80c7 0x175a2dbc6110b6d 0x15942e245d78c22)) (q (w 0xd0619283408b8b 0xf12308c34b0e05 0x144c1e2462d8422 0xa6415c4653845e) (w 0xcfc17c806a8cbf 0xa161908275050a 0x168a17cc35305f5 0xc0214ec29d053e))) (q (q (w 0x1bec300433f86a6 0xa6432f82ab0cc7 0x19be04882fc8cd3 0x66a33dc10305f9) (w 0x19f610781ab038a 0x1402139c28104e5 0xc9431246838a4e 0x1a161fe85488c4b)) (q (w 0x1a1e13085050e8d 0x1a2619280570455 0x1a2e09d809301b5 0x39a14ac0650529) (w 0x170c1cb468d8e1e 0x170e1c38412872f 0x1cb2381c0350f39 0x1032387c6150df6)))) (q (q (q (w 0x110c415479d880a 0xd426f81e89067 0x20de33182ac906b 0x103241cc4e509a1) (w 0x173438f85c5093a 0x10ec2f985fb036a 0x162a24ec0c50802 0x6d42e3441d883a)) (q (w 0x20ee04780d88b8f 0x1da241ec0bd01c5 0x7a241fc7d5060a 0x68c36148418bca) (w 0x190c2fa87a89087 0x6dc05e82c8908b 0x212621082c6908f 0xe041bd83470f61))) (q (q (w 0xb1a426c2e31097 0x79407181b7017a 0xcac28d858c83cb 0x21463a882a8909f) (w 0x214e0348065052d 0x118620184610819 0x38a42ac1b70585 0x362423c1e7108e)) (q (w 0x16e40b348578012 0x216605487d482cf 0x216e12e832f06d9 0xf2620683c9081d) (w 0xbe017801903d1 0xe221e5c3cb0825 0x147431746218c42 0x14762cf85a30b76))))) (q (q (q (q (w 0x2176018815d01cd 0x18ba3edc32b0fb5 0xcac2c6485f853a 0x218e14d872690c3) (w 0xc6018815301cd 0xf820a9c3390571 0x5742de405f80be 0x20fe0ae883e8673)) (q (w 0x219623885090af9 0xb12096c12d05ed 0x30c07248678692 0x5741b840e5829e) (w 0x14441de8670829f 0x14460cf859e877b 0xd41c446718b76 0x215642a81e290d3))) (q (q (w 0x1302435c5210b15 0x30c0a9486d8ab2 0x49c07140c38542 0x21be09282f682a7) (w 0x1cc62bb830d0e61 0x90e121823d03c5 0x21be198886f06dd 0x21c634a85ad0815)) (q (w 0x202a439c43b0f95 0x10cc3aa48758866 0x181e32486068eab 0x21de28582650f6d) (w 0x13dc07f85d70c69 0xbdc04682f505ee 0xfdc22484b289ef 0x133c12a81d28baf)))) (q (q (q (w 0x1c843e744cf89a6 0x21ee39082a890f3 0x68c2fc85ab0f29 0x146c25e487d8e5a) (w 0x21fe2e5865a897b 0x19243cc855d082d 0x1304336866b0c12 0x19b62b181bd05a6)) (q (w 0x15643cc8607082d 0x158c26e866d0ab6 0x123439484b08c0f 0x7443c7466d8a4a) (w 0x20c20e8c2c3058a 0x20c625684b30922 0x130c440c5c10c09 0xab2441c1bd0f32))) (q (q (w 0x694338476f8ede 0x1bec384863e8ce3 0x200e22188028c7f 0x9ea410c82106fd) (w 0x4c3b7427b851e 0x643d340138022 0x172437d8709055a 0x4e052801301ce)) (q (w 0x1d9c1b880110d19 0x9542c6468d814a 0xc2c36a476f84a6 0xdbc3a888628dab) (w 0x1ccc155488585b2 0x2a416887338f96 0x5d405c48878532 0x221a444c0fb01f2)))))) (q (q (q (q (q (w 0x5441b748878876 0x157c34a488b866a 0x160c39e85348abf 0x12f625e858a8b07) (w 0x181a39ec6490cd5 0x171c07046078726 0x16c42f945c78832 0x103431d80e08b63)) (q (w 0x179441a415582aa 0x223605486688c77 0x103420b87090c89 0x17fc071488f8802) (w 0x1405d45ff8576 0x137c29b40b5816a 0x12042c540bb87ce 0x2a424e87269123))) (q (q (w 0x2a442248938532 0x79c01680fa908b 0x225e2008416912b 0x22661cf84450739) (w 0x172c07382a703d1 0xf9c25142a78bc6 0x172e18b836c8947 0x17fc0d2819f0f81)) (q (w 0xa642b181bd0f2a 0x1a4424f45e3806a 0x22c06447958afa 0x32634885808117) (w 0x1f2a349c6930b01 0x1f4244dc4010152 0xaaa3e8c40108d2 0x15fa414c2b11052)))) (q (q (q (w 0x1a1c3a3889d8ae6 0x141444e489f84c2 0x163c20f82c4913b 0x1e4a451c3491143) (w 0x1e4e1a4858f0952 0x160439385550fcd 0x1d623f3c0a90f06 0x1a6c34a85fd0b5a)) (q (w 0x1cea3f3c0a90fce 0x1ed42c348a589ce 0x229e09a82c48f6b 0xaaa454c53f0eb9) (w 0x16f42cf829d0132 0x29414e40998b76 0x1ed2052c7bf0552 0x1324161459f84ca))) (q (q (w 0x12f23dac3490eba 0x120c3a344bd8902 0x1c5432248ab890a 0x9ac0b08370915b) (w 0xccc0b08746915f 0x22c61b683711116 0x77615b81dd0551 0x15c2459c5750b01)) (q (w 0x22b42c048b589ce 0x15c2203c575080e 0x6d43fd48ad888e 0x22e617888ac916f) (w 0x17f430481dd06d9 0x77614c82d30c36 0x175c258845909f9 0x7c024807d00fe))))) (q (q (q (q (w 0x11241fb83b10772 0x10ec23484a08093 0x22ee27087ec8baf 0x170415d855b0981) (w 0x158c32586470c12 0xaec44084c08c13 0x182420d855d0ab2 0x158c06284370726)) (q (w 0x240a180d68c8f 0xe643b184cf084a 0x22060ef80e28ec7 0x6e60dd81b90e19) (w 0x22f6231846d0c45 0xde41c0834b0e51 0x23061768570917f 0x1a1e13785090d0d))) (q (q (w 0xa6405487390e4d 0x163a39cc433018a 0xbb43bb837b099a 0x1f9a461c28b04f2) (w 0x141c2bf48c588d2 0x14fc40048c78ae6 0x1632400c29104fa 0x2326291858b028a)) (q (w 0xdec1bc88a70c55 0x23243c648cb8692 0x5ac035478d901e 0x27415548cd82f6) (w 0x8f411c84be813b 0x3f409a80f8897f 0x14ac1a5858c826b 0x119e23388b2919f)))) (q (q (q (w 0x15f2459c34906f1 0x220415d457d8f8a 0x246048845c9103 0x93e12782530335) (w 0x39e01a843f01cd 0x234613682d706d9 0x155c2c248d38626 0x235637d87150552)) (q (w 0x1a4a1d7c3af0735 0xa040d9469388de 0x7ec0fe80050012 0xb1c21083af0e86) (w 0x5040358571075f 0xb0c2688257058e 0x108627381cd0e76 0x7ee0fb807f03f5))) (q (q (w 0x113c3ad802501f9 0x344020839b03fa 0x1ac0fd84210196 0xb1c16182570282) (w 0x139c0e6873b09a2 0x1400481b083f7 0x1cee18288848363 0x20ba3a1c47310e9)) (q (w 0x17ec380871f0d2a 0x7e00f838e910b 0x235e16b82cf0d8d 0x235c35c82cd0d6d) (w 0xb5c16d86a291b3 0x1ae416c869e91b7 0x11a42c046b991b6 0x132e265839c91b7)))))))) (q (q (q (q (q (q (q (w 0x6e07b801b01f5 0x163a46ec04b01f5 0x4ec06c48df8916 0x63411b870c8277) (w 0x6360b0836305ea 0x7fa11bc04503fd 0x1a8a386c4ef008e 0x10bc35248e185a2)) (q (w 0x10cc37246a58d4e 0x1b4a352c6a50876 0x4e42c746a785a2 0x238e035877706fe) (w 0x238616c88e10d8d 0x1a82472c2d10d95 0x140c2a446a1859a 0x23a6292858c91cf))) (q (q (w 0x72446648eb8696 0x23b61a482c306fe 0x2212477c885055d 0x1b0a478c7f30616) (w 0xe3a479c6dd04d2 0x112446048f587b2 0xf642a448c189de 0x1ac3a282c491ef)) (q (w 0x18f43e547458ffe 0x11a415182a50b0e 0xa960e683ae8547 0x4ea1d7c2d90db9) (w 0x6842d140938126 0x1aa416886ce8277 0x14b41fd83b48c7b 0x141df83c3071e)))) (q (q (q (w 0xe7c06c8499008a 0x1dbc0e6814300d6 0x163c16182c50b1a 0xd2436e47cb89de) (w 0xb64165863d0f96 0x15c4222849b0d52 0x1f2a47cc2cb09de 0x1b6c2b88349088a)) (q (w 0xb2c16c88f90f8e 0x18f631e86a909de 0x7fa36dc86d0835 0xd6416141ad835a) (w 0x1a442c341c98392 0x55c2378691894a 0x11bc0ad86908f97 0x22fe46188be8d23))) (q (q (w 0x7f43ba852303b1 0x238c042807d0a8e 0x230c45988eb0702 0x10741cd48f989d6) (w 0x162a20ec7ed0a46 0xcac2c748fb898e 0xf9c2c987ca91fb 0x7b401547cb887e)) (q (w 0x107c06985710016 0x126403b807d016a 0xdfc41088ed0716 0x14b414583c10786) (w 0xb0c0a181cd00d6 0x1d742c78631058a 0xb4436781c90692 0x1aa4165863d075e))))) (q (q (q (q (w 0xca2069c52f016b 0x1ff4416428b845a 0xd242c784a90922 0x1ff628d88908c63) (w 0x1aa2448c3530b19 0x2a43dd48ff875e 0x100436b845f0aee 0xd0c2c484af0a06)) (q (w 0xff434288e50606 0x110c45f837f0dfa 0x1ca4471842d0f26 0x13ac14688eb0ae2) (w 0x7c42b846fd8596 0x72416188210c62 0xb2c37e86a70692 0x34e47f80d30d52))) (q (q (w 0x7f43ba882d03b1 0x18c61468081010a 0x1f4215858906fd 0x194004877501ae) (w 0x8a400e81b28d4f 0x1a9c0ec81f703fa 0x163c20f87de8367 0x15242a381b30692)) (q (w 0x114447c839d0c62 0x23ac2b888e3083a 0x18f405a84eb051a 0x1aa41d780d30596) (w 0x238435086a2816b 0x734424839a81a7 0xb3c36741b3914a 0xb6c35b41d98d7a)))) (q (q (q (w 0xc8410a41f785a2 0x1982114c233045a 0xcf4161441f8bfa 0xf840878108867b) (w 0x88411382fd0112 0x14014801d044a 0x5f4382410f80aa 0xe741fc84b10956)) (q (w 0xc4c3f342218a5a 0x89621d859708d2 0x3ea113c4dd0c8d 0x12ae032804101b6) (w 0x21b2113c1bd044d 0x1824302841b0b82 0xcb41b745c18576 0x18262c985868c0b))) (q (q (w 0x18c6182832d0cd1 0x15c2025c07d0095 0x17941544647889a 0x55623981548d43) (w 0xa6405488370575 0x136c13681e28d47 0x1bf60cc81d48d4f 0x1c3236ac3130da9)) (q (w 0xb9c0fd470585e2 0x89e16a822683f7 0x12216ec2dd10b9 0x10ec44d404989d2) (w 0x1dd61ad88a68e1b 0x1f8a39cc2d10e71 0xb6c4224793861a 0x1f4621787d08fc7)))))) (q (q (q (q (q (w 0x18c2348c3190d21 0xb443514631859a 0x1a3616c868c8d47 0x21f2410c5631105) (w 0xb6c15348378532 0x17062b285c0854f 0x178a422c2d51101 0x9bc44f45e385aa)) (q (w 0x216616c88589093 0x1a4242ec2d11125 0xb4444646918b2e 0x181e169860690db) (w 0x55241bc2cf106d 0xb7c47641558146 0x886033822090fb 0x1172424c5951091))) (q (q (w 0x14942a1445d820a 0x220e00280d69103 0x6ec0b2c5b902c9 0xa6433482b7024e) (w 0x6ee38585f30e22 0x168a2dcc2e10589 0x1ee2446c1a5033e 0x224e23984010862)) (q (w 0x1d1a0d9c1b30ae1 0x11b42c3489b88c6 0x29618980a488db 0xdec124807f1011) (w 0xe2c01548098702 0x1c842c2438b835e 0x1ef23f9c5770fe6 0x1c542be47bd8e12)))) (q (q (q (w 0xbbc323457d8e12 0xdec14887768c8f 0x11a4209489f8702 0x229e0d3829c8827) (w 0xf4e2a383d30a85 0x1e7245fc34305f5 0x4141a848e18136 0x2ac14e4351864a)) (q (w 0x1c543c182aa8157 0x152c2bf48e58df6 0x111c227839a91db 0x1bd426f86e291f3) (w 0x240e19285d29203 0x1af437984db0de9 0x8bc28a8652920b 0x242602b877e920f))) (q (q (w 0x1af2485c2990f65 0x241a486c52f1202 0x4f448483511046 0x83c19282fb05fe) (w 0xaa414c86ce920f 0x161c34d85fd121f 0x13941cf49118626 0x1fd2489c3bb0766)) (q (w 0x24242e9491584e6 0xc0454909864a 0x1e6a001c0af013e 0x23e407a408b85d2) (w 0x162c26a84990846 0x246619585d2922f 0x15362ad854d056d 0xcf208ec3dd0239))))) (q (q (q (q (w 0x17d4070433d85c6 0xc9410788be8beb 0xc9410782f89237 0x247e2328746923b) (w 0xada489c38f1225 0x1854388871511da 0x9640db836d0c26 0x1af2476c22b0336)) (q (w 0x246c36e4921838e 0x185c48c88d29247 0x165414c82a90e02 0x248c18986f50d9e) (w 0x71c48e88d9064a 0x248648389211236 0xc4c14c891911d9 0x1b7436785950a06))) (q (q (w 0x24840ce86f50462 0x83c48488d9120e 0x247448d81c7064a 0x11a40b686ec838f) (w 0xbe446b891106aa 0x174c3ad822b033a 0x83c2ca835f0a06 0x6ea476c3251212)) (q (w 0x11a4189876d0ac6 0x3741af88d70d9e 0x117c0908097016e 0x1dfc46b806d1222) (w 0x4340ce86f305f2 0x140c2e9832b0012 0x71c136859506be 0xc94484820f000e)))) (q (q (q (w 0xbe40eb40b791da 0x71c05b819b049e 0xbfc08089150ba6 0x1af41928909041e) (w 0x83c17f8101122a 0x144c37a83251212 0x2de4918351078a 0x40448489150d79)) (q (w 0x6ee107832505fe 0x234c30a86fb121d 0x1bd436e85950626 0x208c0dd82f911ae) (w 0x8c4117819d050a 0xbfc1958101016e 0xc9410789090ba6 0xa6435086a6816f))) (q (q (w 0xc4c36786f3037a 0x66a0ddc8d70dba 0x8ac17d824903ae 0x24240dd819d03b6) (w 0x1bd20ddc325041e 0x1af20ddc1bb120e 0x6ec35e41d78fea 0x8c4080811c845f)) (q (w 0x1d6c11781ab122a 0x24240dd890303ae 0x22fc05b8325041e 0x83c17c8325041e) (w 0x2a435440b7864a 0x6ee09780e0823b 0xaa205bc1c7016d 0x20120ebc299059a))))))) (q (q (q (q (q (q (w 0x68c10d422f859e 0x99c3a3424f84c6 0xa16167881684cf 0xac217cc1610b4d) (w 0x6640e943518346 0x174e0a3837a8333 0xac2353c88d0c5d 0x11d42c340ab8156)) (q (w 0x9b41b644758a12 0x201602e811e8edb 0x105a40bc5090b0d 0x7bc11544178726) (w 0x8ae062886c83df 0x235e0b0826f06e1 0x6ca37cc30f0df1 0x21441b841b385ce))) (q (q (w 0x7a2476c55110a3 0x792350c5510d42 0x17ec2fc85cd0b56 0x79616d8551055a) (w 0x1af2481c4e90ae1 0xc4c356490789ce 0x159435746ad863e 0x97c1cb46ab8d56)) (q (w 0x18a415380e50e06 0x128c330865b0b5e 0x1ac1be806d028e 0xd426f83030f62) (w 0x159436c40e5887e 0x134212fc3130d8e 0x7be293821103de 0xa0401d81f90855)))) (q (q (q (w 0x162c1ab877f01ae 0x145a01dc4930b1e 0xa0431284930f0a 0xbfc3bf82110c5a) (w 0x2dc005867b0206 0x7bc01d83c483f3 0xb9c0fc800500ba 0x165c3f0403b89ce)) (q (w 0x210c35a41ef8a96 0x158436541f9900e 0x1b442b286e8854f 0xa9e2b182a6872f) (w 0x128e37385610de5 0x145e37785610dc9 0x18a635f85610d75 0x12343be82bf0fd5))) (q (q (w 0x1bdc2b086ea8c5b 0x1b3c2b286e68cb7 0x14dc427836c8cc3 0x17e438086330c2e) (w 0x1ad617186608d5f 0x1b7a35dc48d11f5 0xe5a36cc6d90ac2 0x1b6417182a7854e)) (q (w 0x1bcc2b186ce872f 0x187c43481e68dbf 0x1d1c017859d0482 0x20aa017c54f0f4e) (w 0x1342372c14708be 0x112428b46e98a46 0x240401746ef888a 0xdb444e8449029a))))) (q (q (q (q (w 0x9b42ca86ed06e2 0x185c2fc85ab0a5e 0x1c7c1e487010d2a 0x1c9c2fd85cd05ba) (w 0x10b43f4846508d2 0x1bde2a785510152 0xbf22b3c5670b79 0x1b541a982c50126)) (q (w 0x1cde2cc87368e07 0x1d723c2c4e50dc5 0x174c07347e19196 0x190436b85af0686) (w 0x2a443986dd0616 0x1fda2e9c3030a9e 0x210e054882b88d2 0x97e181870304bd))) (q (q (w 0x163c08281010931 0x1ab41a9870385fa 0x1632427c3030daa 0x232e2688869857a) (w 0x1a94179884f1085 0x1c0a47dc0dd0936 0xc7c36b86ab0686 0x23ea355c3030616)) (q (w 0xc4c36e47038d6a 0x16ec11a883091f7 0x22743118129028e 0x119416e88d306e2) (w 0x185c34a845f08e2 0x17ec38088850b9a 0x47437382ab0866 0x3742a8859504da)))) (q (q (q (w 0x24260b688308c47 0x12b2487c58d0a56 0xd64268858902da 0x11cc359890f057a) (w 0x2a421987f708be 0x15b42b586230dd6 0x1c9c2f281e68d67 0x9b437181b7006a)) (q (w 0xe6c37a890109a6 0x1af42b585510d66 0x23ec37680dd05e6 0x232c29186dd0e06) (w 0x1ad42b580dd05e6 0x1ace11286ec8bcb 0x234c44e814d005d 0x135c3c287a905ba))) (q (q (w 0x1c7c2d586170d2a 0x11c423285710b9a 0x1bdc2fd85f90e02 0x1b9c15584330fee) (w 0x15441368595023a 0x13943e3402f81ba 0x179401786f485bb 0x179412f86dd0d7a)) (q (w 0x208c28c402f81ba 0x150412fc3bf0786 0xeac2248499101e 0x23242b8858b0736) (w 0xeae27085230fda 0x1aae18187e10d55 0x164c08e87d10dcd 0x1ad606e86ed0a96)))))) (q (q (q (q (q (w 0x1aac35a88430de1 0x7e235ac0dd0d4a 0x7941bf84910f62 0xd2405487290b1e) (w 0x159401a84370d9e 0xb7437389010dc6 0xeac01788cf0d6a 0x1982017c6bd0bca)) (q (w 0x22920f2c02f05ce 0x139c2b88745054a 0x139c06e81cb0cc2 0x1af2017c1e5005e) (w 0x2d401781e585b6 0x1b72017c0dd005e 0x10de31682a58d66 0x179601780dd05e6))) (q (q (w 0x1bb42c980e50d85 0x1df42c7813f0902 0xc7436b834305fa 0x105425d83030616) (w 0x1b9437640e5919e 0x10f444387d70fee 0xd4072c0e50152 0x1b3c35e86f50dc6)) (q (w 0xb8c3b1854f0aa2 0xbc2b6856b0bca 0x11a42c2462d81ba 0x7e415487010d2a) (w 0x1ec281830b0ca6 0x151c2a183d30dae 0x1bb424983730686 0x163413e806b0332)))) (q (q (q (w 0x2324268874b0b16 0xb8c467862d0a46 0x152c2a8856b0bca 0x1aec401407b805e) (w 0x1b7401786b30333 0x15c422186b286e7 0x1ec01786dd06e6 0x1ed407286ce86e7)) (q (w 0x1af437a86e3006a 0x15442b884e109ca 0xdcc03d802f0a9e 0x1bb42e9888681cb) (w 0x153c35e86cf0dc6 0x39422184451146 0xbc03d837306be 0x1ed4451857080f7))) (q (q (w 0x1ec16581f70d72 0x1b1a03dc02f01ba 0x39637686b3110e 0x98448f41f78a9e) (w 0x21942c0889d029a 0x152c2ca836f06da 0x1c0430b86950dea 0x1b436e85510e4e)) (q (w 0xcac3f5814100d6 0x23ec0fb877d091a 0x1ec27382e70396 0xec3604373805e) (w 0xc0c3568313063a 0xd740f583d301ca 0x13443a5858d04f6 0x72c1b985231192))))) (q (q (q (q (w 0xbc06e854f05ce 0x1ea01dc07b09ce 0x7da01dc03b116a 0x11140d9844311f6) (w 0x1ec01d84e7005e 0xee03d80dd016a 0x1b5c1a188c306f1 0x39617683030616)) (q (w 0x2a4072882b0dd9 0x139c2b88443085a 0xbc03d803b05da 0xbe06e807b016a) (w 0xbc31486230cb5 0x1aa01dc3130d66 0x162c0a082570442 0x1df4401848d0fd6))) (q (q (w 0x1b7401786b30076 0xec1ce84248077 0x128c3598443091a 0x145a01dc02f0dba) (w 0xe7c36c8049044a 0x1ee01d802f01ba 0x15c20e5c52500d5 0x13a406e87d9086e)) (q (w 0x1ec222807b0076 0x1ee01784a28077 0xe7403d88030549 0xee017803b03d7) (w 0xb9c11287c70a2d 0x13bc01786d9054e 0xb9c3f241f78076 0x15c417386de854b)))) (q (q (q (w 0x111401d84ef005e 0x200c251403b83ee 0xbc01d81ea83ef 0x210a01dc0dd11fe) (w 0x145c35281eb8d56 0xd7c01780dd072e 0x204429643738076 0x163427f820b119a)) (q (w 0xd0c45f86b103f2 0xc2c2fe86d7055a 0x1fa43208303063e 0x2a421d846910e6) (w 0xec017854f0aa2 0x19b411043978dda 0x1ddc212858b07f2 0xe5c03d877d091a))) (q (q (w 0x7aa21bc03b005e 0x15b422286ef0892 0xec0178437085a 0x1ec401839683d7) (w 0x1ee01781eb073a 0x23042b8844506e5 0xec03d82ed09de 0x11a407287e883d7)) (q (w 0x153c2a880a90876 0x7dc376807b0076 0xbe01781eb073a 0x37401780b503ca) (w 0x148c2718540805f 0x1ee1f183a68077 0x1cda072c5230e95 0x3262cb854b0192))))))))) (q (q (q (q (q (q (q (q (w 0x13520f2c3530591 0x27c44641eb8a4e 0x1c021888883ef 0xe743d642c98012) (w 0x22c26587ac86e7 0xdb43ed81e0872f 0x139c277839c83c3 0x3442148571074f)) (q (w 0x187430f4437888e 0x1aa21c4c389072a 0x9b405d402f805e 0x67c241851c872b) (w 0x19741548395093e 0x5440b085fd0c66 0x27c34d86970d32 0x14242c080c9015e))) (q (q (w 0x1b9c3db84690fa2 0xf9c2a5855104da 0x1bd4371890d0d7a 0x10c03540c98dda) (w 0x6360a8818c833f 0x1daa0e8c7ff03a1 0x1b82241c02f05d2 0x324376842f0872)) (q (w 0x132e16b86bc8193 0x165c37640c98192 0x120c064c84f0192 0x134443483aa8907) (w 0xeae36e84830a46 0x160412281291135 0xe5446888d706e2 0x1c0431986170d2a)))) (q (q (q (w 0x9b416b854b0bf2 0x135630c83708907 0xeac27284e10191 0x27c28840c98dba) (w 0x154415582a9002e 0xbc17488ac802f 0x111c1cb43ab8192 0x3241d584e5005e)) (q (w 0x1ffc16481d48193 0xba404582c506b2 0x1eb2045c0d1088e 0x22c1ce42c9888e) (w 0x324251802f0592 0x148c46587c68117 0xe6c3f640c989c2 0x12ca064c4e10192))) (q (q (w 0x1a541f1858108be 0x16542a587010d5e 0x11dc0f583c48593 0x12c425981cf0916) (w 0x32c01c80810016 0xaac04b80f701fa 0x16542fb86b10592 0x152c2a886f504da)) (q (w 0x15c426b86bd0306 0x132c174844d03a2 0xba416e83130736 0x1b7404580c9005e) (w 0x34421340c98946 0xbc0e8c443091a 0x1082045c08b0192 0x1de40d940c985ce))))) (q (q (q (q (w 0x32606481eb89ce 0x128a164c7ff0ee1 0x10dc01740c98192 0x22e04582e70192) (w 0x3262a080870a85 0x10a400380ef076d 0x13942238571099e 0x22c330802f0732)) (q (w 0x152c2cb88da81df 0x22c07786de85bb 0x90c15a856681df 0x185c0f180bb06da) (w 0xcc0a885ab0c66 0x1a8447685f90e02 0xce13685510552 0x7ba05dc2110d05))) (q (q (w 0x1c620f7c15b0e82 0x124c22e88b108be 0xb72108c54b08a6 0xcb446986150e2a) (w 0x18cc1ca42438dae 0xb7448b86970a36 0xa5c0e9817500fe 0x1ebc3d1820b10a6)) (q (w 0xc940e38211078a 0x126c136852f0176 0x120c15580970d9e 0x154446c802f0cc2) (w 0x7bc28186b10486 0x1b3c3db85090a0a 0xf9c019819d03f2 0x12ec20a854b0b2e)))) (q (q (q (w 0x1b8c297890104da 0x3bc18988d90cc2 0x17dc35840338116 0x160422f883302f2) (w 0x23f446986150e2a 0xcc376848d0b2a 0xbc46c854b0aa2 0x1af404583130cc2)) (q (w 0x2ee2a588da8067 0x71c1ae40ef8d2a 0x1634464876f03a6 0x1ac429184e109a2) (w 0x1c0415481f90dea 0x23642a881ef01de 0x222c00b85ba81df 0x1a6c30d85fd0d9e))) (q (q (w 0x3bc135825d0176 0x1bb200bc59711b2 0x1bd429180bb8e96 0xcc35e8661002e) (w 0x1b7c36e808b0626 0x9841b640178116 0x22e401740338666 0x5c273808b0cc2)) (q (w 0x162a00bc08b0dbe 0x1ed42b8408b8926 0x1e41c540ef85c6 0xdfc1df800b0f62) (w 0x32c07480f10932 0x163c3ef80650302 0xd240f58745039e 0x134c467876b0c8e)))))) (q (q (q (q (q (w 0x1984177857111f2 0xd0c36b40f1805e 0x71e181830b06f6 0xca20e7c0ef0cc1) (w 0x1e422c845b0232 0xdfc03584990f62 0x3a407680cf0fc2 0x163c264833d0582)) (q (w 0xbbc1a488cf0eba 0x3c40e78661089a 0xc9c4044079805e 0x25c36180fd01ee) (w 0x5dc0e387f710ee 0xf9c2c985f70d62 0x1bb40ec843908d2 0x154437186bd0dea))) (q (q (w 0x139c26b80ef0a96 0x111c2b884e509c2 0x66401782ef00f2 0xbbc03c84470ae2) (w 0x22a41bf4079805e 0x1ac1e181810a5a 0x34406782550932 0x16e43ae82c30b1e)) (q (w 0x1e42b886df0692 0x128a074c02f05de 0x3a403c802f088e 0x10c48940e9802e) (w 0x1ac1fc83c1000e 0x33c278852d03aa 0xb0c0f888010496 0x74441685b90eba)))) (q (q (q (w 0x11340c286470692 0xeb41ce40ef85de 0xa9c24688030962 0x1134323818501de) (w 0x5c03c802f01d2 0x6040b7806a802f 0x146c12c8582805f 0x1434028821e80f3)) (q (w 0x3a624b806a80a3 0x203a077c4970b21 0x3a42c740f187f6 0x4b609684f681d3) (w 0x2ae44680ab0551 0x6160a481590b79 0x66623580ad1015 0x73e0ad83190d25))) (q (q (w 0x746187826306d9 0x7ae081881500d5 0x45a0f7c30f049d 0x93437e41f182d2) (w 0x1bec38487588423 0x6ac13981f48487 0x7d613585bc8357 0x276055829f0139)) (q (w 0x1062055c10103e1 0x8040cd41f1825e 0x13b41fd83b88337 0x93e42d8670849b) (w 0x592135c8bd0b75 0x1c3c0e8407380e6 0x33404a41d1861e 0x33618981dc812b))))) (q (q (q (q (w 0x1c2a0eec15105f1 0x2c404a4297815a 0xad60598804812b 0x422160c4050fd1) (w 0x10e439b413d827a 0xbe604f879c85bb 0x4f617d813d05fd 0xb021c5c30f0e59)) (q (w 0x62c0e142c1813e 0xdc404e81f48387 0xaa20fac61b0bfa 0xa7c1604395853a) (w 0xe5e37d87bc8583 0x190a138c5f104e1 0x1efa1ccc727114e 0x98c0d1836b0ea2))) (q (q (w 0x139c0d943ab85b2 0xaac232885e8367 0x99a1d6c6fb11ca 0x23843534267918e) (w 0xede21d80a908c2 0xe4c3fd873d0985 0x11942c044198862 0x100421884168843)) (q (w 0x10de02080fc8853 0x1aa1d9c38f0765 0x8de276827b046e 0x9ee38a889d0759) (w 0x11c4054863f070e 0x7821d6c43d0fce 0x6414e41e1907a 0x114e01a81e68033)))) (q (q (q (w 0x7de38581f703ad 0x117646887510c85 0x78219cc14d0671 0xd8c2e685ab0c2e) (w 0x1f8c2fd85f90e02 0xd421e80a90c86 0xd8e2fe864283c3 0xdc2230c2990e4d)) (q (w 0x354035415982b2 0x27c14f82aa8907 0x132e00b865e8947 0x932112c2d90449) (w 0x1584214424d808a 0x133e00b886c8853 0x1fca269c59511a5 0x5c35144e38616))) (q (q (w 0x143600b863089ef 0x8aa288c59911ad 0xb5c1c5422b8aca 0x145e00b86688717) (w 0x73a0f5c32503d5 0xb5c0e841cf8b2e 0x10662b0841883a3 0x332052c2d90149)) (q (w 0xc3c1d540cd802e 0x101e23184068757 0x632087c065021d 0xc440fa418d86ce) (w 0x99e18b826683eb 0x43a0ccc42f0331 0xb5c0fa410f877e 0x99e12d826683eb))))))) (q (q (q (q (q (q (w 0xd9e05683110e15 0xe7228ec0730a71 0x223415444418882 0x14e63a8809c8a4f) (w 0xaa2142c6630509 0x199437d84c10ab6 0x68c0f185df0bc2 0xb5c189801704c6)) (q (w 0x29414e85b08a83 0x145402f40a5802e 0x14542a4405f87e2 0x119420187b88a9f) (w 0x16bc2f388468aa3 0x143c28386348acb 0xe622c1c4630acf 0x99c2de869b0bfa))) (q (q (w 0xdb40a6815d04b6 0x11c41de42678e4a 0x7040df87c08733 0x1e420dfc2b70572) (w 0x6862d1829d0342 0x69e05781a70561 0x16c438e41c18342 0x6432145b18536)) (q (w 0x10862ba84208033 0x161a2e9c471102d 0x1df436545df8a1e 0x14cc1d283ea8bcb) (w 0x18603082450a6a 0x14a1d2c2130b19 0x5610e821b002a 0x1d2210ec4710bbd)))) (q (q (q (w 0x21240a743eb88b6 0x22742e9814f8e8e 0x163424881ca8bbf 0x17f423041cb8b1e) (w 0x1b40e545e78d36 0x6d42e245f18676 0x1c2c24085c58be6 0x1df405488fd0dd6)) (q (w 0x374069832b0da6 0x1714373461986be 0x163c240877d08c2 0x374069832b0be2) (w 0x171a2e2c61906be 0x4bc2f280a90802 0xa9c2e283350252 0x163c2c684810a46))) (q (q (w 0x34c19586190efa 0x72a153c35f01ba 0x1f241cf82f3049a 0x18642c686e10a46) (w 0x10b421e84330efa 0xd7c06e832b054e 0x93419986ce849b 0x3142fa424d8626)) (q (w 0xa9e05484610866 0xe0c22484e90761 0x1c7c21487a70d92 0xfc42f985fb036a) (w 0xf1436887270866 0x163c24088df0bca 0x1634291839f0a42 0x5743b445c58efa))))) (q (q (q (q (w 0x16543a3868708c2 0x22742e984210afe 0xccc19a85950bce 0xdc413d86148bcf) (w 0x57413785f18d1a 0x16543f384710152 0x4a409785c68beb 0x11c405485f0825f)) (q (w 0x1d522f8c5950fce 0x17f42d687270032 0x66054869b0d2a 0x37406985e70d9d) (w 0x179e189824d06be 0x15d42b985f50e8d 0x15cc2ca814e8c33 0x185c34a85d30aea))) (q (q (w 0xccc19a84610e02 0x16541af80dd01a6 0x212431b8060829f 0x4bc2bc86190b3a) (w 0x10cc3aa88750ba6 0x120438f86330d2a 0x17ec2fc87010d96 0x2a4393877d0b1e)) (q (w 0x374069832b029e 0x155c2ca849b06be 0x15d42b985550a96 0x18612685e70626) (w 0x1840a7c2250dd9 0x89611286cc80c3 0x1b4c2f284010b89 0x212441f8746849b)))) (q (q (q (w 0x1084238824d113a 0xd7c06e80d30f9e 0xa6c0548225060e 0x152e42c87010d2a) (w 0xa6c2a585950499 0xcbc198832d044a 0x34c1958061060e 0x12ca030c35f01ba)) (q (w 0x20ec08c40d38ada 0x72c16280590126 0x13ac17385710952 0x8962c784910efa) (w 0x1ac2126c77d0dcd 0x148446f83c5044a 0x79408543078b1a 0x9c06c81d50232))) (q (q (w 0x9e1c68005000e 0x6d421481e10d7d 0x17c0fc86430be6 0x72c0b68059004e) (w 0x163c248848111be 0x37418380490a4a 0x1df42c68523073e 0xc4c3f3845f08e6)) (q (w 0xcac03082d90866 0x37418380490dc6 0x1df42c68523073e 0xc4c3f3845f08e6) (w 0xcac03082d90866 0x1f9c23983c50d62 0x1634290824d0866 0xc4c16c832b11be)))))) (q (q (q (q (q (w 0x16627787c6804f 0x6ea013c0270de9 0x1a542ef405f8252 0x42e18982d90c2e) (w 0x6ca094c2e70391 0x93202cc2e700b2 0x1c0442c41bb8656 0x10a2085c33b0216)) (q (w 0x4ba0e4c3ad0c8a 0x17d4085412f8266 0xc4c16c87e708ca 0x2a42008433025e) (w 0xd8a085c01705b2 0x14dc344867f03f2 0x6541f1808707d6 0x75448284b30012))) (q (q (w 0x7943bd82e70ada 0x14b427f833f0126 0x24e28d852f01ba 0xf14069c3f301a5) (w 0x19143af80bd0ef6 0x51c3f3845f075a 0x10cc18980170be2 0x20c20f0c6e305b2)) (q (w 0x24c33981e10892 0x17c436b814700d6 0x42c11a823b065e 0x163c2c684810922) (w 0x10cc3f3845f11be 0xcac01381bb082a 0xc4c16c80610566 0x1b43b7806a804f)))) (q (q (q (w 0xacc36b833b03ca 0x1c1c1d183888127 0x11942388897081e 0x1fa400981b50e3e) (w 0x16c42f985fb0fae 0x24c2bb88590536 0x30405e812f0922 0xd9421984010b8e)) (q (w 0x163c24080170152 0xc4c013824d05b2 0x34a009c32b00c2 0xf141f5847702da) (w 0x8440ea833f0012 0x24e248806b05ce 0x1bd2069c5230de9 0x79406980930a42))) (q (q (w 0x8d419786d70ef6 0x10cc2e380bd0026 0x1634240824d0802 0x2a416c80170b1e) (w 0x9c46f83650b2a 0x15c2009c0610656 0xa242a740279142 0x4c0a7406187ea)) (q (w 0x1c542e9827a8027 0xdc43b38615034a 0x24e13685950626 0x34e27f82510a59) (w 0x12ca085c3e90949 0x1fa2097c44907f2 0x108442441bb8536 0x1c6c2bf41e18ba6))))) (q (q (q (q (w 0x7e61a982c283cb 0x15fa11ac5950ed9 0x154c25a85810732 0x1204214423b8842) (w 0x193c00c823a849b 0x8f411c8487098a 0x1afc13883930852 0x10cc3f38465002e)) (q (w 0x29211cc6450cce 0x1c7c27987a7070e 0x15cc44685fb0afe 0x1d1c06088290032) (w 0xd412e80e30672 0x2a420082670472 0x10cc3f3847108ca 0xdbc0ae814d06da))) (q (q (w 0x6a200cc5c90026 0x1fbc04c85db04ba 0x190c3938387031e 0x6437d863f0946) (w 0x1f9c238846504ce 0x5740a6836d0866 0x126c371801306de 0x146c27d40198a5e)) (q (w 0xd4c103862f0b1a 0x17ac1e484650af6 0x168c38482430dae 0x155c2ad829b053e) (w 0x63c0d285c90b9a 0x1ea41d587d704ba 0x2a4009836b0fc6 0x1ec2574099806a)))) (q (q (q (w 0x10a420d848101be 0x10040a386450c4e 0x15dc2d8407b8726 0x11602283b4814b) (w 0x20e2060c13706b9 0x1b5a06fc58d057a 0x1b1209bc0130e76 0x109a0a6c2990536)) (q (w 0x72a0aec42b0882 0xfec3d2418f8ffe 0x28e05187428353 0x35c1ec8005071d) (w 0x1f415f83bb0d0a 0x12c43e484e90eb6 0x200c22183fd073a 0x14940ae814100d6))) (q (q (w 0x1234072874b0efa 0x1b3a072c14f01ba 0x15c415f80a90a2e 0x95c0358221098e) (w 0x1fac0a0858b017a 0x12343be88030886 0x3960a780e50026 0x506035877f11d1)) (q (w 0x576373822b0d9d 0x57200fc8f7003d 0x1ac20aec0e50026 0x129c05e822502aa) (w 0x37417382a5058a 0x163429083c50b1e 0xda404c415591be 0x192c30d85650032)))))))) (q (q (q (q (q (q (q (w 0x1b8c01a84dd0852 0x1bcc0aa86bd0092 0x16342408523073e 0x100405480dd0b1e) (w 0x6607286e70866 0x1b8c24084290971 0x13e409787130c5e 0x1ac417a817d0326)) (q (w 0x11cc238860b036a 0x6ec2f9845f08ca 0x15dc42c829b014a 0x63c00c83530dae) (w 0x4c37384010866 0x574054801701ca 0x51c1f64019829e 0x14a435e83c50126))) (q (q (w 0x1b8c22489090252 0x237c2c684810392 0x1ac422f80a90b1e 0x10cc2ca87e708e6) (w 0x1bec26c807a8093 0x4dc09788590dc6 0xd4c3ff816d0dae 0x117c00b804906b2)) (q (w 0x16543f384730d62 0x69413d40498866 0x1af411a845d0c2a 0x11c402486f300b2) (w 0x4c37a85950fce 0x2a407286e70866 0xb640a7801902ba 0xea421540138626)))) (q (q (q (w 0x1cbc0354019884e 0x47c03b811a8093 0x9a4285853280b3 0x24e0c5859a80f7) (w 0x2663e787210e39 0x172a052c3a5067d 0x132a072c33304b6 0x7140d5411f8262)) (q (w 0x4be14c85f68253 0xdc209bc43b1189 0x21220a7c15b062a 0x119c1b6836f0292) (w 0x9840b241498b2a 0x6dc0cd415584de 0x6f4406879082bb 0x5b60d18299059e))) (q (q (w 0x5f63848715105d 0x15c427084e906e5 0xbf20c5c2e9088e 0x1dfc0a0858f027e) (w 0xbf41118300827f 0x64e26e8452831f 0x2242053c0a70b85 0x68c0f1419b8a46)) (q (w 0x6ae0ef81c2834b 0x11d43a3884902b1 0x1daa0acc89d08ce 0x9f41bf41c389d2) (w 0x15c43ef80ed019e 0x6c46e40ed85de 0x7261a183788037 0x18c1c985dd0355))))) (q (q (q (q (w 0x21140088071006e 0x38c070805f0482 0x242c15d87fb055a 0x1c440da85fd0b5e) (w 0xa6400b86390c82 0xe3a008c0c50152 0x1092011c02307b6 0x108431740378926)) (q (w 0x15fa02fc8c7043a 0x15fa031c5810b06 0xdc2070c2f70e6a 0x1d5a071c15b0622) (w 0x6ae1c0837b068e 0x22c20e5c01d0111 0x77e44e85d30842 0xb220f1c8af049d))) (q (q (w 0x1ddc07442078c1e 0x87617781c281d3 0x122110c17b1021 0x12611083430646) (w 0xaa2110c34306f5 0x167a111c29b0616 0x1542112c31d0a16 0x9b407142398aea)) (q (w 0xcbc13587ce81c7 0x11a43b0423b8662 0x166426a8736847b 0x90e057818c8483) (w 0x77a127c8850e15 0x81a0efc88b03c2 0x126c23d41e18692 0x94604e862e840f)))) (q (q (q (w 0xbf212dc2771101 0xbea133c00907d6 0x16342c782670426 0x99e2ca86f88427) (w 0x227423a86fb04a1 0x134c34d861508ce 0x209a066c595019a 0xbb43f24251806a)) (q (w 0x9c61a1858c84d7 0x1bca13bc3430b1d 0x12ec1ce427b89c2 0xa7e25d839e8513) (w 0x1bca152c5230de5 0x12ec29642bb89a2 0x75625d81d485b3 0x1bca183c4e50de5))) (q (q (w 0x12ec308431589ce 0xce626386f28663 0x1bca1a3c4bb09e1 0x14ac37941cd839a) (w 0xd9626486f286c7 0x1bca1b4c7ed0de5 0x1764379436b901e 0xe2645d86f286e7)) (q (w 0x1bca1ccc8c90de5 0x1e24379439d8eca 0xe8e3c686f2873f 0x1bca1d2c4bb1131) (w 0x107437941fb83f6 0xeae25d89048753 0x1bca0d9c1b30de5 0x12ec10843ad9072)))))) (q (q (q (q (q (w 0xed648386f28423 0x1bca01dc03b0de5 0x37c37940f181e2 0xf2637486f281bf) (w 0x34a0cdc19b0de5 0x1ff441040d38976 0x15743dd43db8c0e 0x1f142c243e98aae)) (q (w 0x1c0438f869507db 0xc7c1f482af0bf6 0x16421f9c473015a 0x1c2a207c5250696) (w 0x11220ec0a1063e 0xd42022c4ed07f6 0xb3c38543518636 0x83c05b813c8857))) (q (q (w 0x5bc3d8413d8012 0x64a0b7c2210392 0x19942d585e3097e 0x1f5c2f985f902be) (w 0xa6416d80170856 0x57e26e81bd006a 0x64e0da86650db5 0x17f40fa809d0309)) (q (w 0x14e431741858622 0x2274233847502b2 0xcd419981850d36 0x9940d240cd819a) (w 0x6963bb858e830b 0x1dfc12487ff06b9 0x162c2a180c9028a 0xa942c540c98b1a)))) (q (q (q (w 0x50c22380da8393 0x1bfa0fac0fd01e6 0x33c00d42218616 0xc7c23985868623) (w 0x2b423987e88883 0x117620a829e88a7 0x11ee1eb83d10775 0x1dda1d1c27d0745)) (q (w 0x121e44f83790302 0xb0a21bc181086d 0x12410944a783aa 0x4940aa404991d6) (w 0x15dc38b80e103ca 0x12be065877a8427 0xd72074c8eb01d1 0x16341cc8571057a))) (q (q (w 0xa9413d82bb0752 0xaf645b85f28577 0x20a444680af0729 0x174c44e86a6872b) (w 0x1c5425181d70842 0x5ba25ac3130df6 0xc743c3416f8642 0x12ee177876a8973)) (q (w 0x9ec1c488f90ae1 0x112622486ec897f 0x1bb20bfc17f0dd9 0x113437644438886) (w 0x5e60bc86ec889b 0x1bb223bc4770dd9 0x123437643f187e2 0x122e24586ec891b))))) (q (q (q (q (w 0x1bb2248c4910dd9 0xfdc376448f891e 0xfe61fc86ec87ef 0x1bb21fec3fd0dd9) (w 0x12a4376444b8896 0x5ce0b986ec8953 0x1bb20b8c1710dd9 0x60c3764187830e)) (q (w 0x12ce25986ec8307 0x1bb2256c4ad0dd9 0x126c24c44b18962 0x114624d84508933) (w 0x62223cc49b08f1 0xb4423041898936 0x6ae16f81aa88c3 0xa9a21bc2eb086d))) (q (q (w 0xd4c05242a785a2 0x105e2b08416814b 0x1221b3c2cd06cd 0xb5c07140498686) (w 0x94626e825081c7 0x382229c31f08a5 0xb4400840e18aee 0x6fe2b181be8023)) (q (w 0x52224dc5950969 0x16540ac41498632 0xc661fb854882b3 0x12c225ac48d10d5) (w 0xa52263c3f9030e 0x18ec157406980d2 0xd1214ac0a905b6 0x6540ea44c9830e)))) (q (q (q (w 0x1004218840c832b 0xcdc0388166881b 0x12743d982a70e72 0xaac2f987110186) (w 0x11fa038c0170536 0xe401540c38b32 0x59e03283108057 0x163a153c44d0ae1)) (q (w 0x15dc39142ab891a 0xa400382288623 0x16e02d83e1071a 0x752114c8a91059) (w 0x61c035433790ae 0x208c2a2417382e6 0xa0e14187a4830f 0x15c224ec75706fd))) (q (q (w 0xe72268c4ef0892 0xe6424c44d38656 0x159c23644d58392 0x21ac248818688db) (w 0xff43ff41878a42 0x13a418c44e18b1a 0x123422184248633 0x974199836c89cb)) (q (w 0x97644588af0b7a 0x1f4a0e0c4a30381 0xc7409b44e7802e 0x164c23f44ed85b6) (w 0xc1e18384ba88ff 0x7aa25dc44b1039 0x1dfc1aa835702ea 0x7ae19280b10cf6))))))) (q (q (q (q (q (q (w 0x13c60c183f90961 0x1ffc3bf82570181 0x1aa060c58b0b1e 0x70402f44f387f2) (w 0x5c4035405f8e2a 0x1fe411041718306 0x5f20e0c6d70d86 0xf40d644f988e6)) (q (w 0x1040c180fa807b 0x7343bc8288835b 0x1eb437382e50f36 0x1b9c22381cd8dce) (w 0x165c438823c89f7 0x114014823689ff 0x8de28d84188053 0xdfc1bc817f0651))) (q (q (w 0x7b447383f28833 0xf0c16c41ed833a 0x109424087948a2f 0x14a60b9837e8a47) (w 0xb72295c7210c11 0x12442c7452d82b6 0xb8c1a4882d04fa 0x152e34e85fe8a73)) (q (w 0xeda273c1bd09cd 0x4438643b78a0a 0x2274317454f8876 0x11d418f8467013a) (w 0x8e01183ba813b 0x18ba1e5c4710795 0xe6a233c5730aea 0xa440444471891a)))) (q (q (q (w 0x51424c41818302 0x58408541458b1a 0x12cc24884f28217 0x3f20b0c173095a) (w 0x3e2225c44b0e9a 0x322025c0f70096 0xe64152854304fa 0x14840a2886a8193)) (q (w 0xe041a6875681f3 0x9e41bc414586f6 0xbac0a2802f0696 0x69626381a4828b) (w 0x14942a382490b19 0x18603086c28493 0xb0a13cc35505f5 0x144c0c344c78ffe))) (q (q (w 0x208c40c847c830f 0x11f624884590b12 0xe7415d82530791 0x12443ab425384f6) (w 0xc8619086c28577 0xf2629084e1030d 0xa941c484710b15 0xa1e14386c288e3)) (q (w 0x23ac1cc83a30751 0x23ac29443a384f6 0x138628b84988753 0x10a20a1c14310cd) (w 0xe4c0da8665097a 0x21842a644bd8ac2 0x199426184c10a36 0x219a260c5630e22))))) (q (q (q (q (w 0x12c2068c0d105c2 0x12140f844f382e2 0xaee15d858e83e3 0x8ea28bc0130d3d) (w 0x17b434a8209118e 0x3415885f90e02 0x165c1898001001e 0x3e2cb823a8003)) (q (w 0x18c2ba846d1161 0x231c007833b0413 0xdb41b8815103ba 0x1c0434a85970626) (w 0x17a4000829d0552 0xdb40d185bb0b7a 0x165c1b88151115e 0x6131831305ae))) (q (q (w 0x21ec2ce857500c5 0x16d42d985b7053a 0x341e6850700a6 0x68c2f682190436) (w 0xaa42348782801b 0x8fc00686970bf2 0x22bc1b6814f0346 0x98c18982d70b2e)) (q (w 0x8bc19d40018002 0x22bc1b685fd0f3e 0x186c2cb837102a2 0x822006c263062e) (w 0x3e2cb8317118e 0x88a029c0130d51 0x14ac3e1406390f2 0x1e420a7c50b063a)))) (q (q (q (w 0x13ca104c50b0972 0x10c1dd421987ee 0x1b4063422387f6 0x195c0da8416818f) (w 0x56c0e784a10aaa 0x8f20e7c59708de 0xe4c1ed423b8b2e 0xd141bc429d8862)) (q (w 0xc5e47581728563 0xdfa04ec7150139 0x23c07e433b805e 0x4cc08f408f81f6) (w 0x47e10586c281f7 0xffa105c4c10be5 0x113425884ad07a2 0xf3604f85a0868b))) (q (q (w 0xf6e28781a108cd 0x1b0a04dc09b017d 0xc9c36140bf864a 0xa0614086c2864b) (w 0x1b0a193c5150d85 0x85c19443ff8a26 0x8ce11986c28653 0x1b0a0d7c217035d)) (q (w 0x8c4361422d845a 0x65e0cb86c28463 0x1b0a149c2170525 0x83c361427f84fe) (w 0x17602e86c2841f 0x1b0a236c2170a31 0x834361427584ea 0x15602a86c2841b)))))) (q (q (q (q (q (w 0x1b0a02bc0570d85 0xd3c36143418682 0x128639586c2869f 0x1b0a25cc7f10d85) (w 0x204c36144f39046 0x143e3fa86c28a0f 0x1b0a289c6250d85 0x19f436143df87be)) (q (w 0x14663d886c28a2b 0x23ca295c84d0d85 0x43c3614543842e 0x2de05b86c2821f) (w 0x29215ac2b50d85 0x4a436140a5842e 0x96e12d86c28253 0x1b0a2a6c84b0d85))) (q (q (w 0x63c361427384e6 0x4f609e86c2831f 0x1b0a024c2170091 0x85c034416f82de) (w 0xa0e14186c280d3 0x1b0a0c3c1870d85 0x85c0e041eb83d6 0x16e02d86c28383)) (q (w 0x1b0a10bc2170831 0x11f4361403d807a 0xf261e486c28833 0xa72029c0530db9) (w 0x21fc073429d89ba 0xe9c21240e78b9e 0x11f62c986f4884b 0x6a4022802911e9)))) (q (q (q (w 0x624228802980ca 0x228443e83a50eea 0xd241d1882d11d6 0xb8c135828d03c2) (w 0xcda022c6dd0d9e 0xe8c0a182c311d6 0x240c3ef858f1142 0x6261a482e30386)) (q (w 0x163a0d4c009094d 0x6a443380d90286 0xe6c3ae83890a4a 0x3660c4834905c6) (w 0x9e1a482e3004d 0x8440ca833f0515 0x20942c783eb0586 0x233403b834905c6))) (q (q (w 0x1d74292853b0906 0x35413e882d1166 0xb8c433802705c6 0x8a2013c02704f6) (w 0x36429280ed005e 0x1141a480270eba 0x9e36e86cf05c6 0x8b4022c8370d79)) (q (w 0x15a4047802d00ea 0x36c00481b1042a 0x2441e240778566 0x85411640918172) (w 0x2600481b101ab 0xf8404885690095 0xe3402284a1040e 0x1dc0c0802d0072))))) (q (q (q (q (w 0xd0c1a687770dc6 0xbbc274802f06fe 0x16c048404584f6 0x44c01082070652) (w 0x114017807501e6 0x1ddc2c486e300ee 0x71c1bf8343069a 0x14ec29e802f090e)) (q (w 0x9ec29085250a7e 0x352010c4e905de 0x3cc05c8025000e 0x3e2004c00901b6) (w 0x842a240258786 0x1ddc00480810a92 0xbbc017837f069a 0xa1c0cb83250566))) (q (q (w 0x21743544009804a 0xc2c00480218dce 0x116c1e740098dae 0xc8428381390932) (w 0x26143800904ee 0xbe1c480f10735 0x1ac2022c2ef0675 0x121c14b804b864a)) (q (w 0x10ac143811d05de 0x11202dc2cf045e 0xa1402d404591d6 0x12fc275833080b7) (w 0x16c367407785de 0xcac03b83490d7a 0x12fc2438303008a 0x47438e404585de)))) (q (q (q (w 0xb543cc86010df6 0x1b5c150832b0d52 0x16e1a486cf0686 0x11a408e880709c5) (w 0x140c1fe83c507fe 0xdcc1e985470116 0x16c152827b005e 0x1b5c3bb804503b6)) (q (w 0xe1c209402f8686 0x1c4438f8443037e 0x1b8c2f985fb0dce 0xa408e88630456) (w 0x10b41d183a50616 0x1af4176826b016a 0x1b436782a1005e 0x1ddc1a4834b0dae))) (q (q (w 0x114354832b0686 0x7fc0f681fc8053 0x233403e80850d62 0xdfc47588e3085a) (w 0xa4176826b09d6 0x11140af86e2805f 0x9c44380210ab2 0xde41d185290606)) (q (w 0x1af401486a906be 0x11408e842d005e 0x94422286e280b7 0x17e406285ab0dce) (w 0x201c18e872d09ee 0x1af40de829905b6 0x124c2a786e680ef 0xa92040c58f0916)))))))))) (q (q (q (w 0xf1403083d300ee 0xb8c2b786cf0102 0x114354806700b6 0x186014881b005e) (w 0x216152827b07a5 0xfc41ea80e90011 0xc9c017825b0a92 0x51c3ee83168013)) (q (w 0xde41bf80350606 0x24274856f0dc6 0xb6c014829900ee 0x11401786bd0d52) (w 0x103a004c08500c2 0xb8c29c805b0952 0x16e1af80270d9e 0x16c04080090789))) (w 0xa440d80450d52 0x13 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11806353092075116109833),(1,1992401498842247389205),(4,132505715351728),(6,130869798934398673006993449),(7,8276164049437382952264801284653101),(8,1535775857283883033),(9,532505),(10,49851485795126144171606686325478227984),(11,119),(12,999917328266731670),(13,534850550051423522048869318800),(15,8892375593003985010825),(16,963853889651048503),(17,8560262142083443302536),(18,132506923483233),(19,132497661231158),(20,132504104722608),(21,59243416382305122873606277),(23,132504104599721),(24,693273020434064475570141560849),(25,792320314938127971692275228719),(27,120411020517574),(29,1085497266528657510),(30,70124486732194070666453036),(34,132504104599705),(36,1085473625686368301),(37,106115556016156),(40,742798178566701107933872422941),(41,1573016),(42,79724056453164),(43,86321394720812),(44,8117414155484147122321),(46,86321126219820),(47,15385971736531767328813),(49,576511333798182948),(52,1080961228623568941),(56,1764728109978788117810550879232020),(57,29017208250474767954706456),(60,4847934164736783998128963763961916),(61,111225898279995991730429997),(64,120409274376217),(66,132504909906022),(71,7969822190145161552008),(73,1623493643914495279108),(74,968376734759198867),(76,576511333798182932),(77,84628054252212832490905608),(78,1032535084774992898328967323677),(81,186922815430681),(82,842273746505121837),(83,12544200349671623958533),(85,56826413320329801267052684),(91,102815277228076),(93,15973671008),(95,103916399468588),(96,122058676904080),(97,911158025053409143213663985712),(99,51510526041099964084247447710111875076),(100,132506990739558),(102,316946804609808439998262091805),(104,118210453495961),(105,131957435752551),(111,1071967224649408614),(112,38689611003644221059383322),(113,96718788444613292190933021),(114,96718788228417969417740333),(115,21269940085032042213910587688192516116),(116,132505581133968),(119,130856313667743),(125,1396168115045720095),(133,871548477452536442068228644881),(135,4219248810406530738278445800792108),(142,1245205),(143,102816082649132),(148,55617339971801877559967788),(150,427414925790639929054041973843213276119063),(151,576527826271264797),(154,7969822189595405746312),(155,576514082644361241),(157,1787953793560887300),(158,981888085410471980),(159,132503769145488),(160,132503701799056),(161,1004408832125231263),(162,106115489931417),(164,940931148091764649225638838301),(166,12483739699),(167,34155733486825529573482532),(169,693273020434028447872634224648),(170,279803465496464117335333240856),(172,7708107965167330155565514410410013),(174,90170892574759),(176,8117540280465586765920),(177,19344510362924130330935312),(178,29015916919841163728584720),(179,534850550051491080441796223129),(182,3837386668332997255209),(183,869297544768987180),(184,95668317397088),(185,106114550341728),(188,88521223381088),(190,15385161068809510420500),(191,106113677893728),(193,88520954880096),(194,89464680084048367879266342),(195,1085496716771983404),(197,132505581052057),(198,427414925547189111669880154970466612822020),(199,855786745417121836),(201,8376927351593282970459234346778646),(204,186923486994461),(205,132503702003814),(207,905319193217540233),(208,14648101933999959719940),(210,999917878022512736),(211,1387141674337411077),(213,869298094457823392),(214,65288783422201560281784416),(215,11275640877),(217,109963445084262),(218,3383639),(220,16624242828372074685399044),(221,27808540847421602652422164),(224,1711499812279418925),(225,132504641536153),(228,16175054950),(229,62870636617056572025176197),(230,972878136168620118),(231,255044968012298241844965810205),(232,4722659250933640568873),(234,783718705347706983),(235,1387144423384997924),(236,12215189561),(238,1842025578270933025),(239,7708107969702573033189584887283767),(240,106115154387097),(241,435582699274288473782469351228505009143826),(242,316949526279345084549934022688),(245,842259452249923628),(247,11068532868722635128873),(248,846786653761943454492775669791),(250,552176874824317378440274788488),(251,119997251083868315559845929),(252,102816686727334),(253,100616656617574),(260,38690127742159666295447588),(261,93393356951906683617468454),(262,129204361715756),(263,102815814148140),(264,94019519832167),(265,11693273237768874890141957574759571847533010583576),(267,58337681396924564881801261),(268,72845971959038166925779040),(270,132504641609881),(272,208915800096827),(273,72846340893919642593206417),(274,38689795660253736099749929),(275,3800421132487614603289),(279,1387141674270302249),(280,8707709972990349377580),(281,8707709976288884260908),(282,96718234826099057001693225),(283,72237155108660020049657878),(284,576510785988558868),(285,1711421189077303355),(286,1711438233655017531),(288,18777313062001057206856291759597944864),(289,427414925547189111669880154970466612846610),(292,132506722107567),(294,1540353675020132425),(295,38689020824927452464078868),(296,732891635790277066021579030553),(297,1085477474245492838),(301,1085497268139057196),(302,8032626523360409320044445078839337),(303,1085497817022472350),(307,11806425149670295011373),(312,15973490875),(313,97318121750572),(314,106114751782956),(315,14899749051),(316,103366643802282),(317,16175145062),(318,132504104607902),(319,106114751733804),(320,97318121644076),(321,8892393607402762870828),(323,132504104607788),(324,13423403111),(329,7084346957107299483693),(330,279796513988538404327186006041),(331,1387141674337493021),(334,2089303612808252273784930924118057),(335,14362927207),(337,38689611161285602723700773),(338,16175194214),(339,127555698106464),(341,14429962336),(344,7121289990349184696464),(346,66497856761726133561499692),(349,869299193566797920),(350,11400619310692883283990),(352,414379548256698387),(356,100616656593040),(364,1080995317913337959),(366,106389641527147772022104096),(380,186923151458323),(387,110513871855718),(392,3984911084076289949716),(394,15637749862),(396,1085497266058690656),(400,106115557187628),(403,132507057627180),(404,103916332351533),(412,131407277514854),(414,106115422937254),(416,842273746169495596),(418,72543740432054374196445280),(419,1080992017096704103),(423,846779546565206060),(424,11363446575725979869204),(433,16040452198),(434,131407277252710),(435,169329153204253),(436,132506722025574),(437,1085481872895901798),(452,16174858342),(453,1387144422713827369),(458,14648101936199721361426),(459,15384998937021754146836),(460,16174538854),(462,16174792806),(463,1071984269093052518),(465,132505715351654),(467,15637995689),(468,8892199942722040496224),(469,131952670482535),(470,130855373946982),(471,12885368857),(473,65289669023569476798447748),(474,15637200936),(475,6896299072637254107306087214784537),(478,4132561623150479638572),(484,1085496715094261804),(485,1531283802595893268),(486,3320567072149603573781),(489,1085498367650930864),(493,93091826500291727731081220),(495,8154384221869138329644),(500,3984911099469519806484),(501,122606016749714),(502,114860497135799237289148436),(504,132505178579040),(505,59379533774877),(507,132505178546272),(508,114912455172192),(510,132505178087520),(511,132507057872940),(515,316948316947814208184924028988),(518,1531274456679915540),(523,103366958029716727928602697),(524,72846008875038813715169324),(526,1387139475246915609),(527,2892085),(528,208915799957564),(530,1049460773465284777),(532,1540287703718486089),(539,7969862727489610219665),(544,208915800096797),(545,14564384864),(548,14564270176),(549,60755643707594021924831328),(550,14563876960),(553,396361850943848477),(558,13355507799),(560,169328817659929),(563,26576117836),(566,130307833036845),(568,132504573755488),(570,14020102018899137495069),(571,121509793472608),(572,121510666272865),(573,8560284664479895593096),(574,16107184225),(575,111225344855152483302449200),(581,14967070816),(582,14967038048),(583,122609976205408),(584,14966579296),(588,1004422578033639521),(589,15385093499969545363497),(590,7121298997547499782302),(593,169328817668115),(597,4381530368342878032642343640907921),(598,999920078052130912),(599,842274297670213779),(600,999917878492004448),(601,990910679237263456),(602,132506923491424),(604,66497856761725583470239788),(605,60755311598650549368684640),(606,15237479035876762378313),(607,132503500431462),(608,124825428261887042159829030),(611,101167352037520),(612,869299743725199456),(613,1396149973103861782),(614,122607426191521),(615,279256165936996374),(616,110513268007008),(617,16174071871),(618,1085487371325849697),(624,594283460402916228907601289313),(625,486439341250609172),(626,14430027872),(627,11437445227251558064150),(630,576514081637605401),(632,8191327256757740380256),(633,132503030710316),(636,15385161066608607862804),(637,100616656592982),(638,8892375600152220139696),(639,240188176162211199331531718715),(646,292766415063269396),(647,56826413396897592673140780),(648,96718234970215894344990737),(649,71333523232270393587933228),(650,842273746974957612),(651,92369177813032),(652,106114751643692),(654,4103511359879034376755540657262827694165557272),(657,35893517094520459362274192357614878800),(659,119997251061348117996970002),(661,869298094457749548),(662,106389641527147772022104093),(672,31435871654547253774065702),(673,105560699969581),(677,2408773157177645744268708732156247053407780872),(678,7121289990349184565292),(679,53332152868889),(687,14056968488198980911154),(702,15385161077605872107540),(717,1623493642814782324740),(722,220459195646028),(723,224853215133712),(724,4722803369420922322964),(725,3481897),(726,3449173),(732,869299193969320086),(734,217706389553168),(735,220455168622608),(736,17282053251296826103403107055718154262),(741,96718788228421268019740717),(742,3514649),(743,871548477452536442067221741593),(744,3219739),(745,1711438234728898620),(747,12987084341976450203673),(758,3481901),(759,3547437),(763,576527826271223837),(766,3547445),(769,3449143),(770,792320313167218022068265607200),(771,2089320948503085798947426310479913),(772,14020034462157290307644),(773,3383611),(781,3547457),(784,1787970838340345860),(789,131403519107230),(791,217710416576588),(793,3481969),(798,110512261234745),(804,3514711),(814,3514721),(823,855787295843983507),(832,316949526648428601305979125810),(835,4169455102500127776798),(837,117659959255191),(840,3984933617468998950941),(874,12886425661),(892,96718788444595699803684909),(893,3416373),(896,3449141),(898,905320293467455641),(899,3800475185030400983044),(900,3416405),(901,1387141674337493012),(904,3383607),(906,3416445),(911,3514709),(915,1387141674337452057),(920,208915799695389),(921,29319698121939888919429140),(923,871543943390394556651951104032),(927,125733007899171268701061152),(935,88520954478656),(937,208915397443613),(941,12819243169),(942,15973490871),(944,1711438233319473211),(951,1433767),(952,855784545856987280),(953,12987016787981637386272),(955,12953575568),(956,13490266265),(957,102816686727318),(959,12819325072),(960,94905178138069340432818202),(965,1387144423317897252),(967,824254399589310608),(968,1387139474911502372),(969,1711438233655009309),(971,4169256927073489313837),(975,1387141124581597225),(976,119859250946199),(980,84627500849882925092773908),(981,968378385838825625),(987,316949526464006203162092863536),(988,38690127647601668454318100),(997,34156139337722495504719897),(998,1711438234393255995),(999,208915799965755),(1000,4722915975356337324052),(1002,1387144423317897236),(1012,27808540847421602451046420),(1020,16107020333),(1021,12618104419557713690646),(1023,12819292304),(1027,11274657829),(1028,7121289990347640987785),(1037,16175161534),(1039,14832853182),(1046,869295895434625184),(1050,732894658104826098746225098777),(1056,93393356740225405496360968),(1064,316932297315487606013555933216),(1066,6004063715513162569001918573912100),(1077,16175161566),(1079,53175488824961706233567976411357397023),(1082,1531274456679522324),(1089,819742003801809029),(1090,11400664348888247271444),(1091,436894247858659353),(1094,218255809880082),(1095,35666780080896968118288404),(1096,15973441719),(1097,38690127625075422503608340),(1098,402930215322636887600629709570932679712806),(1099,12618104422856315822150),(1102,1711438234729144380),(1109,32040113316027771239383056),(1116,127557778612377),(1130,15385070996815083929636),(1141,16174817455),(1143,38689020824927452061270036),(1144,4722780862417834639380),(1146,15906414724),(1150,1818687),(1152,131954817966121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076657,get4 s2076657 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076657 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xd421e854b0dcd 0x5c3718289044e 0x6f414c811d05b6 0x2404083c5010a) (w 0xa440d80450d52 0x131202dc02f0d7a 0x221c1c886670ab2 0xc741d8846911aa)) (q (w 0xc9c1ec8161100e 0x152428d85250a06 0x13a41f784fd07a6 0xf1404281bd00b6) (w 0x5c014881b0102 0x1af400486a905b6 0xea2004c045005e 0x2401386cf05c6))) (q (q (w 0xab2004c02906be 0xb6c12885e10df6 0x1b3c08e82990d52 0x9ec1d185708053) (w 0x50c0b686ce805f 0x1ddc35e84dd0b1e 0xa4413e8287051a 0xbe017800904b2)) (q (w 0xe2415280ef0735 0x1af44038028808b 0xdd413e8287008a 0xbb417782e30742) (w 0xa63718009005e 0x82017c35f004d 0x12401786d70612 0x1244074828706ee)))) (q (q (q (w 0xa443bb827d0b1e 0xbe014821d0012 0xdec1818021004d 0x1244014821d005e) (w 0x1ddc074858f099a 0x23ac004829104fa 0x1134029400986be 0x11dc1e240218012)) (q (w 0x12cc25884590832 0xb0c263818307fa 0x11dc05686b0804f 0x122c22f83c5111e) (w 0xff425884b30902 0x1dbc0b8816700d6 0x9e00b83c9004e 0x6c29f853b0a25))) (q (q (w 0xcb40bc858d0dae 0xa7405e86b10656 0xa640de85c108a6 0x67440380270d9e) (w 0x10c4200839305ae 0x2427586dd00a6 0x84238857109ae 0x6f410581d68037)) (q (w 0xaf43c5402985ae 0x7e416386d7017a 0x1b3c0138541036e 0x10c4189801b0052) (w 0x14c26b80170726 0x84238857109d6 0x1b9c00486dd05ae 0x1b8c238828909ca))))) (q (q (q (q (w 0x842b884eb0d7a 0x8627586bc8037 0x1af2013c00900a5 0xa600d802705e2) (w 0x163c47e80c70efd 0x6d4214848101f6 0x1aa017c2990e22 0x10c43034045841a)) (q (w 0x120424686e70d9e 0x151a024c32b0962 0x5c43ad82570ad6 0xa400486dd0092) (w 0x1134238801b05d2 0xfc41e240498dc6 0xa7436740498092 0x1dfc0a686e700b7))) (q (q (w 0x14940b884b107fa 0xcac01b848b0b16 0xff40228500806f 0x17cc1c5818707fe) (w 0xe4c14c81bd0982 0x148426e86e70d9e 0x1244358491096a 0xb2c00486dd006e)) (q (w 0x1b8c144801b05d2 0xde014844d08e2 0x130c33586490851 0x1b9c28d84810726) (w 0x6f4155858d0b1e 0x6c17480170d9e 0xa423886e309ba 0x6e0048053006e)))) (q (q (q (w 0x12cc111847b071d 0xd740a0819f000e 0xe643b781d30eb6 0xa941d6839d06d6) (w 0xba43bc83f70012 0x6c27484490ae2 0xee4246829e800f 0x862014c04309e2)) (q (w 0x1c014806b0922 0x13a41fb82490892 0x30425840078036 0x35a014c06b0922) (w 0xa7c00c8005057e 0xc641dc83bb11ea 0x163c258875b00fa 0x19400385710392))) (q (q (w 0xfdc27482490052 0x16004801b0892 0x20c1dc829f06d5 0xa9406f403780fa) (w 0x1fc17983b9053e 0xdc25984fd051e 0xa4002848d0916 0xfdc2b88249000e)) (q (w 0x2400d84e90892 0xec12f84d4800b 0x1e152839f06d6 0x14c07a80970b51) (w 0xa7c21183830b2e 0xc3c40383b90776 0x1b7414784f300fe 0x13a403280070012)))))) (q (q (q (q (q (w 0x8c044401b800a 0xa60cf80528047 0x19c004801b0046 0xf1200dc4e900ca) (w 0x152424983d90a42 0x20c01b83bb0a8e 0x6e274801b00fa 0x8c47a80eb1105)) (q (w 0x8e1dd80650a92 0x184c38884cb0d9d 0x165c011825906da 0x6405e82bf0626) (w 0x1b741dc83bb053e 0x1c2b882cb0012 0xcac00284e900ca 0x24014801b0b1e))) (q (q (w 0x9a003c06500ce 0x1e2a003c007089e 0x27c30d85fd03c6 0x165c11d80990d36) (w 0xfaa00cc4690626 0xd042c7801b820e 0x1ffc00c86d7031e 0x48c36e82f30a2e)) (q (w 0x2fc00d40238596 0x1dfc09f818f0b1e 0xcb435b401b89e6 0x1a6c30d836d0032) (w 0xa62cb83130476 0x8c174801b0dae 0x1400486dd0596 0x48c12c8283000e)))) (q (q (q (w 0x6e274854909e6 0x6c011c1c300a5 0x24011401b8012 0x63430286b68047) (w 0x2bc04f878b0032 0x264305861b0bfa 0x8ec234868f0d36 0xa6c2cb85770052)) (q (w 0x1ac01bc1230053 0x9c3bc82e90492 0x1b5c36a80230596 0x13a400280090dba) (w 0x12541e24023800e 0x1dfc0a0803b8b1e 0x6c1ff83270046 0x7c1d8401b800e))) (q (q (w 0x1de422782930772 0x13a4124801b0012 0x5042c78497053e 0x9c003877f073a) (w 0x140c2cb8220803f 0x1c0414986950a92 0xb2c403878b0492 0x1b5c01381c30ef2)) (q (w 0x1b74003801b003e 0x1e27480050012 0x1e2c38086950475 0x201c00280090dba) (w 0x50440d803a8037 0x6c36b801f8efe 0xfec00486dd0626 0xb2c3bc800707de))))) (q (q (q (q (w 0x494014401b8386 0x165c2bb80e103ca 0x96c2c685030656 0x53401b806b0a4a) (w 0x6c00f86d70626 0x70c3bc82e90596 0x13a400280090dba 0x9c00383ef07f6)) (q (w 0x6e05f8058800f 0x16ac30b800103d1 0x98c3c885f90e02 0x90c1b740018346) (w 0xcb40eb824f06da 0x15dc2cb829b059a 0x17f430d868f0c16 0x1a542d682f90d36))) (q (q (w 0x7e23483050476 0x106c24284b70005 0xe4c21484bd0fa2 0x15c437384d70802) (w 0x7c36782e90316 0x15dc11d868f036a 0x9c06e82530b2e 0x1c3718439002e)) (q (w 0x1b7436b8305000a 0xe14383401f8012 0x1f4427f80af013e 0x15dc23484070d02) (w 0x5c12983930b2e 0x1400386e30872 0x1b7436b83050536 0x111c37384010012)))) (q (q (q (w 0x72200fc027003e 0x1164195835300b6 0x17cc2934023903e 0x13741e384bd08ce) (w 0x154c2ab84d5078a 0x2a014c415004a 0x7ac05f80b7056a 0x13740644037820a)) (q (w 0xdc000846d09ae 0xc4c01483bf0046 0x9c0028415004a 0xb5c00f80070dc6) (w 0x27c2ab80090dba 0x6a011c0ad0d62 0x163c47e877f03a2 0x137421183688037))) (q (q (w 0x1d400080f509ae 0x5d402c8119017e 0xb5c00d84970282 0x1374269401b8b2e) (w 0x165c16b800103a2 0x405f84b88003 0x1b7400d81010282 0x1c37180050012)) (q (w 0x6e00f8027088e 0x22408283f508f1 0x13cc0ba8039022e 0x2c02e80ab0282) (w 0x9600080bf016e 0x8c37380950036 0x1b7404b80ad0d62 0x1b8c01380050012))))))) (q (q (q (q (q (q (w 0x6e2ab801f000e 0x155400d83130e65 0x1c37184390aae 0x2436e82d7000a) (w 0x2ac25c81408037 0x2c059805d004a 0x1ac40f580bf016e 0xb5c2cb85f70002)) (q (w 0x9c00280090dba 0x6c00f80070dc6 0x2f40db82368003 0x7e444886e709ba) (w 0xba40c5819b0ef6 0x9c00082990d9e 0x600f80070dc6 0x126422d80a50079))) (q (q (w 0x7142c7828f0016 0x7e41a982c9019e 0xef200dc4af0ef6 0x16041c283db09ea) (w 0x18e4347840b0b0e 0xb04057802f0be6 0x6c36782cd049e 0xc4c23484070802)) (q (w 0x12fc37383930b2e 0x1af401082f11172 0x1b8c21c801f0002 0x1429780090dba) (w 0x600b8027000e 0x165c2bb84690d01 0x16182829b002e 0x3a003c23f03dd)))) (q (q (q (w 0xb44038400983ba 0xe54317400f8152 0x128c21085d3113a 0x7e2d386548037) (w 0x11fa010c30d0ec1 0x5fc358402389be 0x9940d18050804b 0xc7c37d809c804f)) (q (w 0x99428580228053 0x6e38a801a8047 0xbe14d85770411 0x3f407b80410f1d) (w 0x437a403782e2 0x56419a81488073 0x185c34a803308ea 0xf60bc86b08077))) (q (q (w 0x1822021c2ef02dd 0xe4c0c9404588d2 0x1460a385ce8093 0x1b3c136849b0e7d) (w 0xfa43f440598dea 0x16e05484330802 0x17bc00680070b95 0x182446a869b0c2a)) (q (w 0x142c134859508d2 0x1bec02f40078346 0x541f28534801b 0x562de823f048a) (w 0x8ba02fc2ed0939 0x44804061863a 0x19e170844a80cb 0x12cc240845f111d))))) (q (q (q (q (w 0x48435840718962 0x164403c837e80eb 0x127c2528481028e 0x1b4101816280ef) (w 0x1dc195877705ea 0x1b5c1948577021a 0x127c095848104ee 0x1a64305865d0ee6)) (q (w 0x10e41f386090d1e 0x1fe43bc86e308d2 0xa6417580dd06be 0x164c0a281e10d9e) (w 0x15dc29140778dea 0x1b5c1d3843907ce 0x1c1419088b90dc6 0x1b740ce814504fe))) (q (q (w 0x1b3c14c8367055e 0x66437384fb088e 0x1a6c34a85fd0b5a 0x2b423785930c12) (w 0x1944095848880f3 0x19742d28773093e 0xf9c44986990472 0x1b8c2bb87930872)) (q (w 0x51419087790dae 0x1414056846f0b26 0xee203cc0790a12 0x7340fd804708ba) (w 0x1b3c35e844f09de 0xf8c086836701c6 0x221430a86590ee6 0x11bc37a859302fa)))) (q (q (q (w 0x1f636e815b00a6 0x8840aa84630d0d 0x1a3c1b7836d0b02 0x2062bb85950c26) (w 0x9e2041c55f0afd 0xa430a4085823e 0xa616b859901c6 0xdc407280730a69)) (q (w 0x142c30b86790076 0x22e05f86b08113 0x7a048c32d056d 0x100420484890216) (w 0x4ec154401f8806 0x2204ac1a70946 0x16f404a87010d2a 0xccc14c83350a22))) (q (q (w 0x1bd4134830f06e2 0x1bd204ac5970002 0x25400085970df2 0x1bd42cc800c812b) (w 0x25418786150002 0x27621a8736812b 0x11ac14b841f0a59 0x16540ef409f8626)) (q (w 0x6e37d801a814b 0x644197801f0009 0x2bc0c6859b06da 0xa6c04c80630032) (w 0x186c347860b0aee 0xbe41f3849f0d36 0x54434a85ad0872 0x8f434c865d05ba)))))) (q (q (q (q (q (w 0x1f42002c4690626 0x19341028489079a 0x3fc2ea85d10b7e 0xd8417b82f508ae) (w 0x42c17c8151000a 0xf9c21c82dd093e 0x182c23485770536 0x197434a85ad0d1e)) (q (w 0x16189823d0d32 0xea00fc2cd0129 0x165418983670e02 0x2443cb80928077) (w 0x1154284812c8123 0x18c3c087cd0572 0x165400b832d0aee 0x17cc30587110532))) (q (q (w 0xc4c0eb87010d2a 0x1bc00481648127 0x99c10f8851066a 0x17b414c801304d2) (w 0x185c01986950bf2 0xc4c2ca81d70e02 0xae404687808013 0x5c388860b0122)) (q (w 0x15dc19682990626 0x183430182b88067 0x2041b7886f024e 0xcb42bb80330c26) (w 0x16540098313002e 0x3430a40338532 0x1be2ca831304ce 0x11f2040c0c30a39)))) (q (q (q (w 0x10f4053408d8002 0x25616784e68123 0xda013c31b004d 0xb4420e403785ca) (w 0x462198010814f 0xd12055c30b0621 0x158402440b58002 0x2de169825c8093)) (q (w 0x3a05cc435039d 0xc74006400f8026 0x2fe167849a801b 0x1ac2060c1030d61) (w 0x44435840c58202 0x32608286b0818f 0x1ac2058c0b10d61 0x5dc35840d58646))) (q (q (w 0x3660ba86b081af 0x1ac206dc17b0d61 0x2cc35840df822a 0x17602e86b08167) (w 0x1ac202bc0570d61 0x5a435840e182d6 0x3a608d86b081c7 0x1ac2075c1190d61)) (q (w 0x43408440ed822e 0x3c6086832881df 0x3d63b8835900d5 0x110c24684250ae1) (w 0xfc05980fc81f3 0xd40a987a8807f 0x32417f40fb887a 0x3fe045820f027a))))) (q (q (q (q (w 0x2242080c0d305f5 0x3bc18041038a36 0x41e24684ac820b 0x8ca084c3490b1d) (w 0x1541ee83d10396 0x4d406c80f480ab 0x34c08240f581fa 0x22c06282fc820b)) (q (w 0xdec13a81728217 0x1464158410d86f2 0x36e2a680e101b6 0x43202ec05d0015) (w 0x422088c54d0992 0x120408441138916 0x460088874822b 0x4208bc51b0eb9))) (q (q (w 0x124402f40118152 0x2a63bb837e80bf 0x163c1be84910a31 0x22c36e80250686) (w 0x8d405f86148233 0x2a08dc2cd0626 0x3f404781218166 0xbc413980410a1e)) (q (w 0x1ac02b811b0d7a 0x1bd4195835706aa 0x113401e808b0002 0xed2047c0130d52) (w 0x1af417885710202 0xd8a080c44d0002 0x1b429b806b0756 0xcd4199816500e6)))) (q (q (q (w 0x16405f811b0cee 0x124408081db04da 0x23c2c6858f0a36 0x1bd42ca83130116) (w 0xacc00986a90002 0xd9202cc119059a 0x15c417d82c301a6 0x1b3c174889106a6)) (q (w 0x4c354844d00b2 0x166000808b0232 0x2f4221848d084d 0x1aa400784cf0dce) (w 0xd3428c838105de 0x9429586cf0616 0x163a036c32b0096 0x1aa400786e7091e))) (q (q (w 0x4341be82ef0a32 0x14ac367830b00da 0x1b636b804b004a 0x17cc232860b0259) (w 0x2bc3ea850d0132 0x24c10980330a12 0x15dc14d82cd0236 0xce2ca80130616)) (q (w 0x165411a801b0c29 0x2c4094800a80e7 0x113401b80410166 0x1ca01bc06b05d2) (w 0xd6401b86bd05ae 0xcac01986cf06b6 0x1aa418580010dea 0xcb401940418026)))))))) (q (q (q (q (q (q (q (w 0xfc0cf83b28067 0xd1c14f83c107f2 0xd9416c806b006e 0xb0c2c680cf04aa) (w 0xba43d58571058a 0x1bd402080330d9e 0x1aa4226803d0002 0x1b5c03686dd0026)) (q (w 0x30402e403380b2 0xde04580e900ea 0x1b9a01fc66f0241 0x1b3c28c854f092e) (w 0xd0c2c7852b06fa 0xeda020c0430d52 0x15f41cb86bd0796 0x196416582ed0e12))) (q (q (w 0x38431585d706f2 0x47421d8041028e 0x163c24080430d52 0x11a4025834304e2) (w 0x437a8033011a 0xdec1a685188083 0x12c06b82ef0702 0xb2c06d86ce80b3)) (q (w 0x164354813708c2 0xc2c3e7869b0bfa 0x12c04680410dae 0x10636e803308d2) (w 0xf7c02a820f0015 0x3b406480c108f2 0x7da025c05700ea 0x2dc052869b0bfa)))) (q (q (q (w 0x1b3c35e80bf0c2a 0xc4c04682e905e2 0x437a80130d52 0x1af4140804a80ab) (w 0xd5c1aa807300d6 0x10418980330656 0x111c34540598116 0x3b403f80fd01e6)) (q (w 0x15e04580570096 0x11e4035811f07bd 0x17604580c9018a 0x7d2036c08b05f9) (w 0x91c2c88231003a 0x15c02e806b0496 0x31c06280c10116 0x1b4064847907ba))) (q (q (w 0x1ac087802a803b 0xf4400e834f05f6 0x31c23c800b07ae 0x1b406480c1018a) (w 0x4c3548059006e 0x10402a80010dea 0x7607f808b0066 0x7405980b10015)) (q (w 0x10400986a901fe 0x11c00c86bc803b 0x182c30d80fd10de 0x1a3c34d8097089e) (w 0x1411e80990dc6 0x7436b829b0aee 0xcc046846900aa 0x10400986a90626))))) (q (q (q (q (w 0x21200ec0010dea 0x364071806b0116 0x10400986a9003a 0x96438286bc8057) (w 0x186c43783710032 0x1a3c34d819d0c16 0x1411e80630dc6 0xc4c019808d08d2)) (q (w 0x1bd402080130d52 0xa6c00e81470002 0x6601586d70aee 0x1dc413980d90095) (w 0x14541a9810b007e 0x4c35480330116 0xb3436782d70d7a 0x3d200ec0410032))) (q (q (w 0x1b8c04b844f008e 0x1b5c2bb80050fa2 0xc4c019808d003a 0xb3436784fb0596) (w 0x1af401c80130d52 0x16020801905ae 0x201c03082651081 0x1ddc10b40198d7a)) (q (w 0x35400c843703e6 0x3dc26b802d1012 0x1422682a701fa 0x1bd436e82ef01ae) (w 0x201c0a740198002 0x642348077003b 0x1418e80010dea 0x86a00cc6cf0dba)))) (q (q (q (w 0x6bc132818502ba 0x142c18e86bd100e 0x12b412686e68057 0xe9c06f86e309ca) (w 0xac0a28779062a 0xbbc22682a709ae 0x2c400580d7000a 0x6d4005c6dd0166)) (q (w 0x17e42f685ab0be6 0x1418e80970e16 0x43fc402d8072 0xb404684690b0e) (w 0x25c38587010d2a 0x1b3c002831d0032 0xcd426b80808033 0xdc407285710dc6))) (q (q (w 0x19dc17884bb00de 0x2400688070c2a 0x1bd43fc82690b2a 0x1418e8001089a) (w 0x64367803d01ba 0x7e00f86ce8013 0xcd42c6851b0111 0x9a42ca82670656)) (q (w 0x185c18e80010dea 0x2404b870b0e02 0x1418e8019003e 0xbea004c0dd0d9e) (w 0x1b9a00cc34301aa 0x2ac007845f020e 0x80422480190dae 0x99414a821b0dc6)))))) (q (q (q (q (q (w 0x1b7401286bd100e 0x17e42f6811d0026 0x1aa418e82990e4e 0x1400087f90dea) (w 0x7e06a837a8033 0x41a016c0250686 0x1b5c00786e70886 0x10f41f6845f005a)) (q (w 0x6417684d10dc6 0x1b7401280010ff2 0x17ec38f811d0026 0xa6439387010d2a) (w 0x3e3548005063a 0x1aa4007808d026d 0x1b3c002831d0012 0x10dc0f980a88013))) (q (q (w 0x1ddc02f400f81fa 0x2c406f84ab095a 0xa9c1d384e5001e 0x40a28077089a) (w 0xb4436e86a901ae 0x2416582cd03b2 0x263678005063a 0x1b5c33b810300f5)) (q (w 0x1654017801b09ae 0x113417486f50ae2 0x1af4004831d0002 0x4c3548005100e) (w 0x122c3d0400f8dba 0x2c25680f701d6 0x1bd4012835f089a 0x24171802d0002)))) (q (q (q (w 0x15c426b88548017 0x1aa441a86e30892 0x1614026845f0016 0x16ac2f68695043e) (w 0x17cc2fc8701036a 0x99436b85770f3e 0xb8c37a87f9005a 0x201c35e831d0002)) (q (w 0x240078349000a 0x147c09980808017 0x1ec44b826706e2 0xe4c30a86450cee) (w 0x6cc00684d70862 0x9a42ca85710dc6 0xe422687f90ef2 0x1418e80170002))) (q (q (w 0x2c17284fb0026 0x3e36e80530012 0xd2416f82bb06fd 0x2c0078019804a) (w 0x35c00f400b8012 0xba437a80070dba 0x1aa436b83530002 0xc7423484ed00c6)) (q (w 0x1af4005808d0012 0x52003c005100e 0x17bc0d381a10b6a 0xb0434d81f10bfa) (w 0x150c30482670a22 0x1b74200842f0ff2 0x78427d80010072 0x185432286770d52))))) (q (q (q (q (w 0x5c234800d026e 0x2340048005063a 0x122003c0070016 0x1dec16180bd036e) (w 0x15dc3db400b86a6 0xdfc06a82590dae 0xb7c002831d0356 0x37c033400d8012)) (q (w 0x21c03f83470966 0xb0c125806b06ca 0xd243ae806906f6 0x11342b880d7105a) (w 0xb6c35480090596 0x1c00082d70dba 0x14ca007c0050d7a 0x1b8c18384db022e))) (q (q (w 0x11434b86330046 0x1fe4132800f011a 0x1b7435480010dea 0xc7435e82d705b6) (w 0x3e0038009000a 0x40c005867500f5 0x1c40988002802b 0xf8c25b841b082e)) (q (w 0x1a3c3db8083036a 0x1b5c0e0829b0aee 0x135c2188393002a 0x15c420086e30366) (w 0x1fe42ca854309a2 0xf422680010072 0x1b741d786a909f6 0x1418e80170032)))) (q (q (q (w 0x1c16580090566 0x2c36b4003801e 0x1edc33a80158aee 0x10d40d984d90186) (w 0xb2c18e86e307ce 0x1aa427d8003011a 0x43fc8009075e 0x1c36e80390a86)) (q (w 0x23ba00cc005001e 0x100404b83e90546 0x11c07a8469085e 0x43fc8019089e) (w 0xc741d786a909f6 0x1c1658009000a 0x66001808d001e 0x15f4006865900a1))) (q (q (w 0x10fc1f384d908d2 0x1b8c3fc81b3023a 0x1aa431e80010072 0x1400c81e10692) (w 0x23400780070012 0x165406640038006 0x1b3c01c82d7063e 0x1636e86bd0006)) (q (w 0x122c065810506c9 0x163c16282c30922 0x26419586d70b1a 0x165423980ad00e6) (w 0xba422686f50ae2 0xb5c001831f0002 0x1b7400280130d52 0x15dc09740058d7a))))))) (q (q (q (q (q (q (w 0x1e00180430dae 0x1b9c36b848d04ed 0x17ec38f80a30e62 0xc05387010d2a) (w 0x1b3c00280070d52 0x1a54220400983b2 0x2403087f90e02 0x436786bd0006)) (q (w 0x2ec19c84e48013 0x417782a7068e 0x6e429881e6801b 0x24404d803107da) (w 0x1aa401a843d01f6 0x19420686e7001a 0x1bd400286bd0dc6 0x2b423980090002))) (q (q (w 0x16ac2fd871f0b9a 0xa5c38086950bf2 0x1b3c001831f03b2 0x2f42988894801b) (w 0x136c0de80950156 0xbbc02183070dae 0x437a835f0e9e 0x12340d2400f8892)) (q (w 0x3c35480110dce 0x1c442d5800d0892 0xa5c05685f30bf2 0x1af4001831f08e6) (w 0x240ec86cf000a 0x119c31084108013 0x87c0138555009e 0x1c7c2f686950ea6)))) (q (q (q (w 0xe8440387f904ca 0x242fd85f90e02 0x11cc14b80ad001a 0xc18f80010dea) (w 0x260ec86cf0d7a 0x1462006c48d0211 0x1d3c2dc882d019e 0x1b5c0dd84330d52)) (q (w 0xd7c18f81110642 0x2b423982e30692 0x3437384010006 0x752007c009000a) (w 0x135c3ae82550056 0x15c4371833d060e 0x1b5c35485e10bda 0x23542fc842d0862))) (q (q (w 0xd441f984e300b6 0xc7c00788070ff2 0x437a82e30d7a 0x1b9c00180ad08e6) (w 0x3e0028009001a 0x3bc108830101e1 0x33c06583650a32 0xb0c2dc81130eba)) (q (w 0x1d3c153882d06f6 0xb8c00782db0d52 0xd241af86bd0006 0xea002c0050012) (w 0xe40018009859a 0x2d405e81ac801f 0x10a41c984810ff6 0x113415381b5062a))))) (q (q (q (q (w 0x10c435486390e9e 0x3e43738011081a 0x134423980ad0dc6 0x5c00786dd05da) (w 0x3e36780050006 0x10c444980150c71 0x14c2ca84fb081a 0x2b4239831f0dba)) (q (w 0x223a008c4d90006 0x1b9c21e8393022a 0x440f0800d0d52 0x1b8c0d98473015a) (w 0x5c01c82e709a2 0x1600780050006 0xe2006c3210dad 0x1435e86dd0052))) (q (q (w 0x52c244400f8006 0x2234252849f0c9e 0x23c43e88659080a 0x15dc27c82390f72) (w 0x10c36b80ad0872 0xf9c112800f063e 0x194001846f0dc6 0x23400086f50d7a)) (q (w 0xb6c0734011800a 0x4435481570142 0x14237808d0dc6 0x437a86bd0006) (w 0x14237801c8023 0x560ec86cf0006 0x1c00bc1370d51 0xc7c36781d9002a)))) (q (q (q (w 0x3c0018005011a 0x138200ac0010dea 0x1d7408480cf04aa 0xc1c06885b90586) (w 0x6617183490002 0x6435482db026d 0xc18f8011002a 0x3c35e8005011a)) (q (w 0x1404f8002801f 0x2e2008c6e30072 0x141413782611156 0x1a4412081b30a12) (w 0x4436784fb086a 0xc0ad846f063e 0xf9c36e80130d52 0x1400780390dc6))) (q (q (w 0x2c01086d68023 0x19640d9871509b2 0x13ec21a809d0cae 0x1b8c00882cd0d9e) (w 0x140ad846f011a 0x3c17880390006 0x2e36e80130d52 0x10bc27d80090d9d)) (q (w 0xe400580ad00fa 0x14001831f0002 0x1b7400986a9001e 0xc7c03b80068013) (w 0x3c002808d0006 0xc18f80170002 0x1e0048005011a 0x1c36781e1002d)))))) (q (q (w 0xc002808d063e 0x1e2003c009001e 0x14001831f00ee 0x3c00480390002) (w 0xde4010800c8017 0x1fe432c827f0e2a 0x1b3c3e585cf0692 0x18f40ab82d10dc6)) (q (w 0x401c800b0d52 0xc7c00480070596 0xc002846f011a 0x1e) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  intro h50 h63 h89 h105 h113 h123 h124 h125 h128
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R (R (R u121 (R (R (R Z2945 u89 89) u105 105) u113 113) 121) u123 123) u125 125)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u26 := (R (R (R Z4028 u50 50) u90 90) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u42 := (R (R (R Z4134 u50 50) u106 106) u114 114)
  have u62 := (R (R (R Z4156 u50 50) u114 114) u126 126)
  have u127 := (R (R (R Z4157 u50 50) u63 63) u114 114)
  have good : Claims4 f s2076657 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1023,(R u57 (R u42 Z2067 42) 57),Z3574⟩,⟨(R u71 Z367 71),Z1220,Z2382,Z3833⟩,⟨Z628,(R (R Z1499 u89 89) u125 125),(R (R Z2748 u113 113) u125 125),Z628⟩,⟨Z801,(R Z1658 u128 128),(R u62 (R Z3181 u58 58) 62),Z801⟩⟩,⟨⟨(R u65 Z66 65),Z1103,Z2205,Z3635⟩,⟨(R u26 Z452 26),(R u57 Z1248 57),Z2458,Z3943⟩,⟨Z704,Z1528,(R u127 Z2834 127),Z704⟩,⟨(R u26 Z869 26),Z1818,Z3321,(R u26 Z869 26)⟩⟩,⟨⟨Z184,(R u7 Z1146 7),Z2254,Z3715⟩,⟨Z497,(R Z1388 u89 89),Z2618,Z4002⟩,⟨(R u71 Z748 71),Z1582,(R Z2906 u128 128),(R u71 Z748 71)⟩,⟨Z935,(R u101 Z1892 101),Z3388,Z935⟩⟩,⟨⟨(R u7 Z305 7),Z1191,(R u42 Z2330 42),Z3764⟩,⟨Z569,Z1426,(R u124 Z2678 124),Z4106⟩,⟨Z778,Z1612,(R u57 Z3013 57),Z778⟩,⟨Z991,Z1957,Z3509,Z991⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1049 u5 5),(R u42 Z2124 42),Z3579⟩,⟨Z386,Z1224,(R (R Z2408 u39 39) u63 63),Z3861⟩,⟨(R Z647 u69 69),(R u26 Z1505 26),(R u62 Z2767 62),(R Z647 u69 69)⟩,⟨Z806,(R (R Z1735 u33 33) u50 50),(R u127 Z3257 127),Z806⟩⟩,⟨⟨(R u65 Z71 65),Z1120,(R (R Z2220 u105 105) u123 123),Z3654⟩,⟨(R u42 (R u26 Z456 26) 42),(R (R u26 Z1310 26) u58 58),Z2468,(R (R Z3954 u50 50) u114 114)⟩,⟨(R u7 Z713 7),(R (R Z1551 u90 90) u126 126),(R u127 Z2847 127),(R u7 Z713 7)⟩,⟨(R Z887 u50 50),Z1846,Z3333,(R Z887 u50 50)⟩⟩,⟨⟨(R Z188 u67 67),(R u71 Z1163 71),(R u124 Z2266 124),Z3722⟩,⟨(R Z514 u3 3),(R (R Z1393 u89 89) u123 123),Z2627,Z4038⟩,⟨Z761,(R u127 Z1586 127),(R Z2911 u128 128),Z761⟩,⟨Z948,(R u37 Z1910 37),Z3433,Z948⟩⟩,⟨⟨(R u71 Z330 71),Z1197,(R u62 (R u42 Z2341 42) 62),Z3789⟩,⟨Z576,(R u124 Z1430 124),(R u124 Z2690 124),Z4142⟩,⟨Z785,Z1626,(R u124 (R u122 Z3092 122) 124),Z785⟩,⟨Z996,Z2031,Z3519,Z996⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1058,(R (R u42 Z2142 42) u58 58),Z3613⟩,⟨(R u65 Z418 65),Z1228,(R u127 Z2418 127),Z3874⟩,⟨Z687,(R u26 Z1512 26),(R Z2776 u50 50),Z687⟩,⟨(R u1 Z821 1),Z1765,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R u1 Z821 1)⟩⟩,⟨⟨Z158,Z1127,(R u42 Z2225 42),Z3666⟩,⟨Z467,(R (R u26 Z1314 26) u58 58),(R Z2486 u128 128),(R (R Z3974 u50 50) u114 114)⟩,⟨(R u7 Z723 7),Z1556,Z2874,(R u7 Z723 7)⟩,⟨(R (R Z914 u90 90) u114 114),Z1865,Z3351,(R (R Z914 u90 90) u114 114)⟩⟩,⟨⟨Z267,(R u71 Z1171 71),(R Z2271 u106 106),Z3754⟩,⟨Z529,(R u26 Z1397 26),(R (R Z2642 u113 113) u123 123),Z4045⟩,⟨Z768,Z1591,(R u57 Z2922 57),Z768⟩,⟨Z961,(R u101 Z1933 101),Z3443,Z961⟩⟩,⟨⟨(R u7 Z339 7),Z1205,(R u62 (R u42 Z2346 42) 62),Z3816⟩,⟨Z581,(R u124 Z1440 124),(R Z2696 u114 114),Z4149⟩,⟨Z791,Z1632,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z791⟩,⟨Z1003,Z2051,Z3545,Z1003⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1097,Z2193,Z3618⟩,⟨(R u26 Z443 26),(R u57 (R u26 Z1239 26) 57),(R Z2430 u103 103),Z3878⟩,⟨Z700,(R u62 Z1516 62),(R (R Z2804 u114 114) u126 126),Z700⟩,⟨(R u65 Z849 65),Z1799,Z3284,(R u65 Z849 65)⟩⟩,⟨⟨Z178,(R u7 Z1135 7),(R u42 Z2234 42),Z3707⟩,⟨(R (R Z491 u90 90) u106 106),Z1364,(R (R Z2511 u33 33) u50 50),Z3984⟩,⟨(R u71 Z740 71),Z1565,Z2885,(R u71 Z740 71)⟩,⟨Z919,Z1869,Z3382,Z919⟩⟩,⟨⟨Z288,Z1182,(R u101 Z2304 101),Z3759⟩,⟨(R Z541 u67 67),(R u26 Z1406 26),Z2653,Z4071⟩,⟨Z772,(R u127 Z1597 127),(R u57 Z2926 57),Z772⟩,⟨(R Z969 u67 67),(R u101 Z1937 101),Z3469,(R Z969 u67 67)⟩⟩,⟨⟨(R u71 Z363 71),Z1213,(R (R Z2376 u106 106) u126 126),Z3828⟩,⟨Z596,(R Z1494 u89 89),(R u37 Z2719 37),Z596⟩,⟨Z797,(R Z1654 u128 128),(R u62 Z3166 62),Z797⟩,⟨Z1019,Z2055,Z3568,Z1019⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1025,(R u57 (R u42 Z2070 42) 57),Z3575⟩,⟨(R u71 Z368 71),Z1221,Z2383,Z3837⟩,⟨Z631,Z1500,Z2753,Z631⟩,⟨Z802,Z1712,(R u62 Z3182 62),Z802⟩⟩,⟨⟨(R u65 Z68 65),Z1104,Z2214,Z3642⟩,⟨(R u42 Z453 42),(R u26 Z1299 26),Z2460,Z3945⟩,⟨Z705,Z1529,(R u127 Z2837 127),Z705⟩,⟨(R u26 Z875 26),Z1822,Z3322,(R u26 Z875 26)⟩⟩,⟨⟨Z185,(R u7 Z1148 7),(R u124 Z2255 124),Z3716⟩,⟨Z499,(R (R Z1389 u89 89) u123 123),Z2619,(R (R Z4011 u50 50) u114 114)⟩,⟨(R u71 Z749 71),(R u127 Z1583 127),(R Z2907 u128 128),(R u71 Z749 71)⟩,⟨(R Z940 u3 3),(R u101 Z1901 101),Z3390,(R Z940 u3 3)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1193,(R u62 Z2332 62),Z3769⟩,⟨Z570,(R u124 Z1427 124),Z2679,(R (R Z4108 u50 50) u114 114)⟩,⟨Z779,Z1614,(R u57 Z3014 57),Z779⟩,⟨Z992,Z2011,Z3510,Z992⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1051,(R (R u42 Z2138 42) u58 58),Z3589⟩,⟨(R u1 Z389 1),Z1225,(R u127 Z2411 127),Z3866⟩,⟨(R Z651 u69 69),(R u62 (R u26 Z1507 26) 62),(R u62 Z2768 62),(R Z651 u69 69)⟩,⟨(R u1 Z814 1),(R (R (R Z1759 u97 97) u106 106) u114 114),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R u1 Z814 1)⟩⟩,⟨⟨Z87,Z1123,(R (R Z2222 u105 105) u123 123),Z3661⟩,⟨(R u26 Z457 26),(R (R u26 Z1311 26) u58 58),(R Z2482 u128 128),Z3963⟩,⟨(R u7 Z714 7),Z1553,(R u127 Z2850 127),(R u7 Z714 7)⟩,⟨Z891,Z1849,Z3335,Z891⟩⟩,⟨⟨(R Z190 u67 67),(R u71 Z1165 71),Z2267,Z3724⟩,⟨Z522,Z1394,Z2630,Z4042⟩,⟨Z762,(R u127 Z1588 127),(R u57 Z2919 57),Z762⟩,⟨Z950,(R u37 Z1911 37),Z3434,Z950⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1199,(R u42 Z2342 42),Z3791⟩,⟨Z578,Z1437,(R u124 Z2691 124),Z4143⟩,⟨Z787,Z1627,(R u124 (R u122 Z3093 122) 124),Z787⟩,⟨Z998,(R Z2033 u39 39),Z3521,Z998⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1072 u69 69),(R (R u42 Z2143 42) u58 58),Z3614⟩,⟨(R u65 Z424 65),Z1229,(R u127 Z2420 127),Z3875⟩,⟨Z695,(R u62 (R u26 Z1513 26) 62),Z2783,Z695⟩,⟨(R u1 Z830 1),Z1773,(R u62 Z3278 62),(R u1 Z830 1)⟩⟩,⟨⟨Z160,Z1128,(R u42 Z2227 42),Z3668⟩,⟨Z477,Z1341,(R Z2487 u128 128),Z3976⟩,⟨(R u7 Z725 7),Z1558,Z2881,(R u7 Z725 7)⟩,⟨(R (R Z915 u90 90) u114 114),Z1866,Z3372,(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z1172 71),Z2276,Z3756⟩,⟨Z535,Z1399,(R (R Z2644 u113 113) u123 123),Z4046⟩,⟨Z769,(R u127 Z1592 127),(R u57 Z2923 57),Z769⟩,⟨(R Z964 u67 67),(R u101 Z1934 101),Z3445,(R Z964 u67 67)⟩⟩,⟨⟨(R u7 Z343 7),Z1209,(R u62 (R u42 Z2348 42) 62),Z3823⟩,⟨Z593,(R Z1441 u90 90),(R u37 Z2706 37),(R (R Z4153 u50 50) u114 114)⟩,⟨Z794,Z1633,(R u62 (R u57 Z3110 57) 62),Z794⟩,⟨Z1015,Z2052,Z3563,Z1015⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1098,Z2194,Z3619⟩,⟨(R u42 Z444 42),(R u57 (R u26 Z1242 26) 57),Z2435,Z3879⟩,⟨Z701,(R u26 Z1517 26),Z2806,Z701⟩,⟨(R (R Z859 u89 89) u113 113),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3317,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z179,(R u7 Z1137 7),(R u42 Z2236 42),Z3708⟩,⟨(R (R Z492 u90 90) u106 106),Z1365,Z2594,Z3991⟩,⟨(R u71 Z742 71),(R Z1579 u63 63),Z2886,(R u71 Z742 71)⟩,⟨Z922,Z1870,Z3384,Z922⟩⟩,⟨⟨Z289,Z1184,(R u101 Z2317 101),Z3760⟩,⟨(R Z545 u67 67),(R u26 Z1408 26),Z2654,Z4072⟩,⟨Z774,(R u127 Z1598 127),(R u57 Z2927 57),Z774⟩,⟨Z970,(R u101 Z1938 101),Z3488,Z970⟩⟩,⟨⟨(R u71 Z364 71),Z1215,(R (R Z2378 u106 106) u126 126),Z3829⟩,⟨Z597,(R (R Z1495 u89 89) u125 125),Z2722,Z597⟩,⟨Z798,(R Z1655 u128 128),(R u62 Z3172 62),Z798⟩,⟨Z1020,Z2056,Z3569,Z1020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1034,(R u57 (R u42 Z2074 42) 57),Z3577⟩,⟨(R u71 Z369 71),Z1222,Z2389,Z3853⟩,⟨Z635,(R u26 Z1501 26),(R u62 Z2755 62),Z635⟩,⟨Z803,(R u42 Z1723 42),(R u62 (R Z3183 u58 58) 62),Z803⟩⟩,⟨⟨(R u65 Z69 65),Z1107,(R (R Z2217 u105 105) u123 123),Z3651⟩,⟨(R u26 Z454 26),(R u26 Z1302 26),Z2461,Z3952⟩,⟨(R u7 Z707 7),Z1534,(R u127 Z2841 127),(R u7 Z707 7)⟩,⟨(R u26 Z878 26),Z1830,Z3324,(R u26 Z878 26)⟩⟩,⟨⟨Z186,(R u7 Z1149 7),(R u124 Z2257 124),Z3718⟩,⟨Z503,(R (R Z1390 u89 89) u123 123),Z2620,Z4034⟩,⟨(R u71 Z751 71),Z1584,(R Z2909 u128 128),(R u71 Z751 71)⟩,⟨Z945,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3424,Z945⟩⟩,⟨⟨(R u71 Z320 71),Z1195,(R u62 (R u42 Z2335 42) 62),Z3784⟩,⟨Z571,Z1428,(R u124 Z2681 124),Z4140⟩,⟨Z780,Z1616,(R u57 Z3015 57),Z780⟩,⟨Z994,Z2025,Z3512,Z994⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1053,(R (R u42 Z2140 42) u58 58),Z3593⟩,⟨(R u1 Z398 1),Z1226,(R u127 Z2414 127),Z3868⟩,⟨Z652,(R u62 Z1510 62),Z2769,Z652⟩,⟨(R u1 Z817 1),(R (R (R Z1762 u97 97) u106 106) u114 114),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R u1 Z817 1)⟩⟩,⟨⟨Z141,Z1125,Z2223,Z3663⟩,⟨(R u42 (R u26 Z459 26) 42),(R (R u26 Z1312 26) u58 58),(R Z2484 u128 128),Z3965⟩,⟨(R u7 Z716 7),Z1554,(R Z2855 u103 103),(R u7 Z716 7)⟩,⟨Z902,Z1850,Z3337,Z902⟩⟩,⟨⟨Z247,(R u71 Z1167 71),(R u124 Z2268 124),Z3752⟩,⟨Z523,(R u26 Z1395 26),Z2639,Z4043⟩,⟨Z764,(R u127 Z1589 127),(R u57 Z2920 57),Z764⟩,⟨Z952,(R u37 Z1915 37),Z3437,Z952⟩⟩,⟨⟨Z334,Z1200,(R u62 Z2343 62),Z3792⟩,⟨Z579,(R u124 Z1438 124),Z2692,(R (R Z4147 u50 50) u114 114)⟩,⟨Z788,Z1628,(R u124 (R u122 Z3094 122) 124),Z788⟩,⟨Z1000,Z2048,Z3531,Z1000⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1075 u69 69),Z2170,Z3615⟩,⟨(R (R Z436 u89 89) u105 105),Z1231,(R u127 Z2424 127),Z3876⟩,⟨Z697,Z1514,Z2795,Z697⟩,⟨(R u65 Z840 65),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u62 Z3279 62),(R u65 Z840 65)⟩⟩,⟨⟨Z161,Z1129,Z2228,Z3670⟩,⟨(R (R Z489 u90 90) u106 106),Z1359,(R u57 Z2499 57),Z3980⟩,⟨(R u71 Z736 71),Z1559,Z2883,(R u71 Z736 71)⟩,⟨(R (R Z916 u90 90) u114 114),Z1867,Z3375,(R (R Z916 u90 90) u114 114)⟩⟩,⟨⟨Z285,(R u71 Z1174 71),(R u37 Z2285 37),Z3757⟩,⟨Z538,Z1402,(R (R Z2646 u113 113) u123 123),Z4050⟩,⟨Z770,(R u127 Z1594 127),(R u57 Z2924 57),Z770⟩,⟨(R Z966 u67 67),(R u101 Z1935 101),Z3446,(R Z966 u67 67)⟩⟩,⟨⟨(R u71 Z361 71),Z1210,(R u62 Z2349 62),Z3826⟩,⟨Z594,Z1469,(R u37 Z2708 37),(R (R Z4154 u50 50) u114 114)⟩,⟨Z795,Z1637,(R u62 (R u57 Z3111 57) 62),Z795⟩,⟨Z1017,Z2053,Z3564,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1100,Z2201,Z3620⟩,⟨(R u26 Z446 26),(R u57 (R u26 Z1244 26) 57),Z2439,Z3881⟩,⟨Z702,(R u62 (R u26 Z1518 26) 62),Z2810,Z702⟩,⟨Z864,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3318,Z864⟩⟩,⟨⟨Z181,(R u7 Z1139 7),(R u42 Z2238 42),Z3710⟩,⟨Z493,Z1372,Z2615,(R (R Z3993 u50 50) u114 114)⟩,⟨(R u71 Z745 71),Z1580,Z2891,(R u71 Z745 71)⟩,⟨Z926,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3385,Z926⟩⟩,⟨⟨Z290,Z1187,(R (R Z2325 u105 105) u125 125),Z3762⟩,⟨Z546,Z1411,Z2657,(R (R Z4073 u50 50) u114 114)⟩,⟨Z775,Z1600,(R u57 Z2928 57),Z775⟩,⟨Z971,(R u101 Z1939 101),Z3505,Z971⟩⟩,⟨⟨(R u71 Z365 71),Z1217,(R (R Z2380 u106 106) u126 126),Z3830⟩,⟨Z598,(R (R Z1496 u89 89) u125 125),(R u101 Z2729 101),Z598⟩,⟨Z799,(R Z1656 u128 128),(R u62 (R Z3179 u58 58) 62),Z799⟩,⟨Z1021,Z2057,Z3570,Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1044 u5 5),(R u57 Z2076 57),Z3578⟩,⟨(R u71 Z370 71),Z1223,(R (R Z2406 u39 39) u63 63),Z3854⟩,⟨Z637,(R u62 Z1504 62),(R u62 Z2762 62),Z637⟩,⟨Z804,(R u42 Z1727 42),(R u62 (R Z3184 u58 58) 62),Z804⟩⟩,⟨⟨(R u65 Z70 65),Z1109,(R (R Z2219 u105 105) u123 123),Z3653⟩,⟨(R u42 Z455 42),(R u26 Z1305 26),Z2462,Z3953⟩,⟨(R u7 Z710 7),Z1540,(R u127 Z2843 127),(R u7 Z710 7)⟩,⟨(R u26 Z881 26),Z1843,Z3328,(R u26 Z881 26)⟩⟩,⟨⟨Z187,(R u71 Z1158 71),(R u124 Z2259 124),Z3721⟩,⟨Z509,(R (R Z1391 u89 89) u123 123),Z2626,Z4035⟩,⟨Z758,Z1585,(R Z2910 u128 128),Z758⟩,⟨Z947,Z1905,Z3432,Z947⟩⟩,⟨⟨(R u71 Z321 71),Z1196,(R u62 Z2339 62),Z3786⟩,⟨Z572,(R u124 Z1429 124),(R u124 Z2682 124),(R (R Z4141 u50 50) u114 114)⟩,⟨Z782,Z1620,(R (R Z3024 u60 60) u63 63),Z782⟩,⟨Z995,Z2028,Z3515,Z995⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1054,(R (R u42 Z2141 42) u58 58),Z3610⟩,⟨(R u65 Z415 65),Z1227,Z2415,Z3873⟩,⟨Z682,(R u26 Z1511 26),(R u62 Z2773 62),Z682⟩,⟨(R u1 Z819 1),(R (R (R Z1763 u97 97) u106 106) u114 114),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R u1 Z819 1)⟩⟩,⟨⟨Z155,Z1126,(R u42 Z2224 42),Z3665⟩,⟨(R u42 (R u26 Z460 26) 42),(R (R u26 Z1313 26) u58 58),(R Z2485 u128 128),Z3972⟩,⟨(R u7 Z722 7),Z1555,Z2859,(R u7 Z722 7)⟩,⟨(R (R Z912 u90 90) u114 114),Z1853,Z3339,(R (R Z912 u90 90) u114 114)⟩⟩,⟨⟨Z264,(R u71 Z1169 71),(R u124 Z2269 124),Z3753⟩,⟨Z525,(R u26 Z1396 26),(R (R Z2641 u113 113) u123 123),(R (R Z4044 u50 50) u114 114)⟩,⟨Z765,Z1590,(R u57 Z2921 57),Z765⟩,⟨Z958,(R u101 Z1932 101),Z3439,Z958⟩⟩,⟨⟨(R u7 Z336 7),Z1202,(R u62 Z2345 62),Z3808⟩,⟨Z580,(R u124 Z1439 124),(R u124 Z2693 124),Z4148⟩,⟨Z790,Z1629,(R u124 Z3098 124),Z790⟩,⟨Z1001,Z2049,Z3534,Z1001⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1076,Z2191,Z3616⟩,⟨Z440,Z1233,(R u127 Z2427 127),Z3877⟩,⟨Z699,(R u62 Z1515 62),(R (R Z2800 u114 114) u126 126),Z699⟩,⟨(R u65 Z843 65),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u62 Z3280 62),(R u65 Z843 65)⟩⟩,⟨⟨(R Z164 u3 3),(R u7 Z1132 7),Z2232,Z3689⟩,⟨(R (R Z490 u90 90) u106 106),Z1363,(R u57 Z2503 57),Z3982⟩,⟨(R u71 Z739 71),Z1564,Z2884,(R u71 Z739 71)⟩,⟨Z917,Z1868,Z3380,Z917⟩⟩,⟨⟨Z287,(R u71 Z1175 71),(R u37 Z2291 37),Z3758⟩,⟨(R Z540 u67 67),(R u26 Z1405 26),Z2647,(R (R Z4059 u50 50) u114 114)⟩,⟨Z771,(R u127 Z1595 127),(R u57 Z2925 57),Z771⟩,⟨(R Z968 u67 67),(R u101 Z1936 101),Z3449,(R Z968 u67 67)⟩⟩,⟨⟨(R u71 Z362 71),Z1212,Z2370,Z3827⟩,⟨Z595,Z1470,(R u37 Z2710 37),Z4158⟩,⟨Z796,Z1643,(R u62 (R u57 Z3112 57) 62),Z796⟩,⟨Z1018,Z2054,Z3566,Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1102,Z2203,Z3632⟩,⟨(R u42 (R u26 Z450 26) 42),(R u57 (R u26 Z1245 26) 57),Z2456,Z3940⟩,⟨Z703,(R u62 (R u26 Z1519 26) 62),Z2813,Z703⟩,⟨(R u26 Z866 26),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3319,(R u26 Z866 26)⟩⟩,⟨⟨Z182,(R u7 Z1143 7),Z2241,Z3713⟩,⟨Z496,Z1373,Z2616,Z3994⟩,⟨(R u71 Z746 71),Z1581,Z2892,(R u71 Z746 71)⟩,⟨Z932,(R u101 Z1891 101),Z3386,Z932⟩⟩,⟨⟨Z293,Z1189,Z2329,Z3763⟩,⟨Z551,Z1425,Z2666,Z4074⟩,⟨Z776,Z1606,(R (R u57 Z2929 57) u58 58),Z776⟩,⟨Z973,(R u101 Z1940 101),Z3508,Z973⟩⟩,⟨⟨(R u71 Z366 71),Z1219,(R (R Z2381 u106 106) u126 126),Z3832⟩,⟨(R Z621 u5 5),(R (R Z1498 u89 89) u125 125),(R u101 Z2742 101),(R Z621 u5 5)⟩,⟨Z800,(R Z1657 u128 128),(R u62 (R Z3180 u58 58) 62),Z800⟩,⟨Z1022,(R Z2060 u103 103),Z3572,Z1022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
