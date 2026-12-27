import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2292555 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874311) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540137507) (lf 128106595147913) (lf 132507192107241)) (node (node (lf 918828891648401540) (lf 11543273516) (lf 918828891648401540) (lf 918828891648401540)) (lf 95119232770189) (lf 132506252353737) (lf 140754603065566)) (node (node (lf 118208171548823) (lf 1597540) (lf 118208171548823) (lf 118208171548823)) (lf 8855234388183685070992) (lf 69825498701915) (lf 3309873)) (node (lf 1319071) (lf 12953542839) (lf 131957033582760) (lf 3211631))) (node (node (node (lf 10000343173) (lf 109961363914776) (lf 10000343173) (lf 10000343173)) (lf 8486322024707295297670) (lf 1794255) (lf 8892402629997261095088)) (node (node (lf 927837191354318982) (lf 109963377180726) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288719399) (lf 52232641372183) (lf 3326211)) (node (node (lf 87971199107208) (lf 131954818023496) (lf 87971199107208) (lf 87971199107208)) (lf 11437512781245968695318) (lf 9371950412022486253726) (lf 3440961)) (node (lf 53330676293657) (lf 864793395251757214) (lf 68726792478821) (lf 3408249))) (node (node (node (lf 1237127) (lf 10469531676) (lf 1237127) (lf 1237127)) (lf 1044931881915957412) (lf 14832771277) (lf 974903)) (node (node (lf 14027071633) (lf 117660227125306) (lf 14027071633) (lf 14027071633)) (lf 62125695688749) (lf 6510157849) (lf 3424531)) (node (node (lf 120409073901723) (lf 1695868) (lf 120409073901723) (lf 120409073901723)) (lf 11584825526706189451290) (lf 1013431976714698912) (lf 3490125)) (node (lf 106113677861009) (lf 141300197630113) (lf 131957302051020) (lf 3408255))) (node (node (node (lf 110512261243017) (lf 11274838056) (lf 110512261243017) (lf 110512261243017)) (lf 129205167038635) (lf 1695943) (lf 68727731888189)) (node (node (lf 10537312403) (lf 126456722931776) (lf 10537312403) (lf 10537312403)) (lf 97318524526761) (lf 68725718605853) (lf 3309861)) (node (node (lf 121506572181645) (lf 15033204832) (lf 121506572181645) (lf 121506572181645)) (lf 68723839311917) (lf 13208400242012121219110) (lf 3318163)) (node (lf 55528357437477) (lf 97926090784102505085681668) (lf 140203907735787) (lf 12885426183)))) (node (node (node (node (lf 1597573) (lf 1015815) (lf 1597573) (lf 1597573)) (lf 96218610196643) (lf 1044945627757707400) (lf 141303419363561)) (node (node (lf 385055) (lf 11543412780) (lf 385055) (lf 385055)) (lf 130304007577765) (lf 8855378520966094717072) (lf 141303419248833)) (node (node (lf 6715326495144419672198) (lf 16107724912) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3691405331) (lf 69825364451359) (lf 3473719)) (node (lf 14966579355) (lf 12953510063) (lf 7449976939) (lf 3309935))) (node (node (node (lf 11074117765) (lf 117657945423896) (lf 11074117765) (lf 11074117765)) (lf 22542605918217) (lf 1925339) (lf 1007735)) (node (node (lf 3288473609) (lf 117659958689846) (lf 3288473609) (lf 3288473609)) (lf 7449468967) (lf 14899929238) (lf 3547567)) (node (node (lf 32437673631771) (lf 1695828) (lf 32437673631771) (lf 32437673631771)) (lf 12282290327) (lf 6510338081) (lf 3195205)) (node (lf 88521357631641) (lf 1581121) (lf 62129722662989) (lf 3539321))) (node (node (node (lf 22541129293829) (lf 10469670940) (lf 22541129293829) (lf 22541129293829)) (lf 1044931881915941000) (lf 15906480325) (lf 7986798679)) (node (node (lf 1812127763) (lf 131953878499386) (lf 1812127763) (lf 1812127763)) (lf 35737416605737) (lf 6376104027) (lf 3522841)) (node (node (lf 1286173) (lf 15033172052) (lf 1286173) (lf 1286173)) (lf 11585104749883086422042) (lf 1153045214430625952) (lf 3260753)) (node (lf 1335331) (lf 680003) (lf 1957999) (lf 3539327))) (node (node (node (lf 24740957921293) (lf 13892911144) (lf 24740957921293) (lf 24740957921293)) (lf 1417261) (lf 62127843418185) (lf 1711436586065559612)) (node (node (lf 10537312389) (lf 13422362691) (lf 10537312389) (lf 10537312389)) (lf 132503030849705) (lf 68725718556749) (lf 3375401)) (node (node (lf 8117414157133615939724) (lf 139653010145376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 11658900734477227884572) (lf 128108608413863) (lf 3375461)) (node (lf 95119098552483) (lf 56630687899719) (lf 140203773485287) (lf 13422878792)))) (node (node (node (node (lf 1597587) (lf 85772107743256) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 745551) (lf 132507057856721)) (node (node (lf 1187975) (lf 126455380754476) (lf 1187975) (lf 1187975)) (lf 6936768500368374268044) (lf 102157552558725185994768402) (lf 141303352131776)) (node (node (lf 1677910025) (lf 17047249022) (lf 1677910025) (lf 1677910025)) (lf 1548437) (lf 140202833862875) (lf 3440955)) (node (lf 1318945) (lf 17114341535) (lf 109412288176133265261609002) (lf 3441009))) (node (node (node (lf 13221798021) (lf 131951596797976) (lf 13221798021) (lf 13221798021)) (lf 10920724715757726105608) (lf 6241787981) (lf 1007699)) (node (node (lf 5436219409) (lf 131953610063926) (lf 5436219409) (lf 5436219409)) (lf 11745452199) (lf 712789) (lf 3326217)) (node (node (lf 10404368998033204142098) (lf 15034081376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772715033) (lf 12986944728738600452128) (lf 3227975)) (node (lf 123705863954585) (lf 1441187618913386528) (lf 68726792429645) (lf 3391869))) (node (node (node (lf 84122371432581) (lf 126454307012636) (lf 84122371432581) (lf 84122371432581)) (lf 58827831877675) (lf 15906480269) (lf 25233899576)) (node (node (lf 10403094675) (lf 13087801408) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 6107586587) (lf 3277083)) (node (node (lf 51131384569877) (lf 1015892) (lf 51131384569877) (lf 51131384569877)) (lf 1548349) (lf 7181492323) (lf 3424597)) (node (lf 87650737709102135901454371) (lf 1613893) (lf 69826572574823) (lf 10470088732))) (node (node (node (lf 9887797112474236461060) (lf 11275108392) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 59926672416805) (lf 62127843385361) (lf 69827243663455)) (node (node (lf 30238650343447) (lf 1695939) (lf 30238650343447) (lf 30238650343447)) (lf 132503030833321) (lf 105181121517887267174711324) (lf 3522857)) (node (node (lf 2214846491) (lf 17046683748) (lf 2214846491) (lf 2214846491)) (lf 12685107373) (lf 127558852591782) (lf 3539301)) (node (lf 95119098552453) (lf 8486430125394151096454) (lf 9372022478413690945710) (lf 688135)))) (node (node (node (node (lf 2483101701) (lf 102264782405656) (lf 2483101701) (lf 2483101701)) (lf 127005875364007) (lf 1695949) (lf 132507057660081)) (node (node (lf 1302663) (lf 102266795671606) (lf 1302663) (lf 1302663)) (lf 8707709974640019669132) (lf 5704818709) (lf 3227907)) (node (node (lf 720660063086346376) (lf 117661166649416) (lf 720660063086346376) (lf 720660063086346376)) (lf 31339772796967) (lf 140202699612375) (lf 3326269)) (node (lf 35736342732825) (lf 17114292399) (lf 130857723322538) (lf 3391859))) (node (node (node (lf 188423) (lf 94568469331996) (lf 188423) (lf 188423)) (lf 97318121824393) (lf 5167947789) (lf 13651140118577370775602)) (node (node (lf 14026940557) (lf 13087752250) (lf 14026940557) (lf 14026940557)) (lf 16040452263) (lf 794709) (lf 3244303)) (node (node (lf 120407194837147) (lf 15436734566) (lf 120407194837147) (lf 120407194837147)) (lf 4362543145) (lf 141302345490641) (lf 3260747)) (node (lf 123705863938201) (lf 12953559201) (lf 110016382146554406048989228) (lf 3506557))) (node (node (node (lf 110512261111941) (lf 94569274638376) (lf 110512261111941) (lf 110512261111941)) (lf 96218878664867) (lf 647239) (lf 8389615675)) (node (node (lf 46731190509587) (lf 12885590080) (lf 46731190509587) (lf 46731190509587)) (lf 62125695639569) (lf 122060556427418) (lf 3211553)) (node (node (lf 86322065875085) (lf 126458199326806) (lf 86322065875085) (lf 86322065875085)) (lf 33539064438813) (lf 1603336999258325028) (lf 3211615)) (node (lf 93469629776035) (lf 55531042086981) (lf 69826438291503) (lf 11543830572))) (node (node (node (lf 112711552868493) (lf 139649252048936) (lf 112711552868493) (lf 112711552868493)) (lf 90673421184014633310388236) (lf 123709085556937) (lf 1720444884832075870)) (node (node (lf 87421443301523) (lf 14362894422) (lf 87421443301523) (lf 87421443301523)) (lf 106114751733905) (lf 123160135155868) (lf 3326251)) (node (node (lf 6375596059) (lf 16107143280) (lf 6375596059) (lf 6375596059)) (lf 12953559197) (lf 132506789404841) (lf 3457383)) (node (lf 1368103) (lf 5436416069) (lf 1657386792662171728) (lf 15033171975))))) (node (node (node (node (node (lf 1106053) (lf 15436144742) (lf 1106053) (lf 1106053)) (lf 56628540203047) (lf 1044949476249747652) (lf 141303419363565)) (node (node (lf 918828892453707908) (lf 13087637548) (lf 918828892453707908) (lf 918828892453707908)) (lf 130303739125925) (lf 123709085524113) (lf 141304358904033)) (node (node (lf 118209782161559) (lf 15435874371) (lf 118209782161559) (lf 118209782161559)) (lf 8855301943827497287824) (lf 69825498701911) (lf 3359031)) (node (lf 14966595743) (lf 12953542831) (lf 128108541313192) (lf 3244399))) (node (node (node (lf 11074084997) (lf 10201194520) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 1925327) (lf 9445818464107209818288)) (node (node (lf 1187857) (lf 12214460470) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 122609976533143) (lf 3350935)) (node (node (lf 87971199090824) (lf 13422788680) (lf 87971199090824) (lf 87971199090824)) (lf 93696104703966975552176150) (lf 1843297) (lf 3522881)) (node (lf 53330676293649) (lf 1144019870952046750) (lf 59930565189677) (lf 3424633))) (node (node (node (lf 1368199) (lf 13087506460) (lf 1368199) (lf 1368199)) (lf 8560081976655523119240) (lf 15906513101) (lf 8523800679)) (node (node (lf 14027202705) (lf 123157785346106) (lf 14027202705) (lf 14027202705)) (lf 35737416622121) (lf 794649) (lf 3211543)) (node (node (lf 981871590655615122) (lf 17046683727) (lf 981871590655615122) (lf 981871590655615122)) (lf 11585104750433446281258) (lf 1153045214564941984) (lf 3178833)) (node (lf 123705863905425) (lf 1153027620096835744) (lf 131957302050988) (lf 3441023))) (node (node (node (lf 7379382255801213173892) (lf 13087604776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102816082649251) (lf 1827023) (lf 68726792364093)) (node (node (lf 86321931657349) (lf 131954281152576) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783085) (lf 68725987057749) (lf 3211559)) (node (node (lf 121508719730837) (lf 126458870415456) (lf 121508719730837) (lf 121508719730837)) (lf 68723839311901) (lf 13208400238163494748198) (lf 3342687)) (node (lf 55528088969221) (lf 112163609419970) (lf 140203907735783) (lf 12886007872)))) (node (node (node (node (lf 1204359) (lf 1106044) (lf 1204359) (lf 1204359)) (lf 100616656707747) (lf 1044949476249747592) (lf 132507192074449)) (node (node (lf 647199) (lf 117659287601196) (lf 647199) (lf 647199)) (lf 130304812884133) (lf 5839167571) (lf 141304291786976)) (node (node (lf 7896026205551422750854) (lf 1015875) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3959840803) (lf 69825364418591) (lf 3522871)) (node (lf 1302679) (lf 12953510047) (lf 7315742763) (lf 3342703))) (node (node (node (lf 13221601413) (lf 123155503644696) (lf 13221601413) (lf 13221601413)) (lf 31339370061861) (lf 1053962173398220994) (lf 974947)) (node (node (lf 5435957257) (lf 123157516910646) (lf 5435957257) (lf 5435957257)) (lf 11879702695) (lf 14430027926) (lf 3383707)) (node (node (lf 32437539397651) (lf 14362001487) (lf 32437539397651) (lf 32437539397651)) (lf 12282282134) (lf 6510321745) (lf 3227973)) (node (lf 106113677910173) (lf 35738222010417) (lf 62129722662957) (lf 3187075))) (node (node (node (lf 22541666164741) (lf 117658213859356) (lf 22541666164741) (lf 22541666164741)) (lf 1400875) (lf 13758931085) (lf 7986798647)) (node (node (lf 5570224147) (lf 12483264570) (lf 5570224147) (lf 5570224147)) (lf 26941055115281) (lf 6241869907) (lf 3162395)) (node (node (lf 51129505521691) (lf 819284) (lf 51129505521691) (lf 51129505521691)) (lf 12685107355) (lf 6913040483) (lf 3342673)) (node (lf 2885984291) (lf 811075) (lf 62129856929895) (lf 10200743943))) (node (node (node (lf 42333143965709) (lf 11274977320) (lf 42333143965709) (lf 42333143965709)) (lf 59926672416811) (lf 62128917192781) (lf 14020088513050138345532)) (node (node (lf 702645114753925252) (lf 13423370312) (lf 702645114753925252) (lf 702645114753925252)) (lf 132504104607919) (lf 68725718556701) (lf 3408169)) (node (node (lf 8117414155484147122316) (lf 15435874404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12953559227) (lf 130857454854342) (lf 3391845)) (node (lf 11342749859) (lf 98530627489893313900199942) (lf 140203773452463) (lf 1695751)))) (node (node (node (node (lf 1597603) (lf 92369177608216) (lf 1597603) (lf 1597603)) (lf 127005875314855) (lf 876623) (lf 132507057856689)) (node (node (lf 1302673) (lf 131952938975276) (lf 1302673) (lf 1302673)) (lf 8707709976289488486564) (lf 5704933445) (lf 3162371)) (node (node (lf 84626873552489231146975240) (lf 13422420040) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1351829) (lf 140202833862871) (lf 3522875)) (node (lf 35736342749213) (lf 12550856879) (lf 16040960235) (lf 3457393))) (node (node (node (lf 7231862348606289805445) (lf 10201563160) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920724719606218145800) (lf 7315529805) (lf 1007667)) (node (node (lf 9731940489) (lf 12214829110) (lf 9731940489) (lf 9731940489)) (lf 1433771) (lf 794711) (lf 3178765)) (node (node (lf 10404369013426501148690) (lf 819279) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3825655849) (lf 123710025212113) (lf 3162443)) (node (lf 123708011454623) (lf 1441187618644951072) (lf 68726792429613) (lf 3416479))) (node (node (node (lf 92918464454789) (lf 131951865233436) (lf 92918464454789) (lf 92918464454789)) (lf 10994520702001000833058) (lf 8707854109071898083468) (lf 8523849851)) (node (node (lf 10403111059) (lf 109964048269376) (lf 10403111059) (lf 10403111059)) (lf 62125695672337) (lf 14967087323) (lf 3326235)) (node (node (lf 85837127663781805736280084) (lf 17046683732) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026797) (lf 59930162274341) (lf 3178845)) (node (lf 11208532131) (lf 55530505183301) (lf 69826572574767) (lf 11274616839))) (node (node (node (lf 95117487743109) (lf 126455112319016) (lf 95117487743109) (lf 95117487743109)) (lf 59927477755949) (lf 62128917192721) (lf 14093884496544902529118)) (node (node (lf 47832447000599) (lf 688195) (lf 47832447000599) (lf 47832447000599)) (lf 106114751766673) (lf 123709890977949) (lf 3195179)) (node (node (lf 2214846487) (lf 131956831289446) (lf 2214846487) (lf 2214846487)) (lf 12685107357) (lf 1071984270166769830) (lf 3359079)) (node (lf 11342749829) (lf 8486466157489704943750) (lf 1974385) (lf 1106004)))) (node (node (node (node (lf 4630585349) (lf 105563317338136) (lf 4630585349) (lf 4630585349)) (lf 6715398561535624495238) (lf 1679555) (lf 141303419314385)) (node (node (lf 1433759) (lf 105565330604086) (lf 1433759) (lf 1433759)) (lf 8707709976289488437388) (lf 12544200348022960848916) (lf 3252619)) (node (node (lf 720660063086346376) (lf 123158724870216) (lf 720660063086346376) (lf 720660063086346376)) (lf 30239992635415) (lf 140202699612319) (lf 3350935)) (node (lf 35736342732817) (lf 17114292383) (lf 1941613) (lf 3424627))) (node (node (node (lf 319495) (lf 100066027552796) (lf 319495) (lf 319495)) (lf 97318121808009) (lf 7315628109) (lf 1040503)) (node (node (lf 10805715081) (lf 109963645616186) (lf 10805715081) (lf 10805715081)) (lf 1958063) (lf 696393) (lf 3260687)) (node (node (lf 102814874558611) (lf 16107044943) (lf 102814874558611) (lf 102814874558611)) (lf 4362543129) (lf 123709890896033) (lf 3293515)) (node (lf 106113677893777) (lf 17248559293) (lf 110016824881924623630434348) (lf 3539325))) (node (node (node (lf 92919001391241) (lf 100066832859176) (lf 92919001391241) (lf 92919001391241)) (lf 102816082665643) (lf 778319) (lf 8523833451)) (node (node (lf 46731190509573) (lf 117660629778496) (lf 46731190509573) (lf 46731190509573)) (lf 62126769446929) (lf 1810525) (lf 3277089)) (node (node (lf 121506572230805) (lf 131955757547606) (lf 121506572230805) (lf 121506572230805)) (lf 68723570860077) (lf 1603340847750348836) (lf 3244383)) (node (lf 1351717) (lf 46734412128261) (lf 110620845065368920025317422) (lf 12214255623))) (node (node (node (lf 95118293049477) (lf 100067101294636) (lf 95118293049477) (lf 95118293049477)) (lf 90673421238059478307602444) (lf 132505178579145) (lf 1720444884563640414)) (node (node (lf 100615582834835) (lf 15033172035) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607913) (lf 121510666272924) (lf 3457325)) (node (node (lf 6375596055) (lf 139654083887216) (lf 6375596055) (lf 6375596055)) (lf 106115557073053) (lf 128108608430249) (lf 3359083)) (node (lf 30239321546787) (lf 44535120437257) (lf 1657386792662171696) (lf 15033491552))))) (node (node (node (node (node (lf 1204357) (lf 16107044871) (lf 1204357) (lf 1204357)) (lf 88859811084653856798556166) (lf 936859236700815496) (lf 132507192107217)) (node (node (lf 385041) (lf 109962706092076) (lf 385041) (lf 385041)) (lf 130303739125901) (lf 132505178546321) (lf 141304358904001)) (node (node (lf 100615985488019) (lf 15436636262) (lf 100615985488019) (lf 100615985488019)) (lf 3959873587) (lf 69825498701855) (lf 3408183)) (node (lf 10671579287) (lf 12953542815) (lf 131957033337000) (lf 3260783))) (node (node (node (lf 13221568645) (lf 13892780056) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 1794243) (lf 9445818464106941382832)) (node (node (lf 5435957261) (lf 13893025846) (lf 5435957261) (lf 5435957261)) (lf 3154468903) (lf 14899929286) (lf 3416479)) (node (node (lf 1269787) (lf 139651399532616) (lf 1269787) (lf 1269787)) (lf 11437512781245968597014) (lf 6510338141) (lf 3547567)) (node (lf 87046200935750735069642768) (lf 1144019870683611294) (lf 68726792478765) (lf 3449251))) (node (node (node (lf 1630343) (lf 109961632350236) (lf 1630343) (lf 1630343)) (lf 1044928033423917192) (lf 14027432077) (lf 8523800663)) (node (node (lf 7674638256168252833928) (lf 12483067962) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688745) (lf 598041) (lf 3227927)) (node (node (lf 981886983952629915) (lf 17047347326) (lf 981886983952629915) (lf 981886983952629915)) (lf 11585104750433446281242) (lf 9445746397716005126304) (lf 3211601)) (node (lf 123708011454617) (lf 565315) (lf 130307833036972) (lf 3473791))) (node (node (node (lf 7379454313395251101828) (lf 109962437656616) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053937981860438178) (lf 1958095) (lf 1711436586065690716)) (node (node (lf 10537345173) (lf 12885917760) (lf 10537345173) (lf 10537345173)) (lf 132503030849709) (lf 68725987057741) (lf 3227943)) (node (node (lf 6936696433977169445004) (lf 131956428636256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570745373) (lf 13208400242012120989734) (lf 3490145)) (node (lf 55528357404677) (lf 112163408068740) (lf 132507192058031) (lf 1597447)))) (node (node (node (node (lf 1335431) (lf 17046683655) (lf 1335431) (lf 1335431)) (lf 127004935774371) (lf 1044949476249731208) (lf 132507191877809)) (node (node (lf 647215) (lf 123156845821996) (lf 647215) (lf 647215)) (lf 130303739076749) (lf 6107603027) (lf 141304291786944)) (node (node (lf 1253401) (lf 1597564) (lf 1253401) (lf 1253401)) (lf 3959840787) (lf 105784551419033653416149022) (lf 3359035)) (node (lf 14966579351) (lf 17114341559) (lf 7449960547) (lf 3375473))) (node (node (node (lf 11074183301) (lf 10201366552) (lf 11074183301) (lf 11074183301)) (lf 10920724719606218145828) (lf 1679437) (lf 974899)) (node (node (lf 3288604689) (lf 12214632502) (lf 3288604689) (lf 3288604689)) (lf 1450159) (lf 122060220711062) (lf 3227913)) (node (node (lf 50031738724379) (lf 14362992726) (lf 50031738724379) (lf 50031738724379)) (lf 35737953558569) (lf 6510321697) (lf 3293509)) (node (lf 123705863954589) (lf 1441187618913452080) (lf 68727060930637) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 123155772080156) (lf 40134926082057) (lf 40134926082057)) (lf 32438747504683) (lf 15906611405) (lf 7986667575)) (node (node (lf 82814444134824463330082835) (lf 139650460008506) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695672361) (lf 6241869851) (lf 3195163)) (node (node (lf 33537319477269) (lf 15435874388) (lf 33537319477269) (lf 33537319477269)) (lf 12550758555) (lf 7181475939) (lf 3342675)) (node (lf 2886000675) (lf 1614019) (lf 69826572574827) (lf 10201653272))) (node (node (node (lf 24740957888517) (lf 117659019165736) (lf 24740957888517) (lf 24740957888517)) (lf 59926403964965) (lf 62127843418129) (lf 1711436585126035516)) (node (node (lf 1237015) (lf 1695811) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 68725718491165) (lf 3424553)) (node (node (lf 8117414157133615890572) (lf 16107044964) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557187757) (lf 130857454854310) (lf 3424613)) (node (lf 11611185315) (lf 127008023060679) (lf 8855513644349823500462) (lf 1105999)))) (node (node (node (node (lf 873787397950718084) (lf 94568200896536) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059360931) (lf 876635) (lf 141303419347153)) (node (node (lf 1433745) (lf 11543740460) (lf 1433745) (lf 1433745)) (lf 8707655931444491223180) (lf 51132995625029) (lf 3187075)) (node (node (lf 84122774184073) (lf 13893173320) (lf 84122774184073) (lf 84122774184073)) (lf 12617810068) (lf 123710025162911) (lf 3244349)) (node (lf 35736342749209) (lf 12550856863) (lf 15906726059) (lf 3482023))) (node (node (node (lf 1105927) (lf 139648178307096) (lf 1105927) (lf 1105927)) (lf 10920724719606218129416) (lf 5436448781) (lf 811091)) (node (node (lf 10805715085) (lf 139650191573046) (lf 10805715085) (lf 10805715085)) (lf 16040452267) (lf 712777) (lf 3162383)) (node (node (lf 87421711769747) (lf 1695844) (lf 87421711769747) (lf 87421711769747)) (lf 3825655833) (lf 141302345490653) (lf 3195211)) (node (lf 88521223381137) (lf 11806208974138999439392) (lf 59930162339885) (lf 3441021))) (node (node (node (lf 92919001325701) (lf 10469998620) (lf 92919001325701) (lf 92919001325701)) (lf 10994736874783114616866) (lf 1695823) (lf 8389615723)) (node (node (lf 84672462880915) (lf 12885549120) (lf 84672462880915) (lf 84672462880915)) (lf 35737416572945) (lf 14832853147) (lf 3522845)) (node (node (lf 85837127663780156267462668) (lf 123159664394326) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 35738222026781) (lf 1603340847750594628) (lf 3244381)) (node (lf 11476967587) (lf 55531042054213) (lf 69826438324327) (lf 11275395112))) (node (node (node (lf 95118293082253) (lf 131952670539816) (lf 95118293082253) (lf 95118293082253)) (lf 59927477723173) (lf 101553310987325458780586000) (lf 1720444884832141422)) (node (node (lf 47832446984211) (lf 1597524) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607917) (lf 123709890863261) (lf 3260715)) (node (node (lf 6375612447) (lf 15436054630) (lf 6375612447) (lf 6375612447)) (lf 103916399599773) (lf 130857387475110) (lf 3408231)) (node (lf 11611185285) (lf 1646665) (lf 62129856946257) (lf 14362001415)))) (node (node (node (node (lf 4630618117) (lf 10201096216) (lf 4630618117) (lf 4630618117)) (lf 8486285992611741450374) (lf 1794253) (lf 9445818464107210014928)) (node (node (lf 1695903) (lf 12214362166) (lf 1695903) (lf 1695903)) (lf 1433647) (lf 1761367) (lf 3285391)) (node (node (lf 87971199107220) (lf 13422592072) (lf 87971199107220) (lf 87971199107220)) (lf 11437233557518980268054) (lf 8265145767599913156766) (lf 3375425)) (node (lf 53330676293661) (lf 17114259631) (lf 62129722712165) (lf 3252619))) (node (node (node (lf 581639) (lf 102265050841116) (lf 581639) (lf 581639)) (lf 128104447385737) (lf 100344827939109294114897932) (lf 974951)) (node (node (lf 11879456905) (lf 13893058618) (lf 11879456905) (lf 11879456905)) (lf 1450033) (lf 696345) (lf 3293455)) (node (node (lf 120407060603027) (lf 16107823216) (lf 120407060603027) (lf 120407060603027)) (lf 3825541145) (lf 141302345474209) (lf 3342667)) (node (lf 123705863938193) (lf 17248559281) (lf 132507057873069) (lf 3359103))) (node (node (node (lf 110511187435657) (lf 102265856147496) (lf 110511187435657) (lf 110511187435657)) (lf 102815948431523) (lf 909391) (lf 8523833435)) (node (node (lf 86321931657363) (lf 123158187999296) (lf 86321931657363) (lf 86321931657363)) (lf 91882494582086001678942224) (lf 68725987057755) (lf 3391779)) (node (node (lf 121506572230797) (lf 14362312790) (lf 121506572230797) (lf 121506572230797)) (lf 68723570860061) (lf 1892455) (lf 3277151)) (node (lf 55528088969251) (lf 55530505150469) (lf 110621361574202983892762670) (lf 12214919222))) (node (node (node (lf 112711552966797) (lf 102266124582956) (lf 112711552966797) (lf 112711552966797)) (lf 97318390292645) (lf 132506252353741) (lf 17249067231)) (node (node (lf 118207768879251) (lf 15033983072) (lf 118207768879251) (lf 118207768879251)) (lf 132503030800529) (lf 123160135041180) (lf 3522861)) (node (node (lf 10805829787) (lf 17046683772) (lf 10805829787) (lf 10805829787)) (lf 12684992669) (lf 132506789159081) (lf 3441003)) (node (lf 30239724216359) (lf 128107132035271) (lf 1657386792661942320) (lf 819207))))) (node (node (node (node (node (lf 1335429) (lf 16107233392) (lf 1335429) (lf 1335429)) (lf 88859811120685952352403462) (lf 8560226109437932765320) (lf 132507192107185)) (node (node (lf 647185) (lf 13892943916) (lf 647185) (lf 647185)) (lf 97318390243469) (lf 132506252353681) (lf 141304358772929)) (node (node (lf 118209782145171) (lf 16107044931) (lf 118209782145171) (lf 118209782145171)) (lf 3691405347) (lf 69825364451415) (lf 3424567)) (node (lf 1302683) (lf 17114341563) (lf 1925227) (lf 3285391))) (node (node (node (lf 10000375941) (lf 10201235480) (lf 10000375941) (lf 10000375941)) (lf 31338833174565) (lf 1925315) (lf 9445818463007429755056)) (node (node (lf 2214731785) (lf 12214501430) (lf 2214731785) (lf 2214731785)) (lf 7449468971) (lf 122060220711062) (lf 3482023)) (node (node (lf 17044376608787) (lf 688207) (lf 17044376608787) (lf 17044376608787)) (lf 11437512780695877238806) (lf 6510338129) (lf 3178821)) (node (lf 87046201075363972919787536) (lf 1144016572148727966) (lf 68727060930661) (lf 3473785))) (node (node (node (lf 1122313) (lf 13892812828) (lf 1122313) (lf 1122313)) (lf 1044931881915957384) (lf 14832738501) (lf 8523800631)) (node (node (lf 1204243) (lf 126456320278586) (lf 1204243) (lf 1204243)) (lf 62126769446959) (lf 1794139) (lf 3277079)) (node (node (lf 981886983952621714) (lf 14362001492) (lf 981886983952621714) (lf 981886983952621714)) (lf 11585104750433446215706) (lf 1153045214564843680) (lf 3244369)) (node (lf 123708011454609) (lf 581699) (lf 131957301805228) (lf 3506559))) (node (node (node (lf 1155085) (lf 11274936360) (lf 1155085) (lf 1155085)) (lf 1053944579064422562) (lf 1712209) (lf 1711436586065690684)) (node (node (lf 10268876933) (lf 139650862661696) (lf 10268876933) (lf 10268876933)) (lf 106114751783081) (lf 68725987057693) (lf 3326247)) (node (node (lf 8117414157133615939732) (lf 15033401440) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11658630518499585654812) (lf 131407277777063) (lf 3514795)) (node (lf 10773096719422698307588) (lf 1630279) (lf 140203907735727) (lf 13422362631)))) (node (node (node (node (lf 1335443) (lf 17046757502) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 647245) (lf 141303419347177)) (node (node (lf 9961593105864873607174) (lf 11543543852) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 130304812884109) (lf 5704933395) (lf 141304291655872)) (node (node (lf 18143619768329) (lf 17046683715) (lf 18143619768329) (lf 18143619768329)) (lf 12684927125) (lf 123710025195735) (lf 3391803)) (node (lf 1826975) (lf 17114341551) (lf 7449960491) (lf 3408241))) (node (node (node (lf 13221666949) (lf 126454038577176) (lf 13221666949) (lf 13221666949)) (lf 10920688686960707141640) (lf 5436448837) (lf 1007715)) (node (node (lf 5436088337) (lf 126456051843126) (lf 5436088337) (lf 5436088337)) (lf 16040468655) (lf 5839167561) (lf 3293449)) (node (node (lf 32437673615379) (lf 15033172047) (lf 32437673615379) (lf 32437673615379)) (lf 4362543159) (lf 53332555735073) (lf 3211591)) (node (lf 106113677910169) (lf 1441187618913452064) (lf 68727060930605) (lf 3375485))) (node (node (node (lf 79791760533807327459983364) (lf 10469802012) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 32438613270563) (lf 14832738445) (lf 974905)) (node (node (lf 10134659219) (lf 12885450816) (lf 10134659219) (lf 10134659219)) (lf 35737416605713) (lf 6376087579) (lf 3244315)) (node (node (lf 51131384602653) (lf 16107044948) (lf 51131384602653) (lf 51131384602653)) (lf 103366643761306) (lf 6778806307) (lf 3391829)) (node (lf 3422904355) (lf 1630403) (lf 62129856929839) (lf 10469212167))) (node (node (node (lf 42334217805837) (lf 123156577386536) (lf 42334217805837) (lf 42334217805837)) (lf 33538393350181) (lf 62128917192777) (lf 2089087)) (node (node (lf 30238247673875) (lf 1597519) (lf 30238247673875) (lf 30238247673875)) (lf 97318390276241) (lf 105180088500219139439820828) (lf 3457321)) (node (node (lf 1302559) (lf 1015908) (lf 1302559) (lf 1302559)) (lf 106115557187741) (lf 1071984270166769830) (lf 3457381)) (node (lf 11611218085) (lf 7896134315035445444742) (lf 9372026984762365821102) (lf 1695879)))) (node (node (node (node (lf 1089541) (lf 100065759117336) (lf 1089541) (lf 1089541)) (lf 127005875298467) (lf 12175328519692063703106) (lf 141303419347121)) (node (node (lf 1695889) (lf 139649520484396) (lf 1695889) (lf 1695889)) (lf 8707709976289488486540) (lf 6241820741) (lf 3195139)) (node (node (lf 88520954912905) (lf 13422461000) (lf 88520954912905) (lf 88520954912905)) (lf 1499191) (lf 140202833862815) (lf 3277117)) (node (lf 53330676293663) (lf 17114292407) (lf 16040943787) (lf 3359091))) (node (node (node (lf 73735) (lf 92369446043676) (lf 73735) (lf 73735)) (lf 128104447402149) (lf 6241755205) (lf 811059)) (node (node (lf 11879456909) (lf 105565599039546) (lf 11879456909) (lf 11879456909)) (lf 1433767) (lf 712729) (lf 3211535)) (node (node (lf 102815008792731) (lf 15435874383) (lf 102815008792731) (lf 102815008792731)) (lf 35737953443865) (lf 123710025212065) (lf 3244363)) (node (lf 106113677893785) (lf 12953559217) (lf 68726792233005) (lf 3473789))) (node (node (node (lf 110511187370117) (lf 139648446742556) (lf 110511187370117) (lf 110511187370117)) (lf 10994736881380318601250) (lf 663631) (lf 8389615707)) (node (node (lf 1220629) (lf 13893107776) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 14967070875) (lf 3178785)) (node (node (lf 85837127663781805736230924) (lf 14362116182) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723839311931) (lf 1603340847750594596) (lf 3277149)) (node (lf 11476983971) (lf 55530236715013) (lf 69826438324271) (lf 11543085063))) (node (node (node (lf 112710479126669) (lf 11275305000) (lf 112710479126669) (lf 112710479126669)) (lf 90673421238059478307651620) (lf 101553901283135817486237712) (lf 1720444884832141406)) (node (node (lf 84023517438318590189256710) (lf 14362001475) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030833297) (lf 123160135155916) (lf 3309867)) (node (node (lf 2080595991) (lf 139653412798566) (lf 2080595991) (lf 2080595991)) (lf 12953559213) (lf 132506789404873) (lf 3424615)) (node (lf 774711505958748292) (lf 4899528773) (lf 62129856946225) (lf 14362402902)))) (node (node (node (node (lf 4630814725) (lf 13087473688) (lf 4630814725) (lf 4630814725)) (lf 8486322024707362447494) (lf 1925325) (lf 9445818464107210014896)) (node (node (lf 1695919) (lf 13087719478) (lf 1695919) (lf 1695919)) (lf 3288719403) (lf 5839052823) (lf 3293443)) (node (node (lf 84122707067016) (lf 126457259802696) (lf 84122707067016) (lf 84122707067016)) (lf 11437512781245968695334) (lf 9371954918371161129118) (lf 3408193)) (node (lf 35736342700049) (lf 17114259615) (lf 68727060930667) (lf 3375481))) (node (node (node (lf 1122439) (lf 105563585773596) (lf 1122439) (lf 1122439)) (lf 792726454291169416) (lf 14027432133) (lf 974935)) (node (node (lf 11879587985) (lf 12482936890) (lf 11879587985) (lf 11879587985)) (lf 35737416622125) (lf 794697) (lf 3326223)) (node (node (lf 120409073885339) (lf 1015887) (lf 120409073885339) (lf 120409073885339)) (lf 1531963) (lf 1153045214564942032) (lf 3457357)) (node (lf 123708011454621) (lf 17248559265) (lf 132507057627309) (lf 3383707))) (node (node (node (lf 110512261177481) (lf 105564391079976) (lf 110512261177481) (lf 110512261177481)) (lf 129204227498147) (lf 1712335) (lf 8523833403)) (node (node (lf 10268876947) (lf 12885721152) (lf 10268876947) (lf 10268876947)) (lf 91882494649641645491191824) (lf 68725718605909) (lf 3227941)) (node (node (lf 88521223348365) (lf 139652339056726) (lf 88521223348365) (lf 88521223348365)) (lf 35738221912093) (lf 13208400242012121219142) (lf 3293535)) (node (lf 55528357404707) (lf 55531042021381) (lf 132507192090855) (lf 12483354682))) (node (node (node (lf 918820095555379332) (lf 105564659515436) (lf 918820095555379332) (lf 918820095555379332)) (lf 130304007577771) (lf 132505178579089) (lf 17114718431)) (node (node (lf 100615985504407) (lf 819267) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607889) (lf 1826911) (lf 3178801)) (node (lf 10805829783) (lf 864795044787617948) (lf 131957033582792) (lf 3309933)) (node (lf 56628540153895) (lf 114912455614601) (lf 1657386792527724592) (lf 1106020))))))
set_option maxRecDepth 524288 in
private def p2292555 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x134c2524abf8c762afa592c4470882100a4ecc5c913b10b9e1e1818b05cd2c8e1c5838901412c861e88402963f12c44ab49d190c6274441b4b1d879a0f3c2014b1b85f20b9a58cc39d073e028258bc4830a8d2c5608181209627016c0624999883e2662588c46508be1892587c5b30b5e25b22f5c2110bd615b227ec047046113e627e841d09f12c360f4825d05212c2e12e81d8961304ec0b34b07842217942b64b0585fa2c0e02f824696030ca41234aff8ca619da57ec075036a05b2349c7ab0d260002395c79d0e552bee03082468d5b1e743564af98176008408b806295ef158c4d587ae95eb1964579c4e70cd12bc657589688e7b1cf420b4aef906a2bb625e895295d712e44a94ac98a962a8c564855694230cac15b8a1095d30d5c4cb4ae786f20c52572c6330c6e19ac571c76f0aad2b86030840895bf03c407789a295bb0f545634adb8cce19364f585fe81e703cc326832095b30bcc17180a08dff1bfc0474a258aaa1dbe512876e8d93169c33346a98d521b2235bc6b7011d28ce2a5855e8ddf28cc37746a78d4e1bba56bc08f0e861eac35a4ad5856e0e9a376c7a50dd92b4e083832a95a30d545664acf8c8222d239bc737082d2b360cc83ae9597092c1a14ac994161baa563c54b0aa92b1608184aa95870f542ad4ab381a62aca560c1b702d92afe31e8976957b15f43134abb8c7a19044bb8a7f11691d5e1a983ac8e731d5c34ec4170d3a1ce255cc1f90ac52ade03e829a956b0ac40eb8266956706140a34ab18cd618bc2ab4aaf84c20a624e4c1b113912ab6081832a9557192c0ff831e95530b442d78aa8948b19643238a450ccd2aa632c8667154f26cc1d64aa58aae18bc3334aa383fe08b2550c1a113da199a54fc0d1153b13540a14a9b9322199a54cc10109512a5e28784a4952b06441d749cd939a1c32549c2e901412a462f18a8787da15aa540ca8715022132543ca870ca12a3e2518404951b12c44244a8b85fe0bac0504a89890a0282543c73310ae18fc320884b1076144c5418811150b040c2544a83897a2122399c63b0ca10abe05f82af01411a5634a8733082d2a0625c884894ff040c5184a7d8a96155a07ac321063e03d41018201134529ee1f9857b07dd29e63298666930f191c2e8898694ef02a405383b28cf716242c685548cf319ec314867894eb197c1a14a738c5a18cc33b4a7180ea2992537c5e705d21892536c1b703722372535c2b9055e091a3a8c7a50ea129361768a4c94d3191c1904a678c6619a2532c393072a0282531c2b7048d29862e885f894bf0fb42564a5d8e6a105a52dc3050689296625c891694af0d4c4654a5592ce0d844464a538a2612a2528c39907360282527c1f903b129360f4823e949709741a74a178706285a524c5030ced291e0be8a3b869e060451d47bd85c20282131c20904c60762355c6ab0f7a19da522c6771487279c3d74a41871e0e4405049f1848e074c124477393e21dca51fc25d052528f60dc812094770acc0504a3983de0bc41244a378c7a18fc41783ed105128d6109824494671a9c3d34a3187da12aa517c7a713422882516c6530b66199a515c6a5144128a639183b4944f196433446fb84f61bec3334a258f2a1eda511c20b065528862a58558943f005450ec3cd079e102250dc3c3071a1a2a50cc2910526114403f4a17870a028250ac2ed03de0922509c2ad14230604050498f88be118420546d58d521b5237dc7b70f2a1bea3b5c98f0ed50b9e17380a0941f12e44444a0d8f1e282e3d9876a941312e44a5443f8816102421f83e4940f12e443549bd87661c8e39189bd0ca128161f685708d9b1b0c3d686cc9407280c17682f111c5280e43f82fb11251a963b586a50f421942500c2ed03de08fa379c7ad0de523d647a801493ff120420549fd8fe624a405048b9890215223b6c7a50ed91f7e45c87df002927ee2d9895093f3237c0e289608deb1e1c37a49f78962252a4fac85f038a21ba4f9c2fb0c491ba638186e893e31efc3c649ef811e105c35b87ad0e6927b64d983b48ecb1d9c3b249eb8f621e3a4f4c9e70f19274e4e987bc8eef1e943bb470b8d521c2a4f3c7bf0f79279619b83b293c71ddc4f0c7a50f85277e3d287a293bb26ac3cf4109830a034c08449db83320ed24ecc4ff0ce51c1e3d2870693af084c2b849d583fe15824e9c7bf0e39274627a84f30855273e25b89188f2f18e43348797139b1efc3d749cb89d619a24e4c1c30141271e3cb8638938b192c2b086370645270e26d86648d7f01d414d46a3811e1a8c35f49c180ea03124dfc1d7044126f635487a893770d0c333826b075926e602380c4936f0a6c14b81d504cd26d61d789b38e3e1ec63d987b09363121c2a249af8e061e7a4d6c5610ed226ae3df87728e071efc38141f7800a003c0fb49a9875e269e3d187a50e4126960ab815300da04ac09489a38002023c34b87ad0d6d1a6e00086998d361a624d0c7950edd267e3548722933b03b4190474f8f661d3a4cdc001082e1a643ce8736933310a427d49978cb2199a4cac667132719444c8c7b1131f1ecc3d046ff8d6a1eac37f498d86ea0d3414b498b837a06b405049898af2084c1234427884e00524c3c1ff065a158431b831e930b261425984bf123126164aa84b51235260e25984c3105126064a384b3129125fe3ee832f0fc5) (ReplayFast.packedGroup 6 0x16762ce854d0aad2eae2e6859d0bf52ea603c89b6974f08b40fc856c974b026c0498302963b27a42fd47b380121eca4d1c8d716391d0e2ba89388d2b00244d1447788ee1a543a14ba383c2155a5d0c8a5002600240088794941b28342fd4b9f856e08725cec65f14912e6e4ab81e111152e6632f8b90972f15ac2b882b90bdd2e561d689d317212e4e2338544949319145244b918c86174433a4b8f8c9607fc5c6c54b0ac526fe00489be85970b2c034827a943b002450e4b1d8026004400487929623163c04787890bb52aee1f384a694f7000437b825494bb05b40b480e1028d287600880130ec11b3606481310d9a03da3abc2c90ead273e4f38674937f004c00887de9347004c008877c8f67004c3d9498393ce197c488c6750b9215d2482c1fd120924363ae850c921309344d1490583f62aea480c2cd0bfd23f6323831e8bd317a42b54185830a034c08548f986ea01d414848f5858e167c4f748f18ca61e7c3d487a113ce267c3d88aff075e0eb433481750992143405686a30ec523be2f4859891d7152433e854091a3170414d4843908624c244fc915097e24c2441c8ab0986205a431c98312aa12dc4154843896624b240fc36d069a0ef414b4807900e273c4104807896a131441447f38fda20ac262891a8fdb130c25f8820850b017424280c485070a1414180328fd318ec55f82170ef11f9602980c48fc70bcc50b47d990e2169c43a47d58cda199c27084ed0caa1cda3e8c4d5069d1efe494825d04c200243d9c0110f491eb62de80130ef51eae12d825d0856028204cc0991439005640380148f3b1fec3ce479b90161e6a3ccc7cd0f311e563ee87948f271f8c3c947a58fe623d23c3c7f70f0d1e1640187848efb1f443be477b8ffe1dea3bcc80f0ef11d9e3ea87668ec31f643b0475f8fd21d7a3a4c46114f51c6e3f68748806b00d438d43cf808a0f3a3a6c043137d0fce23083f287df11841f743f188c20fc2215c7ef0e990fae22c83c707d5004e009842a801300242154011802210aa00ac90900291e7647e80148f37243400a4799903e00523cac89f00291e4e46880148f0f23e400a4785920a00523bec84300291dee48080148ef3244400a476790c600523b0c88300291d7e47580148e9b23c400a474991de005238dc7e5002910962128014879f0f3c00a441b883600521e6c3cd0029192638d86488e331c6c38c46f98e361be2373c71b0dcd1b4e38d86d28d631c6c35844178ec2105a047c761011d00063b080008e5b1d8439646af8ec21aba3a0c7610ebd1cfe3c387848e771e1c3a446e58f3a1b9236fc79d0dbd1b163ce86c48e631e7439847298f5a297234bc7ad0d2d1c963d687288d431eac35046cb8f561b2a378c7250de11bf639286fc8c731e9431c40cd8f4a033235ec7b30d7907463d981d08e1f1ecc38746b58ece1ad221ec79508791b763ca87928d831e543bc46b98f7e1ae231cc79b0c711af63cc86388b231df42c846b98ef61642248c74d092110f639f843c8d6b1d0421e44178e76105a0e8c6dd03a1033636080cc811f1af404746a18d6a023a34fc6b9011d000634f80008c931a8400040f58c9203d24d2c35913490b9e02082e695bf2c4458e4abb80722b7a39ac45d0e692aa631d8aba948f0d845544a1d813a291a21fca1d087d2cfe31e8650960b15f458249d190d2274253dc3cf14f529a61828a68840f00ec103420580760812248c3c9092111de22b84768bb711742ed45dd88ba1772286c45b0a190f861e283e0809f00dc02743eb807a0faa23ac45708e903de01c80f6960f15e458342af88ca0aba032c03f00c9018e01f80628913117c244410b8082042a4dfc2b1137d087e021821e843b010c10e45ed88ca17b210dc04304350886021822093032cfc4c0451f88c6147a1f1c3cd07c517be23285ee8a43118c290451d88c614721f9c3cf07e50fbe1e783ee8be311942f843f1879e0fc257cc03f15f12a7e0ad8a9e8213010408449e188c6117c4f04b8b8ba22e262a58560970f12b44964b858d0e2e0e289854295c30fb457046bb8d76023a34bc69700012e06029823e93c3150449847a38f46278433a4b7f83fe08c25bec5f90bfe173416c89ee96f7097c14947138e4a1c4a5bcc9af063d1c363df870c942702fc5094b778c6e155a355c4ff0d552dd628984810a7d271e3df89c685cb0bdc17280a09383165c13346cf80ba270234cc13100021a643674b738906150239ac4170bb61cd43d6878096e312042a04b6f93ce1e7a5b6c05b1626048c227802701052dae27f84a496d312c425e882896cf1134227829696cb040c2534b63956604725b0c06102452d7e3298733132219925aec441089a188a5adc0bd00652d66285850713dd2d5e34285e30c3d1b5e36b808e96ab12ec25c891a8daf1ad43d586d696a7025404983a696a3040428a84a6969f118c22f8546969b07fc2e885649697194c3344b498832108427d4b47808e046a35dc7870d752d162508562959f18ec5674b43897212f44154b41889a13da59fc4b90962255259ec63f0c8222a24e0c48513812cee03a8164965b16fc3114b1d963a2cb21f2c3cd07c92ce62bb85e30c492cde0a484fa966b0fb42524b3381fa12a2598c1f904812c861f38b20965f03ec08c4b2d8c4a189c226859308552cae0db81c509f12ca60c580a0964f)) (q (ReplayFast.packedGroup 6 0xd841d646b3888e0f92350cb910c5e157a038c6a10d6601c262bc65b0cba27ba62ac0ed094d27962d585fa834306844f247738ee6157a629c38f0bd931460dd8c4f85f20f0a626c8990cb222ca625c6390f69065e0cb83ae98930b442d783b11366199a132c2b103ae0992549c2fd1525311e1e88404988b12042064c438d821c22620c6330ce92dbe2d18b6e9593078416685ab159130fe18383090d2d2cb617b847f165930f633286550cae1cf261dc9ed0cd930e61bc883c986f19cc4f485f8986b29e4619c9eb0bf530c60ff8232985f194c3238676985b30a42d989a193421edc3334c2b85ea0ddc1e14c298b662e8a613c2b904351b4e1a183450b1604c4369873c984b16bc1668ada91730ddc45c4c23911a0dec426498390a203a44c14c21907603a43ca49db85ae276a60fc331066e226a60ec4bd10592ffe4978bfe9813246c1f68954930721440708784825f04bc4c14bd997b221f2327cbfd0c9d2f662d988c496df15345d14a3780ea05b245cc3c305e62902097cbdf0cb204bc45c87cd104e209460484bb16862f642a48543104220d427f8483146e2c8c40b4a378c760ccc51b8b6f0ced3026413865910360ce41ab8a370f3e1e844f387b10cd2138c4158bd90a8620d427f863b0ced2a8660483ae917304bc5ef84bd154222e260dc6f30f02176a5c2c50d0bb61cfc3ae4aa1867a130c25b8949128e150c5c284ff12a618ec399879f13ce2bfa45cc4bd025e2f7c46c8aa1129e131445c4c1981d203843d24c178616153c35e4aa186ae0cf432c82d71296169c5508adb1292119c2a44c15861a123c35e4c1385520a8c1164c0d8cb20d744e54c0982e20d12601c2a30e6930062a6855481e30c1407883208b9f0b142e74be98bc21a0259ac7370a9e1a6a097c12f1307206425e88be8c9f2f0c5e289ee8b3f085c2b6412f97be2cd44138be90cb204bc2cf88311306300c51b8333102e199c3d789e7146e20943e684bb1686193c4108687181220d24c1c59f106220b42d38351025e28dc199881706b620541ae88110f9a20946008bcb105a19642f98c0d106a1a2c31d84bb1042260c3e08c09964619dc24184ff0a81260e25d882116d218ec19988170cb2282c3d88c130cca152c604882f0f1a0fb410b89829827282c3d88c118aaa303e24b8664981b1a1c5a1412f8cb21e843d8812f0cce19a4271882b0d12300c418412f825e0ccc40b88250f9a0d441ad835d102a20444168c01179607b4606859b0b4e20c417a86be981b0d441ae882d10221e9c36e87a10f62282c32c866509c620ac344883118130ccc40b84bb16d2125c41085550ab6152c0ed822b105e0c542fd83ed1796172410b8574825f04bc418859f8d122d0a097c7a10f6219646048c030b3e0d6c32c87a10f62282c33284e310561a1c41a8c0d025d2df61828348825f208c40e86590f421ec45f5866509be1cf43cf89e70c762ee439484e310561c0c41287cb0f9a04bc3248b7d177e19dc53484bb09fe205c410854109062c8a5bec7a70dba1ea437888230f9620745be86b7016202ac11a81e3105904be32c87a10f622fac33284df0e7a1be43cf89e70c762ee412a87290eb2138c386812f0962143457f4c0d97a220b2097c30d025e0d222cfc7a10f621e7c4f386590b3e1994271882b0d0e20d431d8bf097d3206c19c8be9146f194425d8b4316d218ec4108835146e302e28984a497d3206c1ab833910461f2c40e86590f3e1ea43d089e7133e1ec45e186670cd2138c21d84df1056302c4188683106a18ec5f483af075a16245de82d513dd302e40d83570cb21e843d88c098cce300e2d3882c966b2f7c59a84bd129e300c3448c0589862522601c33d18061e843d887a9133e1e7c4f3892711e61fc432c88d906ae2f0c5e28bfd0cce19a4351843b180a1cf426e84c912921a0c4a98c078c762bfa602c8d906ae196460187a10f62199c2d0894a98071944261863b12921a0c4a945b98b721dfe20b877e98032fd40b64bff8ff223ec4f74bfd85aa067c1da4bfb90a60df44494bf9909a0df44464bf792da2584341897097d318ec33a4b3597be2fa425e8b3497eb01d45914bf3898a245a59ac8d9067a196426189490d0e254c31d87330f3e279c26284b7122e251c33b8b9909fe2cd44a647398e7213ba5f8c5cd0ce92fbe1bc837710712fb642680e101d21e725f5c4e90b5a19925e8c54f17a12fa62f9865907520b5c1ab86910d1a12f425b89470a2615042338adb17cf169c4a54be5926623fc3fe89ee934f269c1d646bf8d7e2c8a5d7cbaf07852f8e25e8832920b0c7c482832097c30fac2b1404b8096078c11a4bdf906612f44a845cf8b9e17ea5dbc59d176e16a43944bdd861a1a6a56bc5fb0bfe0aa456b847497b72504009800900221e6a45cc4c3122e22e44a447b392521eca5eccb4317062da25ebc62b0ca12f5623e854497a714442a24bd183ba155a5e7c355033a0eba5e6c1ed156e004a00cc22d003208ca5e5c0e101d21e625e4c6970d361adc2e78736978f115c22e85fc978b06541d74bc385860eb25e0c7590a192efe32f817b0ced2ef60ba86769777117422d867287930f241e589c69773197c2e98674976f16742ad83d90e512ec64348bb0976b17242b64bb383ea0c525d8c009002600443b349d393a60eba5d7c38b15152eb62e886430ce5) (ReplayFast.packedGroup 6 0x7565eb855680ef229c25c88ab037e075403b885b097a12ec40b88a101ca2d820eac4b911561f7445281d50d0e216c6738a4083ab088c4598883116222b42d387dd114a06fc3438ce9117229041c3839110f6170c05b80c3113231340f08a5d06b6136c68d866716922b943d788af0e1a2b2c47740779166220c45888ad0b4e05243ee88a5116a12e445581bf00ee076c0f0831510f603940708c211a5a2d7c26d812f04ba1f8c47c8a1680ef220c45888b3115a2f4c45a85a7037e01dc0ea8817025e0cf41ffc4db16bd07560df88b3110622b445881d502ce12ec258811d024622844548ab30a1e2a5c1ff854083ab22d432985a7114a136c33287b50eda332c56188af114212c408e812311522ca41f68535094901de0df8883116222cc4568bd315ce22d432985a70fba229425e881700ee136c33287b50eda2b0c450812300ba285a03bc1bf116622d43298acf110622c445685a70fba22940b68167161200a409f879503da075443d85c3059a285c58e80770b92348a5e9c0e51a3128362e88a0c94bb2f4c52e4d1d84b20a4268bc6250886187a441cd17037e06dc4414d179a4e345c17a8d1d0fba229450b807502d2263409f85bf0b7a2e82693cd1d1a2e1f744528d2718562d4c3448d290fba22940b6816715ce01f403d8187050207b414680a10f2a0aec09e8d238b322e8268bcd1705fe348c1e14d2981ca220a68bcd171a511bee2d981e10df534b619e80e5102d34a668e87dd114a059c694841d142e2acc0c387dd114a2a2c1e18689023a220a694cd1d02da34a40404d238d12348a694cd1d02da00a418a4d1d9a4606fc68b84f51a5222943ee8a8b05ea0bfc68e4d2b826e0592694cd23037e1a241e14d278d0a33a468f81ab151534963b68a7c9a4722ac690c4b9114d347e1e182ff148134760c3831502ca00a40404d1b89e613d45d04d19897a205a68bc0e51a2b205c25e88a69a270f8c0194b29807e0f0c15680bd16512c2606f837303722c225a4c54b10b630b443d49e196922782688cced03b20acc1d146d78dae0692687c1ed03ea1e6a686ca7315552c2e0f48b0a976b07e45da4cb98b7e16f45ed45df84c216f42ef8598989304fc26c4ad780b60462327c03b0c9d149e32185268b8f0d8462445c38b86107c2e348f585b623d2327cbc715ad0cde19b864e979311745e4490586622412649c57919250f5e1e283d698a710a46294c6788ba319a63dc64b18f52d6622d8b58979b0df45e64693878a1a4a3d6c5bf0f5928460218a1095eb0d7457a4c5d8c823172644c5bf19112ff619b8bfc97030bbc5c0498f9972263a65dc64719751fa63f48ace8133024c04c4c8f8aee323a5e5c0e5179528764438a1c937f22f44df4749808a1d221f9c04507e50fc602283f09a170dd40b6816700f604ec3bc4cff928a002467f4d0989a61482683c261069d34163b7866a9a07166c3364d018126016c085812099ff251400980110ef1276e19b89da8d7f0dec35f4b8183e22e02502c2130af62812160c5ab058217ea67ecc51164533ee3298cf98b4e199267bc5af12dd0fbe02283ee99eb08342b64cbf997e1f02679c7b10cd933c608384ac99df0dd409d816a87af0f4c1eb899a99db062c1954ceb8b36187a674c3c3071e321a621c64b18860c9a673c37918a11dce3b985f899cb1dbc33640438082010c19549a18b4e26846654ce38482008c123405385de014c0f8824899c3084c1954cdf8b5e29e24ecc3ed150e27642524cdd8c86176433a4cdb8892189a66cc6530b4e31ca66bc1eb03e61de266ac5a71869334e1b08a2c880f101c668c44907c9333e2e4856e999b236416888889997169c53e4cc98c8e1adc2828676998f169c3298665197b190c65e4cc586fa0c52661c46508c61a02660c5930be132fe3d88a2c997b17443d789ab171132ee18283269973106422f8461004a100a65bc0610491298602f82488a4f1edc36e87af13ce174453085270ce532d610b832a996701940904cb1823a00840904a4394862bfa657c6530c8617444e7ca79139e1eba012c02507c932b612080bd048932ae3298af28d2b211c34a45738af60fb42b94ca9919a0d7442b4ca785660adc0ec4ca588c2118c2564ca386b20d12605c01100260f3c605878696f716f45bd4ca18caa16843334c9f8c6a155264ec1f9047d2cd62a68b3499370be45914c6f95c628b2393c4e118dd1a4e349872707c132664c88a78992f1bbc11a476b8ed6155a64ac0ff024105fe091817f023d324e10982470246047c0bf8a9299230a6c14885bd04cd321e0dd8c86991f177c5434c8d85f60902645c5df0ad932261788ab6990f06ac0504c8582ce0594227808095132ce463e8a88815302a4641c0ab0bfd32060db83c298a7134c629868098db31b43334c7f8a261a0c3404c7d8bc6063c34041398272136263dcaab03fe18dc2b04c7985e2187a2d2c6550b4a199a63bc70313560c8c2b180ed07ce12aa621cc430ac52c7658e867498eb1f04505855498e72e442e88b1c98e31374637c6570cd1068e16a81a30769317e2e88c5e98db18bc2aa4c6b83762c8a326c64d0cd931a62aa862f0cc923d616388f513de19543334c678ba617344f74c65804a00c41224c638b4e2b6a630c7b114f1317e5c889e30ac928ce32185d114653176197865098b710141e8855498b3))) (q (q (ReplayFast.packedGroup 6 0x166c4a08d2d114a0ccc3208651127a263c30789410f421ec4506898f127a166c30786530cca24a426d84210846117c2318419097213ac5d289309a5b0e344a2863b153634b4328833d1a4d34b6691845f08c61e843d8866509b614fa694ca9712621a0c6614d27969e2092421cb6510852d3e0e28b4e936726cc62c4d238842108c20c86590ca626fc1cb894499cf24f4610886919ce0bc4232845f0c4a346e2be8915922a12ec4944ce7927a183c4c74c9982b20d3a352c6a514f9308621184190b89307e19d83ac982312944964bd7872e22925e4c6530842108c22f8463083229e4332836509b62e9634a81bf0a892c3618480ef06452afe4a286430ca624d42a586510f42282c3d88c1112512a6e54b8930931f24a425d898f12292a5e25c8928941b330c4a249bd860a23f44d7c9af0ca11ef619c87ad95362cfa355c46108ca15d2316c36f18a2285a0eacced07260282087c36118b226cc51640ab815634646108b0b021e075442f828d865e216a0eac10f0156346461081d5051a09741ba8c1f03da0c5414c80e50b7e20c4316881a821f02ac68c8c2116160dd4006825d051a07544de839b0f7a283435588b111c607b4148829903b20af4509844d03f2043c3d646ab86ea097414681d501562c2c6108a0d03da18b43554a0d801a07b41488299142611345e4816c937b02ac68c8c21161607541ba825d051a07b4148829903b216fc1558ba507491eb664c883081570dd4006825d051a07543d683950f7a02aa477ca0d14f91ef617285bf052d02ae1ba828d04ba1eb41ca87bd072e0754055800d184207b41488299057a2a5c2cd844d08861a3447789bd0672253c4b9897b0c86194425c87a912ca267c2a48191076526f6586895306722afc4de819102da15240728b42961b194c639894d06722afc4de84b9032215244b148ef91be23844738cd911c51eb60ea80ab06ea003412e828d17ae1eb450988ef03d21ef414c813719cd1eb612e8b0d052e16fc3d64a97857a0b9454b4c9981ca05b25ebc22311df0dd412e828d03da0a440ec82ab043d07561ba825d051a3264146825d06ea00340f682910fc607b41ba81d50d57236418a80e50a5f12f440d41d591de004c2de859b06ea0a3412e834f026e1ef4297896d10ea1aac19c81ed0522076415e81f9045a1bac3538a0b0f4e0752355c8ef002616f41ba828d04ba0d3c09b87bd0a5e21d419c800d06ea23bc12e828d03b60a445098013069e04dc3de83a90b7a348c06181d90a5e02ac4a78bd7072e085c4bd868d12e60c54329863b153e12e459f89650f3e1aac2a24bd786ea097414688ef00260d3c09b87bd0b7a076c0ec81f905220af4297887511620c540728831021f31743cf87a90e06267c378810e8a5f0dd4146825d069e04dc3de852f03da0c545e4c86b01ca2de625e88129373039418a48eb89be266a3d6c1ed04ba0a440ec8ca7057a087c1cb8a968a5f18b4477801306ea0a3412e834f026e1ef405585bd0752166c12e8375069e04dc0f6829103b2348c65380bf0186028c10f83970d1a0c5454f82d7000e003c19c87e90ca21e7c3d487a713ce267c36e83b30bfe17ec2a4858715e2194c5af86770ba62ef4218852f09922ffa349c4b912d118b605587ad0be63084585837504ba0a340f682991a46346c34988ea821f0ecc18e810f04650c960f183df14950c76192862d06391a4e19680a30b4e0b5c0e4864118ba26f43cf87a90f421e9c0c887030de2282c3d886dd137217fc2fd828903b22f5c0fc81e316f22dac19282330c660c242aa803902e619941e2842f07f62f2434948eb801a09741ba8a5107360d3c1468d19114e07b414880bf018612e44558315153e23aa68dcc2116160a3412e83751a3607b4691c29103b20aac1814d1b9a32308404a809307491eb668c8c21161602ac1ba800711de0974146800f115a07b4148829903b21eb41558303014625b412e81ed03b207e41ba82990b360a4415e832d12961ff447f81c91a3618b431983090ca21e7c3d487a10f4e1c0c4cf86f10f621b7419283b3003219945f585fb02e62f2626f8bc89a3709740f681d903f22de6196864116f2317268cc25d042e07b40ec4ce7889a05a25b5c6370c560c7a527c9ab13ce28cc5d683e716d502ae47780ab149e32e44bc4a4f86ea09741468c98815725bc00680ab06ea2944146839b0f7a0e5c1c3814904ba239443b88b306720b5c3208c5d137a1e7c3d487a703221c0c4cf86f10dba0eb44dc8a4f193307b414c4a4f9216202412e8269067e07241448bd703c60da438a869b0612293c18f4bd7949e08b24dcc2970522166c0ed85ff046a119c4dc40ab86ea09741468bd7057a07b464c837504ba0a3414c859b12fa02ac43b87bd026e0d3a055c63b121624fc40483390ca21e7c3d487a70e061bc436e85ff0bf6174c2e8897503b207e410b8233003222cc055831f064a26f461f81730d6d32664728c2186ea003412e828d0fc62f5e0f6829097a7169c5af4b0b841a2c2a5a4cc990e651ef60068b0d05de1ef2565c2970522166c561c1db0aad2a5e438887510f2336443943fd87fa15b41f94a5d90de0b5c4b24a498ca62922146c25d001a23bc1ba807d00ea004c50b8a51069e061c53283a5194e0aec14685989497169c2ad48f98c52199a477c375027e292a2e1c76d13be) (ReplayFast.packedGroup 6 0x25c1a8835706c20d8c45e8887108e07bc6108314812f025c43443038e1a267c3d88345075a2a8433484cd11e90a0613e85a7013a229447687eb08aa0cbc62e879f0f521e84381899f14161ec419083ad075e31b4336817305b60b1c21b89ee813b027449a409f80c608fa04ec09d0676198a04ec09f013a24e204fc27d0b4e348c3d6409d812e21a42308465042615d204bca97110e025c111827d0be6027c22f830311ae0a0404e89410842108c20c8d2908c60d441b183570d2a26fc3d5834e88c709f422f88d705ae234423188a50c820d2a54bc27d08be235c16b894111a2118c4528a0d8c82269e32887438f52267c62c445f813e088c23189a7122a117c1c3894504fa234445286410ca21e7c4d5846108ca24d45068742934f117c54b809d069d117e54b894104fa234423188a50c8219443d087b1013a10842118419117a196422f835d0d2a24d42d3866509b624a425c89a712612afe074807b02d5117e23188a5117a250432c827d11a2190422f4a97928209f44688463114a190432887a10f620d441b58377117a221c32c87ee88c7250469188d104fa088c2f98461013e025c23189350b4e2a5c46b8303157e265431f8c10957f0a0404e89410842108c20c835106c60d5c1b08695137e221c1a78d290f552a5e4a0827d126a169c49488d1071a25143998b4916be12e43d084db12621ec455f809d128210842118419070222f41ae8695134f06fc09780e502cd234619988a5067a198e4128ce711a10a0604e8281067a0ccc41288a501be03ec06a42818cc60a0432887a1018e24d449487b1141609f44a088ed0fd611542d38bd1064a1994324862f187a0f642aa4663934e250413e82810ca21e8450580c711da1fac22a8663126a2f4449484df09d20c9434d8737092e30024d3c94104fa2f5c4a0827d050219443d4899f0842108c20c8995169219644a289bf070e235c496c2d7075916b62d684ed0cd9234649684b11251117e5eb8994850311842318641114a18fc140434b934e194204ec09d0846108420c88d1069626fa04ec4230842106446889bf152e24d44a0827d0b4e117c04e84210286031c20c84230d2a23444df8b870ca21e8464c836311ae33c4494894509d62d7a678c423084210641c389be993309f44a085a714162f443d888ed0fd611546368aa50faa007c34d4bd78b4e24d222fc4230842106446889bf08be2a5e19c833311ae0e04452445f9a6203942118421083223444df8b87128209f42308465152e19443d08a0b08be0c5449a81db199634bc49c445f8846108420c88d1137e2e1c54b88a5030a108c210841911a226fc5c386510f3e1c0c22f4b878c7619045eb8944952f108c210841911a226fc1a6827d0ca21ea44cf8d3101ca04ec2f985c1170e09f44a082230be6027c04b88d706060b5c62c8a9691a334c413e89410842027419f8145028e2acc4688c990ca21ea44cf8cf111ae0b5c1ab83ac99e306dc06e811c9933037419c88d7170f06dc08e48d188c2118c31f8b868fdf16bc33347ab84fa17cc3f7809d012e108c20c87ab00f6234254bc8871a520a4a506c1ff171524f60728ae6922b075c10d46ab86c230b213ec27d131d10ae4ef8650866f03ec195427d84fa2502140ccf1125909f6355893d152e24c45068281114a0cbc62e879f0f521e844f3899f0f620cdc1b08887152e24c4211842108321aac49e8a0d050222941978c5d0f3e279c3d4899f0f421ec419b8357137e10ac13e445f88c2118c23284a701da0c740fc81ff0e8509f634a837d04f90cde47687eb08aa349c4a28653075a19dc33a8a7916960ebc2c482a30876132419b442b91da1fac22a83630e4e349c4a28653075a19d453c8b4b075e1624151843b066f2ef405689ee85032a5c49886ab0842108c20c833706a20d841ab8363110e26fc34a827d922a24f422f846518420c540fa81ed085604ec1a7827d0502188c0b2853d02d530863f7809d012e038407487ab085607b464c8298866f24f44988a0d066e346c4344a0d8c7628343418944866f0ce469184210846106432889950f421ec4334892909d6137c34a8c21127a24c43d4899f1a461e843d8866909b610ec11188ed0fd6115404b846306fa34cc19b8825037203945b8816d062a00a40f68065165e10aa699c5a11269349e48a893d08be1194341862319870af41d6489f83fe0c72355c915127a117c23288d70d5621a42be82fb0c461a2444f4ba583e2009c14d4abf86a20ddc5168886908707bc18a46ab91ae245449e845f08ca2afc42188a50d5624c4344862305ea2e944434ca5897a349a5d2c641198625144a086510f421ec45d248fd860a23f2355c6ab11ae2afc42188a50c8219443cf8703096624b465280ed06391aae42188a503f207fc35589389087235c4218d3197922092694c1ed03ea10aa5e4c4bd12512e965d28bc8908724f44218689169d339e230846316c92afe49e8333067a22944128abf0d12210e230846310852afe55f89409843221c5d2c5b312692afe19988a51a460cf44128915127a117c232862305ea221c49a8abf185a152c49c8577169e227a55fc421084610641ad8381137d24566108ce7174a235c19c893d131e166c2108cb9122a24e46948abe922b15dc48a4a0d8c762832697c3290ae934b613485c4974b24f44c7860f19ce)) (q (ReplayFast.packedGroup 6 0x50a4f1c0e7176519c633889e30c662aaa4f1c5d1172219c44f18c7a8e0f040425346718e0e1f0c38486c103fe19c45c849878ba219e43e487c50e161b044c34d518276341c00845058a0a35426bbc1ff0aca271462ac3e718a935d60ff8b889ae70a841518c4198820c7a51fc0df01ce1d9a3bfc1ed147d14164c08505140d15660f185588a0b1a4c6ac849d0efe043425c850512a219443cf89e715fe13fc6b78d71897e245a6b7c9e70e0635ba282c505129935be1f68a5f122303b44884d6d83ea1dea690c19105aa0eca154c2a9063d14162828b3e92230c7419081f90c6624423bfc6931a4116ee3528a2107b21dfc2dd4d6b85aa066c1d94d6985920d7c1d64d6786c626d45a54039807200ec18e4d658c5e1daa6acc3390666226a6aac65317d6319a613c2c918b12ffe21d855a968b15c42b581d3184d1b1e4d5870303fe343444f8b6b16891b0e4d5870303fe2aac686889f18f60c1c184817b0bb203dc36186c717fe1a5a2acc3df0ab130ce03d816d02ca00cc26a8c329a1b1c0c4f38d0c945f2cfc1ea8a2e9a370f5451045058f521bc43cf89e713561c0c0ff8aab113e31ec5b58563061229cc01c845d0bb20f1c28280f70d861b1c61f8bff8d760b5400c469397fe254c3498bff97fe355401f805b1aca35641098ced1a3602826b2cbff1aaa01841f88ac5130135565ff8d611aaa26026b1c9ab13ce15843178bac9aab040c6a48ac5144635526b0c0df01f6047a6adc57d1ab5357e27f86769abb037c3ce4d5b890a102a69dc2d719b12ffe5ff8d3b12c626046acc1031a9212ac65a8d5781be355607383ce9a97092c0ec4d3b9a962ffc06f80e71a8a34ec4c04d458972253269dc103095632d41e74ce786e222525ffcd4511ba2ffc437833901ca21344a48b3f09621e7c4f387f9125e259c329836319ba23c25ffc86f067235244aa8ce71186197c6aa8b3f1a760ce43cf87a90f42279c4cf87b119ba19dc33a83ad0a0e142c2ea896705aa2d2c2768bfe9aab043449787f90cbe0ce44b383570ca21e7c3d489e7133e337433b850b1a4d339e437833912ce194c328879f0f42279c3d88cdd19ce076c32987fb0ff223ec1ca896107261a942d885a10cee02840518b589aa72f0c64d83ae9a8b35146a8c4b911b1353e2a58c289a8b352c6a28981020612ac06f80e706560f3c10a83a3031e12a26a2c9810aba040c255804306562e7c1f88215072a028458c8121036a12e4435895110920ce432983631a8a19426a6c4b3128d352e4c08d498206351e08f811d01761faa674c35f19d12d1e11a8191168d35163cf87a913ce267c33b85298a520eba6a1c3f1158933ce3d085a719e535060f4823f05c20bbc0504d3f81ce288c3ce4d3d83d607cc3ce4ce7862a0dc44b38ce712c134ee1b189669a730ebc1d680ad057e1b5a071c0e301ba1e7269bc1eb03e61e4a69ac1eb03e61e92699c1eb03e61e1a698c0df01ce1e92697c0df01ce1e1a5d7c05b036a04620d4c1a9175d19c631786710ac134a6172829a973f2e7c195459984c21662693c3ad075e0b5436b40a7814e1b5a58cc03f1631348e005813b1676028268fc455030e059268dc2bb152133f606f80e70f2533c6275894899d30ce416483b499cf334c4464ca58972251a64dc19303361a7a64cc07b0f49324e04981810232008c0324c878ede156a63cc21303d63442322c9530c8a251a5e6c00900262f32635c4f309ea2a2261ec38918412ce62428b389867111c27b4c21838206bc0504c1180ba0482605c5a7111d2fd62bc8c7897e714643404bd781fa047a5e6c0110f312f2608e81230202016c05042c7858e0eb25d7c1b5014127b60ce89ed0c592e1e004801100261dea4c5c00913152d3e49489888d9f040c52942f785ee06d43674b298c3a030c30f4b238b4e213a58dc04310d12bce02e8af2963301740504af3836a048a56ccc330ccd2a6e3218647115d2a5e2c48c02952712f45f94a918aea1d242b64a8b8af2178c2b74a8980120044009878694e30b344bd4a658022004c004878494a3178c63f4a418bc615dc30e4a3b8aee2a4250bc0130ebd284e2f1856c8c5b18a45794097812e18b20eac09703a902ae04b80aa9423025c59449e1812e2c6a4e4c09719d126fe04b8d1e8d7f025c35f498f812e326a4c5c0971815251604b8cfc9283025c6354939812e2a2249ac097192524c604b8c869173025c45c4929812e2a4a476c0971799235e04b8bf491a3025c5d74009812e0022008c097002122f604b8ad88fc7025c3f14013812e004a452c0971645221e04b8a1290d3025c58c4847812e2942412c09714810b9e04b82e685cb025c17247eb812e28423d5c09715151b8604b8a708cc7025c4e44465812e28ea231c09714c9118604b8a168143025c050445f812e262a22ac16502da13540a3442380fa0a445b3802d02d9108615e8248883313cc62442818c5616ac5d1427d92ea22542ef8978847b0b441a9809d865e0eb204bc9411252025c4a2809d11ae2a6c3438ca4812f09f42f9866f05021a2c29184191792209404e88d7012e263c4f080e5127a08f40914419813a235c13e85f30cde0a0434581c51a610a0604e88d7125234c425c8b4f1261000600086e103cd027620c809d114a24d413e85a70c820cbc4ca86330caa195c140441984fa17cc21184190b82) (q (ReplayFast.packedGroup 6 0x2e2c70088770ce225e2700cde11a7621d4402893b120e1b0c4584d3b8ca6317e2e88b958cea10ae21587c2971737845ca896f12f220cc328879f13562e2c0fc84b1155a25725cacd9f172a0d8c69d8c5f1062214c08181b91bc7039408e4c5f8ca615746f18103158a0cac1f381f918bd34ee69d8dff8962256a69dc4b11a75378e6f188129a7721b469d8956972b194c6f08dff172a20c459f8d490f4203943d889cb10a52e5632989cf172a21c26ffc653096237fa09ec13d16c537fe436895712b6169c3de4c558e061a8462a83208dc71554600854f16d61ca437182049bfb1b8c6fe8320939f17442d38653139d1ac602786b108e9285e0088009142d37f618e8307040937ee0de84649bf30d340b2417582ea1b5a6fbc07b002937d62fb83ac839b07341024df3878a0f2c2aa4df18ca61ebc3dd89e7133e19d457f83ad075e174c0ba82db0dad2f1e09d8ded02cd27a65dd89e9178d37be03a84649bdb13cc27a8d508ce319c44594de997860ebc0ba8d26972b0b5c5ca4de3906620c44178d3b1059378619d8058826b15f44948a61041e0902082c105026a0352530c57d125229840504c7380c227fc08f810307e5016602c8c731bb20cbc1468de91bc6367c25d8de100c227fc1f68ddf8962377a6f5c1b901ca048a64fc65319a6327a6f4cddd115a0a3425d8de10af6169c1d585c909622a1c6ef4ddb8ca632bc64fc9cb10f6336441d4b1d993e126a1d5c6530cea2c743e083ab18c1375e06c849a98e701646eb8ddb18e6379e19788ae98e731cc6ee4de3865e22c2155c57d00c20aac1224c73897637846cf8c73065e378a155c249055624a43318de5820204826f1c061116222b42be854b1472311443d83d119a616cc5124de1865e2282639cc731bb9377e19788a89bbb0cbc4594c738ca62e443e087b118e6272c6578cde9bb701646ecc32f102d375e02c828d875235641464dd580b6048a4f2c2d113c928fe1098a90947b198c0904085810a069202cc0591b3e19bc1d48a3d097628fc6ab8dd10426010c6768a910576198c050805b169e17bc21485210d1a2c5c6e9c4b1123137466ab8dcf8962256251fc059147a0ce44398a3f1b9b12c44364dcb8cc6047409180ff163128fe0818d49196a28fa590c219074528f602c8a3d1b822c826e4c1db1b4a366c2d58a7c9b8b166c53e4dc19b6a355e0818d49158a288c6ab4dbb86be066c16783b096430ce443b4a3d80b22c846dd84bb0ca615746cf8dc11396370c0308d611b8a27fc1f981031a92288c51e8dc781ce1df26e2c96d10a6366c66980e517f60c526e1c91d108a334c66c88849b8315743d789e715fe13fc2588dbd00c22a146dfc3f312b627fe2be89fe9b7b0fc45b289189b7701646dd86531b3e36f44e58cd30672216441b81b901ca1a4c08e80fb1b4936f62a587af1356279c57f84ff067212c44368ab982062d9419583e7157136ee19c88709643194c5c887c10f62272c6578b2119be31ce2d38c7299bf213c4478cd983de1a4a657c36119bd272e1b189ca964317cc5908c738ca632bc1d58c7296430ce43ec405990660ce44098059164220ba569cad316d12c8625d88210af6275c1f68b6880b30ce44098d9f19b220c4021882d16d212ec410857d09022b4c0fc820b041e016451c881506c216cc590405980b2017c6dd879895a733b456989291b1609026ddc0a10a2a368a590c54b14f21ebc3da89ab0eda158c590855499b3194c5c887c10f6220b466c85a7075629e26dcc4df0cd133562e88cd49b6f07ac3cd4db589622572477c1e10b5623ba6d9ca2d0b661dbc53e4db190ba0dcc41b4daf906e07cc3be4dad8a962e8a117c04f045d36ae010802f188936a6258888a9b4f20641b888149b4b36940f781eb03e61d826d2c85903ea07b43b34bb58e06279c47e8bb50ce9367e33783a91b3d368e08384a89b430c540558bca9b3f14145a14d9d856a26da6cdc1f303d600526cccced125208fa6cbc83710b202ac07080e90ecd365632f865b0cba0da438c873c9b270ad42f84d8b83d607cc3cc46b18d621d2a6b3c4eb1acd123e24789c6998b07e466346ff8e560f8216ec6ff05b9140632e85010ced2ffe21b8bfe95e3130c5a188268d27039466245058a0a2bc2294c0df01ce1de2282c52911ba1a4c4558d8b0a0936461ed80db093503d661f80f49b17259c4a484b116aa01846c08d8b109a13ac5a58d8f8f6a36364ef8c5c9b170cbc3fd87f9125e362c14e88f118b936064b383631b0203944264d8186a2210c52a46a18ba226ac4f386a08923192424849d383e61e6a294c5050d2612e445388d912a20cbc6c088490a5226e61a8836113722222294c32f0ca614a433485250a5a274c57f4d8b81ca2bcc0bf80a08a531ebc3dd89e7133e14a457f4d8984ba0d3c6538187074926e60f789b89b0f117422d86789b0b07c40f48794968f07ac0f987948ce30cb433849878d8a03da338c671130d1416282894911ba21bc34988ab12ce260419686510f3e279c57f84ff021a24bc47d87f90d86258c6b78b548d8f0b240f08b4707651b0e1968b3f0f3e1ea436386f10d850f264858653079131ee63d834e9b0706741b183ae9b0306742738d66922328c41f689109aff22541ab887c9ac717446b14d7d98ce315c33a4d7b8cf219dc32e8c669af3015c0194c7b830e) (ReplayFast.packedGroup 6 0xf631d8de1167e1e7c4f38bbb0792367c291803d0ffa19c201ec63b1bc22cfc3cf89e7177626ac6cf85230a9619c401dc03d0076158a1e4c63b1bc22cfc3d4899f0f42282c3cf89ab1bfe1234319862f0cb6197432983c9101224fc4b78d530e621ab43c585bb075a08942b184b109760faa246c1490c76378459f87a10f62282c3d4899f0f3e279c01b8d9f1bfe2eec4e5890b101225bc6a9854b0d5a15643c58b111196305433a869b0baa305c0ee848d0b752c4644a880b0c76339c1c986770cc613fc56583151b96076c68d89229597037c073879b04ba31ec3e884bb16e2248a3c5cb3f0f42282c2a585590f521bc44cf81e1059233a468d82350336013a370c63b006e20cc37088130f160d441b1835706c22f0440c478b90461f2c31d8de10dcf23c432846e18ca618ec6cf8de1167e1e8450587b113962044373835106ae0d8440c8815105a010c1ca83930dc202ac2a582e508be2b2c5e58df88dcf194c3d087b11396208c3e58d9f0a463784338458d8dce1e2a07ac0f50b191b46069811c8b1b0d5c18286531bc237fc6b389cb0326066c3d787bb0e061c344f3899f11fa29d433a83ad05422c4207ac6531bc20d8c6b384eb1396064c0cd87af0f761ed438189e71a1a267c3a88aab113e19d466e8d530612175436280f501ed04ce3298d9f0a4637846ff83631ace13ac4e5819303361ebc3dd87b513ce267c36a87510cea19dc1d682a30d76023c35b875d0da21e242ed84150b1a14342458797061230fc09980db093600740aa40f58d6e122c07a8d9116b138064ae8103106537fe2f980a78c76029a6fbcb19080937d606f875e9be337b436b4dc79b8e0c526f6c173177a18cc1904b1d93ce1c0c2e981fd188116a61ec85a9163937a66c38801118e197c0ba86769b9303ec3be4175875e0eb405681749aef192c6bb443f80c210fa477c2cd11dd170e2d385c297270d845c94d758c9635d2570c57b15c135f66c38d7c81eb00e407a4d6f8c8e35ba6bbc3331aed36661118dc89b2f010c6cc49bd8c8e26f25c9c3631725358e3218d62966b0f2c59a4d2386ea348a649c18b192527b61b189ec83ab010c0ea4d0b8156342a5e3c375178d35060068d408d4b18f435249bf8d0a26fa6adc3751bd935460e18b169937017c6ad477f86e21dfa5a8c3751aa118b61b1862c957f0df455f407786f201da56bc1c115ad2bc62918af0922b0ddc42142b185622452350c05b047d18d631a849a85b70b6c250c19b0769029e25e8037806e029c4bc88331bc2367c5a88c9b116612844ba86a118ab215425d8d7b12451a861af83551bd2232a250c5d10ca21e7c38189e70d4219d433c863309fe0c842508c5512b9326e01b80a71b2d2d46419880b127e20246f08d9f096212ec4ae892300c237ac42a8c9b12ea15ec1f6840b16a2120c0508a6b042215ba64dc6510f3e1ea4350899f07d60ebc1638731193537a644a81ef19ce2c2c18a8ddb81ce037c3cd4d979b8220ca053c0a71b2e3652478c6530f3e279c33a87a9133e37846cf852309620eb415188f09b2f367c05386531b2e272c42980371bd601846d0c4bb1241365e6f089929b2b12f44184caf916231d66ab8dfe97f70b8405049e98322119c2a340a7897a029a210cb910a9631d2053c0370cde0ea43468de113d2029c371842117261e8e32986511b2a1e8a5c9c35717f51b8e1b082d1154e32ba210cde10ca6367c4f486510f3e279c33a85d315fe13fc3d087b117d632bc5c88bbb14161ea44cf87030446337c2d38df316be136c26f8d9717261b8c1ea8dc300c2150c6f58191107221441d981ef0af610826cbcd9f0726010c25d83950cc6028458b8dc29b2b19443d4899f1bea2652053cd9f0a4637844f486530f9620744118d9510320d5c6f88b4b17d6029a6cac03713d220441b98de10ca21e843d88caf178135ee0308dea97f720f466c8d7e9783204440a81ef1b412e4e6ed881693d3194c0a6cde11326272a053c4df0e460eb41d788f508562ef201bc4bd014e21dc4bc866f07521a344b78de10ca21ea44cf82d7075a1e9c36e87a1141624fc4858809006e18c432e814d13d216a42d58d9493d318bc5d185ff0aaa10bc6ca414d9bc219443d386dd05ae2eac3d4899f07660eb43d0874f0f3e279c6cf8523029a053c6b58193093612c41ec8729178235ea01bcde10ca21ea44cf82d707660eb41a888330de21e7c4f3893f1b3e148c33a8677177a174c4f48855006e039411a8b0983b60c52557c4bb124527a627f8191127e202429181491ad612c435187630a1a150c2a384c707fb110427d40a7814e12f41fe88748ce31e7c3d489e7133e37a433b43fd906224ec40286531bc2367c291896d0ca21e7c3d487a113ce267c3d889cb19a6214c4498bfb0cee37a41ab88c901560ff426d84f309ea37b433280150b3607d403d8aaf00110ff605580e503722c246fb816c814f12f46f08d9f07fa204c32987d9132a2d7c1a8836106ae0d8c26d885910ba20dc5848d97037202ac0b6807b0ecd00de01b80a687fb19c43298de10ca21e843d889cb0f4e1b743d486f1133e1e7c4f382d713d219bc1d4868d1b3e148c33a8677076617242e984ff03222ef45c985a70ffa25ac36b8a77046607e42ba856d0b0a0fb41fe854697272d7c2ff84db172519c625e8670971713a42d886648ce3))))) (q (q (q (ReplayFast.packedGroup 6 0x161e27f879f0c7601642918839112206e46b78b71111613cc27a80850b0e2872331c8451176221448f81b901ca02ac5e385df0ebe01ec4eb816c810b1e7c4f38d870f52267c31d80591bfe141c285869d18061cd436d808507650f1e31d86c3078e2e3a310c0391b0e18ec5e183af1bda349a246c43f0c760164328879f13ce361c3d087b10fb622cc41d8653139e36ac0dc867510f60d441ab85c9113203940558bc70f2a01ec0b684db09e613d43328ba10b36166221fc63b00b219443cf89e71b0e1e843d8870304e2242c40488b30d8625d425d8923096224444ae43c99ade36d2138c653139507566b681d5106618ec02c87cb104609c44088653102637fc418843f0f3e1e8447889e70f620d5c1b083c915fe19d440c881509fe172417884bb104212042be86210b3616f43328bcd09b6312221fc63b00b219421e4c35106c220540f78c8884e318ec1b186e683ab18ec02c86510f421ec441187cb1ada148c4198653139e272c338881510220d441ab881901562f2c6cf831503ea1e645e3813b1bf500f62be862480772b741388d1a806b00ec3ff896f12661ff401e83c90c7600dc02c8d6d006a075421f8871172623c201dc03d0792075401d4105854605d201dc63b006e01646b686510f3e1e844f387b1006a00ec08288cb10aa21dc4ba865f1aae35ec10985790cea0fbc66741058cde0ea46698105091a24d40218a3d1b4a06e43c541d5807a0f2431d803700b235b401a803b03aa1ed44ef8043087d075601a863b006e198c3ef880b10aa25d407281d48cc72ae443b403d879235b4331863b006e19bc1d48035007600f44ba887719c203fc58383a28cc718ec01b8035007600f4405887712ea15e43314dab8c7623c26cfc00b00061e626c8c6530c76264c33447df8fbe04126b6c63b0cde0ea42828d9f104d00d601d80349aa7018451c4d198ca618ec63c43c980760f22688c91d0976252a687c4bb1041343631d895119cf194c63cc5b3132931ce25a891698df13a42dc4bc18ca61b225dac83706fa2162256c37306e220e2084c4ad0212136254bca79169610ec2648a9696b31624590c5510abd2c463238bb49603343c44a4ad38efa085c4284acb8b6631ba53fc0ab1831128616a84a08cc70e541c989290cc6028402d8b01024100c601883cc946b01844ff8a3505560fca4ebc4f309ea00224e7c2c9021d190e32189ce8da710ec3694935875219bc246863b1bc2367c021843f062a29fc2bc8ce1126a015463c89d701f60f3a53fc3510ca618ec3cf89e717761f4c4784a3d906e338449a805518f237223efc3a90cde12340218ab903ab084c49a805b03a9123607280df01ce20dc3be8579042631e40f58cad03a910fe54084b1097603940dc811d1a9203ec07f886d123234cc09a41059ba221ca01ac3c9006a25d425884bb12ba29fc49140358c760f2401e86531b3e148c6f0848d006a24cc3fe88c506ae19c432840358ca618ec33783a90ca21e843d88cd30cba28f45658ad30d2607b40fa803501f60414590832a806b194c3cf89e7177600d421f87de95a7194c3cf89e717761f3c21f883c95971e7c4f38bbb1afe1f5c3384a3d81ca037c07388390efa085c0f68d108cbb1ea44cf879f13ce231c1ab8bc31bd1123601e863b1b3e3784246884f01ca06e41b983150cba223c2dd87a90ca116ee4cf8c26891b00f431d8d9f1bc219443d087b119a612342dd8d490c76378432887a10f62334c2dd8d9f0dc206e41b983151b5202ac5e381f509621e1a370c4b1109516ee07280df01ce20e468c877c891b22444288693015603940dc81f5178e1e12231c0e70ebd0f2631d8037105e20cc02183c9102615e41098ad28793010c31d8d9f1bc200f441688110ca6208c3e585230c7619443d087b119a620541e48819087f0d5c33843c986fa02ac5e5831503ea0e5423183930f3206f4691403d8ca600f201dc6e100760f2437085bb007637fc31d8d9f006e28f4246855d1596355c1f9843f159618ec6f086510f421ec425d8dc2959718ec6f088670fa621741ab86e68b771b8401d863b1bfe367c2ae85ba95730cfc6d8883710e203940dc8cd3062a21645e38da4947b157432f86530b76232a21fcc730afa36ac21f45bb896212ec2dd81031aae010c4328393072a2c6451e45bb90da24640308dbe891b00f41e4cdc110ed05360f98db6807b18ec0a6403b8c7600dc6cf8de1167e1e7c3d089e7141600f41a883c90076197c329880b10aa1234465403b8c7600dc6f08b3f0f3e279c3d08a0b07920d443d887a9133e26ac6cf8dff177600ec565890b10aa232c4b780e50eae152c18a86750cee076c2ea84ff0b762ae4283895c95970d5c1b0883d10fa03940dc869303ea07b43ef878b81f6047201dc3510c76367c01d880b10aa12364b780e5091900ee66e83510c76367c1b0804307260e5433a86770cc602842ea80a30076213c44780e50d2619760558bc71ad900ee27f863b0a962e2c01d8ab90cba039418a8dcb03b6346c48c88e916b119764208b5910950f261a8863b1b3e37846ff814906c60d541af890b101624fc465889512de0e4c58886630cb619742dd81db062a037c0738acb0f36097463d84d7069d00f631d8de1167e1e845058d9f079200f432f8653101625bc42a88cb01ca0dcc246c31503b60e4c68d8dcb1245) (ReplayFast.packedGroup 6 0x333452388bf0212064422f84bd0a260e641cd89fd162e2a4a084c4bd114e0ed4079cd8d0e41024625e8949114e25444448361021a253c04888bf0cb20c1439f80f3128e144c5288be90c862b441d788490322165c31087b307e213cc08446438e3e1ec433484db0c862a4a048c4bd129e25244a8888906c2024422fc4b7128d024624e84bd0a2631fc1cc839b13fa024417e848708be21240cc83af0e3e1ec4549853f0cc6136c68148f18b7a00223ffc4f30f651f7e6568bfb04811e8e1098a8a8e7f19641b087050e061c3c3d8871d13751b9e16889e519ee17ea363c0e901c21de228dc9b700ea028209cc51b02711b0e1b183571079106628884188d7b178c2bc856c82d705ac05a81668cf317246ba46718e921012331c4851579042628c81088cbb06041d046438d062dd2310c6830902144c2a3455184fa18bc2a585510cd231bc33340f58276356c07a45d789b6299a098c30d026116664da86668b2f13d45ea445f88be26c4279843f0bc2262a2c3c79113c913660f0822c891b215427a8966875724ac1d5443f88be13d44d844158b7e01621e4c5b3109d0f1e2d98960875723dc3fa89ee86d313a41b442658b2e09921b4c5b70cd90aae13e8ca113de13a42d8866c84fb195c6dc42719776194c49f41d58616093c53a417595fe13fc26c40f5801603846778def178d0226677807d16a10166001807b03ea34a201dcd7f06c2295a01cc4b10976246201bc035007621ac01b8849104e25444dc8035007621ac01b8849104e00e466c8888807300d44a8803b10d600dc4a587f1124e209c6b685230c7628b401c87af0f76279c4cf8aff00b205d40448d38807700d44a583390c7619446b68827006e21240dc87f1124e148c4a88653139e19c44448357117e03940558bc70f4a07d43494037806a209c6b680370075021631d82d1069500ee435894b12a20d8c0428363111203d4082894f10d618ec0cd86510076229c6ab8132833715f46a9413398e6251a082c63b0f4503d61b1886b01ea01644a740f590d60cbc4538d570c76190c2d3894d0756172451f4085929600e46868059865e229c6ab8947096a245c2be80611ac227fc69a8045146900e64a8863b145a1ebc4f38aff09fe1edc36e85b30ca619bc1d4868d129e171c16889e90bfd00de01a894b11e61fc44938951067218ec32887a9133e35ac3d087b10ca60d8c4ca8ca1075e2f0c39385b1032627ba01acd6d006e021401a8871109e20b425d8d7b123900d601b863b0ffa24cc01a88ad11fe1b0c4b58d6d105a021442781b91bfe25b402c896f01ca00e4447837d020a0d5c46280ab0bbe2f1c3bd807b02da13cc27a8b868073148c31d836100721942042c037006a22b4416863b00b235b4042893311fe1ff44b7863b0d8603d4099408590e225bc6ff896d0ffe359c0c884b10976255c48e8061055604840f981eb01fa1dea01cc79f0e06279c01c8d870c761e7c3d4870313ce267c1d78ded1a7100ee3cf87a90e06279c4cf819a806f09f401a808503aa18ec02c8d6d006e00ec1388c5510ed09c6138835706c2194c1a8863b006e0164328879f13ce2bfc33a84ff0b920f1c25d866306d201842be8d7b147220e21e3c5c90c76016432887a10f62282c3cf89ab06ae0d842a584bb06d2370c2be806113fe31141f383d10ac628840fc81db04890da642c886510ba20dc24081b90a8216644e842718c760164291810510ee19443d4899f0c7601641d78855101224fc3cf870313ce37b469c8cd91129041631d80590a461944329863b0f3e1ea438189e7133e00e46c38aff0cea04141d6403b9bfe18ec33783a90ca21e7c3d487a10e06279c4cf87b104e221dc01d889503360d441aa88cb03de0c5407380df1b121e6a0cdcd87007218ec1d683af0336064c6b982dc807718ec32887a10f6209c4485879f13ce361c381803914161ea44cf8dff06be36ec1d683af057e064c35d808f0d6e1d743c48369007619d21b4c62f18ae0f642da85548077242c4f385230c7619dc27f803b0bb610542a6867b0a1a0f7c2458c3f138d00ee15e880b0076248c6da857d00c20aac59989f113a509f601a808503aa18ec02c86511166216c3d087b1193d02160ea8d6d0c760164328879f13ce361c3d486f1133e26ac3818dff006e10fc2468039078e021442a81b901ca12ec49183690cea19e4319865f09fe0c844658b7101da13cc27a86c704fa2f6a1b4c63b006e021425d892300b219443cf89ab13ce361c3818039078e148c3d4899f0c421bc46ff8587079219dc539865b0cbe0c7c1b481fd0e2e1cfc2ed43c992ea18ec3cf805909fe0f222c3c0391b0e18ec0f082c9182608d41d98a771be1021631d80590ca21e7c4d589e71b0e1c0c01c83c70a461ea44cf862106a2273c57f835709fe12ec3318085120635bc25888f6810b148c31d80590ca21e7c38189e70f52267c31083511356361c01c83c7139e0d5c25d86630ca619d42e48aff09fe1e843d88b8b0b0e19746b78085109623040dc85df18d62dc2042c5230c760164328879f0e06279c3d4899f0c420d444d58d8700720f1c4e783570976198c57f84ff0ca619d43d087b11716282c245850b010a16842a685d70cca156435e84db187e2dc469086b68cbb148c31d88510cba06e407280ab178e2dc43c284f309ea00242ccc5bd0b31)) (q (ReplayFast.packedGroup 6 0xccc328404b92b211b44bb804b0d9e0de46a289630d0e144c5d7882f038a2e0c2a38c5307f911b60258377112225d4367897306d6231c0ac88af06f221441a88a9b1a8a24dc48188010b5e19641828a79148a27343d787bb0f7204a4095812d0e1a279c37e850d14ea07544e987590eba1d8c12886490e521aec03684ed05a611b435a801f04f51b3e025836b118e25d40ac88af060a0ddc448837910a20d4440185f3123e20bc6a28963038a19045ec895916e625dc5c287af0d9d2e1632c870d13ce29d40bc89d319462bfc33a8251025a2e125b9c51316e5247e48f896a96e71a242a384871049247e0ac88af066a012c1b588c712ea0ddc44883510b03190432c8c788097253425e8159115e20bc4b58975129a012c48f8851188a19040e283c3183621cc1998b7305e616025b9c80308c2231c4c98c0c923f012c4a6882f036e039449e83c30972258c48f8873047631441738118923f012c41781b707860af449e81db02b222bc19986410ca21ea43788235008e37aa025c94d12ea20bc4b58803077e0ef46a289630096231c2308b7310a2039425d8af3123d2dce34389770ca61a244b985a702b222bc320894d029231ac27587af16be279c1998677097621cc27f84b1123e016c4ac848302462ccc5b98b1301ce26645b6844f0f0a17043bf404b92ea35144b1868712ee194c417896b0d1225cc2d38159115e19044a6830500960ccc4398bfb10a231ac1ae87af139a2914381870d13ce12c4094812d09fe29d45dc89590a1a12a43ad80ed0dca073465d4bfb97f633641ad8890809720bc4b589751a8a258c34489730b4e1a1c4bb83bd077e05644578b4916be0d741ad84db10a22244072804b02cd16060e28891100612c425d8959123e19443d087b118ae31ac1e182ad0f56028458c85810186354409084a3081531ae344868712ea25cc4bb84eb19f5315e1c28391118e25dc1ac865f18f225d25e9c4eb17a531561b28b489893190419a8994988b12e44b14c1b9006278425d84b1097a247c4ac882f180b01846f24bfb8b4e05644578641132a0cd425d882f1af6247a5e5c98f078505660ac8bca97b312c44a64bd581f6037c030838918420462367cc0d129905663678158975f12f44a646cf8d9e200c45281c10206048402e8d428d9f35144b18baf129a12f441786cf1797373c4a64bc786c216cc6364b2f81be2cba5d7c97711c2253401ac4bd00692e7e00780fb173d2e4e10586a1163529ee07d8baf1635188625e84b1097600dc4ac891f0c4225da369c32f0c8224dc4818651029719641ab8305065e19043cf87a90f421c0c386899f0f620c841a28aa1075e265433480c9099a052c36949839af612ec48f429d81ca05664a684bd105d023e0fa81ed0f09012e337833f062e023c43983330095023e1bd8149122a07bc4c1815905220964047404b92d6191c1828317024a0cfc1bd86530cde09a449b8903100219444de879f03fa1c344f3804b069219d4417858f01ca0a74047c187074d012e32383050ca619444de879f0f5207ec381870d13ce1bc453480f1069219d4077858f04aa29ec37b86f30096023c3c082d90bb527361a289cd0ccd0a7648a8873053a196418282690c820ccc328879f0e1a279c4de8b93069219d45ddc1fb183609525c9c91510e60ccc32887a70dba1ea4378879f13ce1c343818653053a09a449b8801060a26f453483490cea07ec5df85cd04aa1bdc18a808f03b625ac16c82350b4e320a5bac17b06412dc63d88a0b03c226c25acc36303c233a438f8a0b0f6226c2590c5a70aa92ac650587b115612c5e4c8866c960f017408c444b80c215ec12243698b4a0da413e8736805700ac22583e4895703f42554ab989ce28f247ac8f51a9d2a5e1e181c108c1242632f834514ea04a40958908951732c46594a7383820f0a524ccbf149123d62d98d048b6b16b447a44398b6a09ec21c855a94af197c33a4a538cb2271a528c373107d28fe625866a858b0b6416289ee947b16bc1b2866c946f19542d08664946b1cac3a34a219832212250ec4850c4928361ab89ff8ca618ec3cf87a90f42279c4cf87b115fe19d41d68a790bee2a5a2dcc6670cd210ec5ac85b88e170c14389870b063e0d0c0fc8d4a82f30d140bc867693fb172c59048f58e4e0eb41d7819311e927a61c1893093af0df402c807b157e05f40b649d386860a9c33a49d18eda277c1408650939f23e432849bb883a10a42e249b981f2037c08c44d9859a13624dac9e7172126ce1058d40936316cc552498b91be21fc0f0885e926b22ac19788dc92230df451b490b9aca2652434c6690cda19645ec47ff8ffe217c19e881a8fff0cec19c881286070d5c32c86510f3e1ea418187a0853f19643cf87a90f421c344cf87b106862a841d68667053e09ac16e473f909a1fec1348c23117a3202321c1c318421412084c46908e235f2048c4bd12a2024460284bd0212229c34184bd1112253c2d783a9199a0d844d986670b2f196421fc397117d042625e88890752130c4a48683129e33345064091812212f40218c05097a25441cb88bf0cb222241b083a90212253c66685af1366199a084c4bd0752043422f839d0a2621a45f482fd072e04241bf8da31a6a0c540758021047e0ca45294109837a10fc3ff89b0812312f44a8888906c20ea426189490122) (ReplayFast.packedGroup 6 0x293e3368966878f16ec455886f066619043288a4f109a1f744b3888d0f421ec41e3896719e219b2527c86f149e237444682c90b7622ac3ee8a5581e60272527c5bb11560ccc3ee84190c8222344b381b706f226fc4b285af132a19641c388c28fbb1064446896706b62954461838711b910662dd88ab0c821414527884d0fba252407284190976246a527c88d12ce0d943ee85bb1156190428289690ca625244b085b3145a1ebc3da89e70eda2dfc4c08b55100229f452781db12ca0bec2be8248900315ec45747dd92d216ec4558641111a259c43783330fba20041b2884c9003259c329888d18f225823eec981093a16ec455886f06661904282896712d2223449e81db129225842d984bb170a1a9448d87dd12ca15dc4bb45bb900216ec4b4863b0a0916ee2dd8b97972e0caa2ddcb9f12ce200446e888d06c207e42dd8213163625842d986670f5e1ed44d5876d0a9618f402d85630aaa0f9c1e883f7123610144c080c1162916ee437888d12ce0f1c40088dd06722e7c4b3888d06c2199c2dd87ba973f20044b386290cb22e7c2824ba780b60922400c801172f040c4c04801911a259c400835b0702230a400c961111a259c5cb854b10022b5c43781e1185a2b2c32c8969173f0e5c4614ad795ae2292400c967111a16cc072884d129213ac33687b50eda353c400886e972f28ec4ba8cb11aba04724b1ca6d01c604623d1c7a312c601841f74b0584262c144524b41888e1104206436f909a11840dd836f00ea2e5c5cf8165131a13545a04b9f909a02ac5f64b97909a118403a80ab03760dbc5f6816c951703fc5454b858e661e8450581e10b56156c1ec82cd13a21e442ff81e10e6612ec3d487a10de2282c11a855b01520f7c23a87470d5a12f402744ab87da12aa5c1c57f0d012dfe0308b7396aa2522251c4a302412d6e0ea890896af297c0904b4f83260eba5a2c6810c3e2ca40c78847055a2c6c1d04b3994762342588c05b114920064c0880116a909d613a826f0bf52c2e109804a95c303fc0504a9b961e25e20d7c29d14ca06bc45e4a9785f22c4a548c00f04ba02ac63d400380062f2a400c00310010a76001829c82b3000c0ac40f5800603d2543c00317a9190e001864293d3000c4f441a9800606a2018c003006129960018a968a37000c28d47df80061f7a530c00314c104d60018134931f000c4c74a5f80063082520c0031791258e00189629477000c61e40978006025a4f0c00313c1272600189c8937f000c4df46bf80061afa4a2c0031289250600189409123000c4484931800624c245cc003117124a6001892891af000c46b48d18006234245ec00311790f3600183cc884b000c2124a1f8006287a213c003084d1f8e00187e28837000c20d48a580062292443c003110d211e0018846904b000c41242e580060b92157c003055d1eae00187aa88cb000c232446180061182050c003014124261ac890894632f9c4a74883913620ec44188b0900712f43d2455d8aba200a047c55d011d284e2ae8d92889715745cf404b8896012a35ec6bd00952816509804a8f471e8c02549d99622012a4c4ccf50095260e670804a92ff15746de4977968a012a4baccb5009525ce59c804a92d72fd40254963969e012a4acca410095253651d804a92732b8402549379522012a48fca050095177e2ef804a9207297c02548e19616012a457c9d9009515ce2b9804a912324e40254873950e012a407cb970095202e647804a8ff7322c02547f798fa012a3eecc0900951f365ab804a8b3f167c025474d974e012a2f4c5e9009517ae2f5804a8be328c402542198432012a108c211009515a62b4804a841b08340254217842e012a1f6c3ed009517962f2804a8acf159c02542138426012a2bcc579009515ee2bd804a8b0715742c145778aee012a2f6c55d0e99087e2ae821e843b157410e45e38aba17b2110c55d044115d62ba804a8adf15bc025456d8ada012a2b8c571009515ae2b5804a8aff178c02543f38aba0fca1f8c55d0be101362ae857e808b15741f840439312012a020c71706cd002e34d800a807f01345bf400d8d4a007c2aa400b8e2a0d9a001c03f1016010c3208045001a000c020800b0f4a12c425c87f70ff61944253879f09fe144c4f38aff101d00fe0218317007e0034001804100160cd44bf87cd024207143d284b90f39010e02187dc90a3004c133476f8ede1b222c6c58d0bb920be2d3899488db19642364803857617c2400c061187a2c523c2c6570e6d1b4e2718a268c430dec1768a1a883306dc5b0429d8fc60f0a0acc36f13d203d61e182ff08c1023e24280950afa18946608662809725d46a28963011e25cc02588e1129a12f401b89770da620bc40186210386211a047c94d01ea023c43940f5809623840ac88af0c82379c49b8903100203d42da865081eb12f44178d4512c6260c428408f8da6012c4708dff12ee12f44178d4512c6056445786411bce24dc4818803100219443d487a1133e282c3d885b510a20a740dc8373125a0d8444880ab01ea25ac3c2808f0832169c03d816d09b613d43328a650c5e09842aa829107a22d6c42345b58f421ec43d4899f06c616d2463cab10f411b4e02588e102b222bc46386d312e91fbe32b84dd0cc91d8e2d789008d9f008c06246498cbe19da236c35b0fdd012e5ec804a87fb))) (q (q (ReplayFast.packedGroup 6 0x23ec3fc8a0b0f62199431785570aaa076c1e883d507b2246c28280c70f3a01ec6bc437b851e013c4b2855111ba29744b386bf06f60d8c2eccaa70cd9154603288c308320e1c4b445058b4e282c3d88bd1064a28dc332869b0f0912561b687e3052110664a4804f12ca19bc345806511860f1c6ff88dd06da06bc5a1437b8b4e25821b7c36d13d20a72032c04f12ca259c4a486bf078e01944b48dff11ba1bfc415868b0e661e841bb87b113c63034426873f127a03940f6818b030e03543ce4065851e21bc027896512ce19644a486bf078e24bc47d87f900ca23741bb836f1156190432887a114161ec45f58c0d109a10644f1869303b607b44b0859d0f3a169c19280c717a223ac332436f80ca0e3446e4065851e21bc027896512ce252435f8a5d06ae0dec4558065109a30341a5c7bb133e24b2032c4bd10561afc072834b0c7e35244aa404f92920f1c027884d0832043403288dd1ada25a41b788c306f622ac2ec8b1a86f7259c49788fb029631721b7c419009e213403288dd021a35b44b480e5078e09a45fc80ab07360e6442381a91a461e740fa80511865019624a8419009e21341e3826918460bd41d486bf051e259c07289bf15ce0dec4f1896903da22ac567836f16a6194c39988c30f3e0c1438189d9064215dc076806512c5125620c804f109a252435f828f10de0f1c1348bf9092a0ea417a89bf06f625a41b788ab05be230a24ac28f10de18f42f989670d7e0f1c134892f11f61fe446e86510f42282c3d88505118619641ab86690aa209f42748c1512c232842ac899b03ba305c24a8a2a8a0b18f428283c7108e176617b8b5485bf07fc4de404f92ce25243f9835106c623740278969137e2d0a027c3c712ce1fcc1b188dd05ea0d744618351129213ac2f986bf051e21bc1348653126a2cfc3cf87a90f4226ac3788a0b0f6219942cd877f168604341bd89e312c222ac3ce854b0ab207fc6ba80df0bb20c540ed84611a362a8c11880a305be013c3578700929b1cbc5f0493592922d0c1e389670fe60d8c46e82f506ba230c4a484eb0ca61afc39987a10f6219942cd877f06a2278c3ce80df16aa1fcc1a8896706c6237418a83c705ea0dec147857712ee0fb44c047f392ce252427586bf0fe636444b448638f6a277c39947f39292259c2758b5513021fcc3cf87a10e061ec46068a671186253435f828f10de0e5c55588aa8fe71afc59f894c8d7f0a3c43783c7067a0ce4199882b11ba22ac1bd8621871622f21bdc8dd078e0ddc1bd8a3b14350dee46e83c706ee2ce45cb837b062a07b40fa879d01f60efc08e437b878e0ddc07280e701be1e740e9821503ae297c50c829101660ca4090428f878e0a3c1bd884d0fe620ac4318335067622ac46e81ef06fa2b9c5ec82ed128a09040af86210c1e1afa431c7f310560dec1478335067622ac46e820b17b11fce1bd8bd510990b8617782e10141010e588804286f7052420c828f078e07bc5bf837b115624d41768377122a280407380df03f225243ce8b550412075c106819b12c2297c1488a190a960f0c090802b01721a2c0768405070e0f9c461830518850dee5bf8d611302040c69f8d48851f0dec426896717da230c1ae8659125e23ec14789650fe60fd44b085a70f5a16b44b988630c82247c45547f38fe625ce4b3837b109a2fb44618ac30ca21e843d88a4e851f0f1c0f7828e8cc7198c6e28972851f2fec04a8c09142a2dcc46e868517da0dec1e382ed051e0ddc45c80eb183702d4648428f85da26fc0e0805b051e092430880c4981328545b988dd0d0a0f1c1768bfb06ee0a6c05a88b897f728545b9882511b928564a48a15078e2d0c0cd8b54942b259c4b2896917da230c32c837b109a0f1c5b988dd129230343d78b4316fe2d544f38a15172215ea5fac37703de03ac6538a5e97db2dcc46e83c706da0bb40f78949070611840498bed07860e1c3458a6116a92fb65b988dd0706252452f8b4297b30f1c5f6891486f72f5420c415f86f624c40af8d1c97ab33641e3416b82d611940b34b7392ce2dcc4b286ff10560f1c66c8d811292213456184eb12c22f2e679865096e71bfc41583c703362dca5d7c05b16352b0e31e863f0c8225544558103130529b62be8cb6949f30344a44a35956a0a524e7c1f9191922463428890911b194c4ca47dd83d608342bc8c8c8d7b083435e47d5885e0f8451a84748dff12f44a445ad8ca226543d0862f14161ec42aa85570cda16b43ea801f09d61bfa2ddc7a10f6a273a1e3c3c708332d0c4a440eb800e003c0758314878f25844b383c71292039442684eb01ce037c3ce87dd0b7622ac320888d0b662dcc33687b513be1944199886f1a7a10644c2c20d0095106620c8967078e039442689490fba22342d984eb0cda1ed42dd88ab13be317446e86410eda152c2aa8493070e230c18286590c710f1e446896712c216cc1e387dd12ce2b0c1d48985149e2dfc0918a6d175d26161e38ac30b7622ac3da876d0f5e19044b38b7f023e048c0bf8a5f13c226142a58a7d0aaa076c18a836b1292230c2498a53860a294a4c2c21116fe091c11f857b1a7a03f44c24bc983823752561c7dd0b7622ac46e8d8f12ce293c3338ac30f423172561c9670cb2230c3178a0b15860dcc5d74ac395860c525d7ccf1109926fe4df8b9f838220925c2c36b14c9) (ReplayFast.packedGroup 6 0x23761a8865911e9235625d8952918722d419988ab959e19423f4cacf155a040c6a48cb101be1fa2451c4810aee0fb43c285510a92102c59280248f0b1a240e381b30f0921be25e833d10cf1ccc4a9485187c21cac20848238a261a0c5f445d981562d4440181f50e7d16b64a8833909ea13cc26d894b0b5a222416483610b6617622d6c82701ca136c2d688bf0cb20d5c19c86690f6a277c3288c5d0c7e229c3cecd49128d16b60558b510f4a07d42d6473f86fa02ac60c83148b5b1a4c4134087810e16b239ec0870e7d16d604385b48297021c0a54369810e0da2162c087058916e604385b88e73021c4844477810e11da14fc087053d0c0e04383028e6f021c4cd42ab810e0aaa16ec08705b91ca60438b348e17021c69343d7810e0f5a36bc087199101c604380708d77021c48246b7810e27ba351c0870e711a7e0438bb6882f021c20b469d810e1a72310c0870e511666043873c88b7021c3514419810e1aea209c0870d6d104604387368657021c34f421d810e26920e9c32b0712074c10e440f838e229218dc6370636158a1d5c4830809057e49882e302bd0dee4a082a18c420f0a138c1ed06fa2dec476413981ca14bc05fc0e5011a12f441980bf0b36039425e80e901c21e64055881903da1f2c0a483570cb204e4409827106721ef410b81d90496021c1ab86590cce1eec4cf8bc30f5e1c3425e8599068e05c425c8d268273021c32c8357097a00dc41a87cb0cce1ebc3dd87030e1a267c09c88170c820cbc182806509720c7c2cc8aa1015a0a8436b4139841633b458d89b30976017c41040bf81ca12f407480e10f3202ac40c8037106a04e415e883306ae196405f82e105e220c441686c90f76267c032839f102d02fe25e80e501d203843cc88330156206413884bd01ca204c19c8139057a03a40708799015620640f68357075a12f405588190cb20d5c38f87210f62277c33486d3167e136c10b812f03b202fc0d68259014109c6409833903da205c320883306ae196438587a918b904e607284bd01d203843cc80ab03da00dc41a837d05260a6c55b825904be058442881390a35023625e88148117144c2524087924e12e44938087096224aa043c3ab0c7a0dec289894304e21f1436083ab0826021c046840f0822022c31e879c86f7249c1bd84bb12250dee2098411081e0234045808708b6228c20c88d5065e2f941d5863d08ba0dea20cc3ab0c7a10642098411081e023404580870fc620944a182710f8a1b043cec37b17c911764d5879f0ca1116e4938da308b6219c22e879c8fc7120c0e3804e8eef07ac1058ced114a278402f823e88bb040c6a48a2308b9116e2098411081e0234045808717ca0eac31e837b13561ddc3cf87c304e2250c22d838d11a9116e1d5863d08af0ce432843ab924e104c208840f011a022c04384b109760eac48983ed094a104c043808d0116103c208892709620eac25c893308ae24ec49f85a70fc6144c22d894288af106449384130822103c046808b010e12c425c84bb0756244c1f685770902115c2058025088e112429f85490c3a189c28a82ae8e37144c29f44578aee249c2098411081e02340458087096212e422b83aa8aa30fb4201445787da1204201441988261044207808d0116021c5f2892709721544341893b0826021c046808b081e104425883ab0a2621bc46a84bb12261c6c25e882308ae1e4420c89df07da31745b288a28aa321bc46a8551128521be49384b90976244c38d8413010e0234045840f08221a1c3448943127609c43e286dd08ae2f9238dc63d0826021c046808b081e104431f83ab07da190445189270fc62d943ce445d81ce1c6a22bc93f08ba115c2d385f8909b189411c856e86f7152c1bd47e388261044207808d0116021c31d863f0fc6250a22cc20d0489106649f845d08b2115c2d384189057150c060853e8ff307cc07383148fe7120431347e38a260eaa3cec4bd1045060e29f85490306071c3c2c0a10f5617943124773838a152239fc35916b516b62d385ac8e0319644e646ff8cbe274a0bcc65f02f11afe3238b1c8d5f0d545a743c78afa0f1a0e0c1c1152d1a463238a568c93191c3244643812a190a345c63b1bc1148e291868a8d1f148c34744f78a4613da2a3c5230d21147e291851e8a3b148c28e44f98a4613e2027c547009d15062a0804e8a8b151402745438a86013a29fc53f009d15262a4804e8387070c02741c7838e013a0d6c1ad009d06c60d8804e836706cc027450f8a1e013a279c4f3009d14f629e804e838b0714027453b8a76013a243c487009d120e241804e8903120402745378a6e013a299c533009d145628a804e8a7314e402745178a2e013a288c511009d144e289804e8a6b14d4027447d88fa013a27ac4f5009d11e623c804e8d071a0c02741b98372013a0dec1bd009d1a26344804e8d0f1a1c02741bf837e013a2fec2d70bf9154601a89268a0b0fb42b8445b88b6117422b8653186d10662a58772878f0bec57d437b88b211742af428f999a253a0d7c36d035d038e31f899480cb0d5c04e404f929212f4415896700ca230c20c8969078e013c26d84eb109a02ac1ba80e315fa211a027c55111ba10644b4806511860dec4268961009e1e8462e83971155013e4b3804f12ca169c4a484bd10560f1c03288c30156038c147886f125e)) (q (ReplayFast.packedGroup 6 0x494578819b1ae1049602c88bf11e624244938912820b24bc0828125104e00dc46c81c51855049649781050c820cd4092865082d70fb4593412580b222fc0f7892f0cb21e7c3d0870313ce1ec447e842b0cca29e40fc84db02fa0d7464688490c2224ca082c059117e04144248cd915e10416320830502920d7457a84f90e021ebc09289e702e9016602c88d9035e209c261816a80b304144a9805912a200dc518833b16be2d2426d836301330224424405992a204144a983710ca600dc19d87330f521e844cf87b104b62124055808914fe136c5a586651292166c3d2805900f60264695425b867606261b18acc820b0dc40c48951020a2e0c31e839b108e0e1c1cb82e511b2229c197825b10920d8c198886b03de0e94232c723075d0e960c88199033a209c243805b0a8a0c5411f8a9f0bda0d3a198c363065e18f459f829d0f3e1e840c8819d0e061ec42438aab0bae151214ec3631352115a12dc39b108e0e640558a7f0e7e07d43d28d23037a06d40d4c4c3104d06261b88269129e0e6c1cc8847070e0e5c46c88a7065e31743d4899f03122124055807502b629fc1d783ad03220af416b84c11a460d346d282908313253c1cb88a7070e236419789510fe223cc1c3839711b21494453410586e2062423281050352144454888470982212433f8397114e0a744a8833111b1041627f8189053a254446c837112a6301c3e189df08ee21ac0f7834f006e096c0c783a5020a2984549447791b218ec22b446592a20a7446c81a90a6e022442483630322062427f837108ca070c413833b075e1c744f3842b180e254c33f83970662229a215c4ff0a22143c4a9864515fd06a64a8829d11b206241b8842b08ee19fc1a78465072e096c45384c3104e06a442483310a323532277c2e50c45130660c8b3a88ef0a740c4818f08560e5c4538371069e097412d88d906e2190419784c3104e278c3d280df1a4621243918d82885723644a984c3006d0a7614e895086df06cc0e380a0853b0e1c4a98381114e191c23080a3031e22f427f837111e6194c14e8b8502d60dbc0c8894b104e147c57f8849098e1f043e384e70f621d943328a370a6213042d385b108ed062626b818909de147c215816b11b110ae4a884ff12a6194c31d80370cee0cec21544ef8cfe13bc423452d8b4e170c3da86650c5218bc3b586508a4b16d462e44ef872e229c26b837112a22a441c388d909de2124198c641065e1fc447983630ca21ea42da899f129e360c661892f066113be1b88c1912c10a8e19c833b02e321ac66c88268263194c31d88d911e6218c53c8669087604c438e89e715fe19d42c485250d4504c621d86530c761fc447983af075a02b40988675177a162415186b6826310ec3e487130a5a13bc35187530b161b2c1a3834302e204c24a4c13b12c9242e45f80e506a201f40b681b712c623620adc967027e04ec0ad810d01ca242c44480ab011201d466c87a510d607d402880330b5a111c27b415b92aa056c044894892cf25244b2c96501560d4460c8955021a00dc4a9884700ea06d40b24965917e258e1ab895092ab25441a8836106ae222445f80ab12aa258609d8bb30f4925561ab88bf06a20d8444480ab069e096c4aa80a108ca062c0b280d5193125561b0888906a201d40b28af103792526444890b86c225423a6c641065e242c62e44598c821944199833510d6209c2bd89e100c205fc07380df0f4a34d422c46ed8dda1d322b9ca6519020f0c45f884914be2bd415d8389056e0e3c3d788a712a6279c5248691128e12fc48b8573078e17444a74943914a11842c0c8a70b0222fa4a0c48508f609a44a8857d196e187c0ed85c51282250c2a58acb104a254a4a1c80b071e251c52489529283166c0508461117e196433387af0f6a279c3b68a7d10161fdc4a38b9d12a51756240840a864701141998951064624fc43343239296152c1118583122e0ccc0ff863d0fe21e7c3d087031356282c6ba8c290b92222417a861f0b3624bc5e88555098e2fcc4a986530baa0f5c18489c701960c8a49fc917097e022a49dc487009d1ba60e281b712222122198c4870c4500fe0ff8305066200fc374831e926b1a240274933837e13cc2a2492f8b7e16f43d9492b890e013c2a485130a22251c27d84b7096a01e44138285122d249e320891b82961942489c8d90d0620940e38c2a9223264c57a4909865e0cd446c882706ee26fa478c2b301411fce2be87f28dc72ebc124424380be090a2ecc1c3009d10c628b867f072724a4312428387360b820b5c36d053a071c230408981560dd460c816b044a02243d281f5157e01ec09b8393110e0a6c148844904b60a0c05d80a087270dd43df8887052105f61a888d906c60d5c42488bf015630640b5822501121e9455f817d082a23c402c42258156059c0b6813b1931068621b843117fe15542ff822516d504164a7863b11e60e4c1ca80a1020a21ac19c82d70ca21b8c69d87a913fe22244cf8363076621240c880ab1832244401b81a10bb104164a7863b120a1b8c4448d3b11c204141a88363109230644214905867600da0b5c13f02d5176627a84f30bb11fa631f87e912be070c08187ea91f7024c54547e98c7e1fa44af48c391862bac437883511d6254c258895f11ea239c554845691eb040c0e2812100ba2292475c8d51249) (q (ReplayFast.packedGroup 6 0xce423b8c5d12a6229c2bf89950d0218fc0be894680fb057c4a782f506ee0f0c13380cb00fa057c4a782f506ee254402c88bf0cb221241ae86670f5e1ed4386876d030207d407880b500fd060614d8293016a06020afc37712a2016445f86590196057c3d087b10cce0d7442481a910d607bc1768c51052606041e141a980b222fc4a8865902be1e843d8866706ba212433284db06ee0a1c1e181bf036e06a2143c37705c624c4097893d050e05c20afc95100b222fc0af82ed117a21ac14488a7020a21241cf894b06ba10aa144c64107f9057e4a8837700b222fc1e1815f06ba2124133c1bf036e2bc20afc0cb12a20ddc02c88bf0cb2199c3d787b50e1a1db407880b5104a10ac4a540f185360a5c0ed824b12962ddc1a1407d92a2016445f86590196107c0af807d08ce1114078884906ba2b6c15e826711b20ddc4db82b3052d099e45f86590cce1ed44ef87af13ce0af416b8c5d10d6229c0f78175052a1eb45cc8ab50676254c11f8baf104d03c603e846702be25442168059117e196407888d906ae0a8c18187ad15b6229c16b817510d503c61be807d0882111423380cb02be2544216841f083a016445f87f111e60414453864102e2209c19a86510f3e1e843d3870314161ec436e80f10bfe0af455b88ed03b607bc60c894b10d605b42ce81bf0fde0b120b8c0e5158101f6065815f085a254402c88bf04ce212414488a70c820c0c46c807d06660cd40b8407d80fa0df445f8659132a19443d08a0b0f62199426d845312160f441bd8ab705c60bb4498812f10d50dee0ed8a4b12950c0e32083050fe223cc15183028513099c424815f12a217cc20f8059117e196408288d906ae0a8c3338b49132a1eec4a9863f133e251c1bd8af109ea1c6a133c0cb02be254420f8059117e19640a4835d051223641bb826710d60cc44538443129622f41cf842a8887107c1c48ba911490cc63208333132906060c088f084cf0ddc0f782ed05260f0c1598bf504cd0a2602c88bf12a219640af835d0cce1ed44ef87bb133e1ebc4f385f3083e3174453828910d605d43d68b990676254c413837b1636251c03c82ef16260ad625981c28513317445383a90be6115c23b89db0c7e254c413837b128d05d60f7821319da1f7c2bd8917096a2a4c4a38aad104d057e4a782b50662016445f89510cb20d441bb88d9129e032c0af8289114e189c31181750f7a1eb4435833b0afa209c01b891712a612d425f8b1b128e144c2ec42b5929e25440658059117e110c14482b50c460cc623d8d7108f90ad620f8059117e254432c80cb066201f403c884906ba0ad428c829302ea18f4509899512122c6c453417592a215e42bf817510d5146602c88bf12a20d7432c81ef10d614642bf817592a618ec44681750666229a28cc3f10f7a130641288d8856b179c15a85e512a60a4c53c81db0f6a34944a54443929e107c4a880cb00b222fc144861f0c4e1114198cd9d052d0a264a7865911e60bc417a82e510d623641ab8339132a249c31d88a7073e254a065c0cb12a109fe32c83570cce1eec4cf83391259057e320835106ee265419788d881970cc446c80cb02be209c5cf88b882bf032c19888d900b222fc32c815f10920d7462481ab871a229a0afc0cb066223641bb88b9139206ac45e40cb9296032c4a7833111b2016445f895308560d744248105114e0a244138335137a2d7c0fc844306ee0c5460c81d902be09fc1e14443866a1ccc3cf89e70d22173432484c90f42282c47981db17fe130c351428986ee24f40db8289078510ae4a9837700b222fc32c8bc116921ebc3da870d13be0e9441389e30856229c1828333068621ac12581ef05da32045a98a1888570ddc51d82a0874b254c19a886f096e2a4c453886b128e26d448f433180b222fc32c83570662254c31d803706762652198c059117e0d5c32c80cb0cce1ed44ef87bb133e0cc420f844d088631744538349128e0dec578871a86f72ab46a482b701be039c3d2817d042e178c3404349896e12cc413854903862c6a198c059117e0d5c32c80cb0cce1ed44ef87bb133e04c43d9859318ba229c340818f163605f44a3851d0c7e12dc25a8995104e245c15181c3090613ec2a4417d8a262bc45568d4901ca037c07388490f4a360c105833910d504c620e84290b81032e06588a7125e131c02c88bf0cb204c44a9838d11b20d5c0be884906fa0a8c198886b108630643d686bc82fb016445f835d125e131c06588a70262254c32c86670f76267c0be886b06720cc63de89950afe18fc5f9894682fb016445f835d125e19640f782f102fa0cec41386e30336180448b8bf304b712d44a3417d8312209c37187ad0af104c602c88bf026205241ae8a790f76267c0ba886b01d6236412d803681d70bc40f783771672234407588a50712306a0bac63b111a0ce419e88d9104e0ddc59c413180b222fc424810511b20d5c01b833b026104161be837a819724bc26385f31296016445f86590fe223cc082886b0666190449388d902ea254c43382df111a26f43cf87a106ba07f40fd870313ce282c3d8884914d21a443328bbf09b6032c39a84e517fe06fc0ed893d025d032e38683050a9a163c33d89c70aae0d2400f80cb0d3105d64798059117e0ccc49388d906ee26fc578892f0a2220940e38125890e24d2082c10512a6) (ReplayFast.packedGroup 6 0x252c060807d016e21ac0d48287872220944f08271838e0f0a0d4c86b007e22240d48950847b22940e380028353253c4a9863b0cbe0cfc2d5835b08da2d243d787b513ce277c5cc8677074a13fc41381c500060f0c2a1804f114e2d4c2208459091102de4a5894f018201f419f803f11121fc447982cd03520cf41998827114e0e3445289530146197c05b884906b2254423686fb185a1ebc03686370e1a1cf20d4c03f111216ac0af8953071a229c0cc8950833b04ac096873681d703ac328419986b605f632c833082bf1ccc075c9d10f521e843c886f1141616ac0f082cd046a156c2ff80a900360fec3ea407d8182252c4a7803f11122364147835300fa03ac413815f183d01663da805882bf00fc444833b02be254c39089d1012221aa0afc353010903ae4a5810d01d605f203ec94b007e22240a4807d104e057c435833913a21c846b4407d86a60cec0cc83b500fa1c7a0afc03f11120d4c4a585ab021a00dc4a889530cb211b456c8adb0f761724233899f0d0208f42888513114e251c58d84b50692016c48b84fb03ae19c45a040c1929e252c01f888915e2043406088d9006e254c075819d12a219642e340eb86a616ac42480eb10d60ce44e887210ead03ae0728951062a076c69a874d14f6229a060caf1129e0cfc01f80c10cde03ac42481b701ca24f41e182ad016e2d4c18082e70476046205bc1b7078624f40728945016e2292075c94b007e22241ac89510c76197c337803f111216ac23687b5097e149c25989df122e251c06588a7066211642b9886a81972294081864318210306578894f067e252c01f88890b56254c060884906b2254432c81ab066221ac2b9839113c103060db80e5127a27241c8882513c202de05b81f71a3d027e3d0807d8f6201662368950807f254403e8059117e00fc04f8377020a21241508a31071a03ac59c895310d6209c31d88a5067a24440e3409f91b206a41be809f007e01f42cd8059117e28c4065815f0afe1fdc1728b1b09de0e7405c8b2d090e030428d82970852097c27b8c1902d9099e2bf8577168906a604f803f00fa166c02c88bf109206a45188267019621aa133c57704460ce40af89590afe120430f8911057a27b20d4c07d122e06a451841d7888e13ea0d4c09f007e016445f807d0b36032c0af857f0d0212fc28b84ef090e2c6a0afc86b067223cc4a98a0d10cd032e0f782130af20bc4120409f807e01f40eb8917019621ac518809f05460cec0af409f80fa166c065886b03de06a401f8a3105e20a6c4218ba503ae245c31e8059117e19443d4899f013e043466c815e813f209c04f8ad11091027e0f78c1900ea082c04f40cb83ae18f402c88bf06ae00fc32c807d0b36088c22b8a310f521e844cf87b10cd2136c21d80cb1092252c2d082711832275c3d2844b1526209a065c07d00b222fc1ab86590c7a115c3d087b10cd210ec19c87a9133e2f0c3f888f30195075e0d4863d00b222fc1ab865900fa1fc447981d710d6115c19c87a90f42267c3d88bc30cd210ec143884901971abc25080cb04cd0a1e02c88bf007e18f40d481d710d601f41ab865908ae1e843d88669087628c426d87a9133e166c4a585a104e230644eb87a50896136c45f835706722a54097427186722f0c3f888f303da1a4c413812f178a2ff40c886b7076a131c15e827084cf0c0c35b41d7807e01f42cd805903de28c4178857d026a0a4c30f82410136075c4e041a98c7a016445f837d1092099c4a781a9050e0b8c488848085c70a1c0d48267129e0df4424863d00b222fc1ab865900fa166c3f888f305c621ac22b87a90f42267c3d886af17861284065866908b610ec2cc83039942252a171c2f115790a1e0d48267129e0df4424863d007e01f402c88bf04d2245c32889110f3e1ea43d089ab13ce267c3d8828705c621ac568815e85c70d5c32c86690876136c06586af0fe223cc5e184a108321adc3ae8ca10b1216e41f489470a1a19cc38d8952850f016445f863d035219441be88490f52267c4888267129e0a1c01f42959636254a143c059117e2b4414341a984ce253c1be803f06720cec43581a9104d0a1e2438b1b02f9057e0af882684cf2f9c03e403f80b222fc453803f06ee236419788f3124d05d62408916807f229c03e803f1461032e1ae8726807f016445f88f3007e03c446c403f85ea00fc03e859b030230aa01fc0cb0c82016445f830500fa166c47981db03de252c518886b0666249c16f88d912a60ddc17a89bf104e209401f8aab122e1c2424286c10cf2188a065c059117e23cc07888d902ea0ddc03e859b0666032a0bac059117e190447980f111b201f45188059117e196403e859b05ea05d42bb8a93104e1ba461541758c3e1f342e48b9512a503c6320832f1235032e43581ef05da06041e1407d80b222fc4a8865900fa23641ab86670f5e1ed44f389df0196253c62e88a701e21eb40ba827f10d503c64a78c5d114e016445f8339067621ac41381ef02ea2e644a98b1b05de016c5c9823f1ac21e940738329023d032e03e88d901e221ac06582a306760cbc41388a70353066c48b815f82be05f601b895282bf0bc458d84bf038624aa065c0f110d6016445f89510cb201f446c83570cce032c43189530f5a15fc4b540f180b222fc4a8865900fa23641ab86670f6a277c3dd899f0f7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1640388951020e209c111857905f6010c5c288a7117e03244a9857f137e1f3468b85c517d217a42f588250772224402d84a307dd032632c835b060a19042d985f3145a1c043d787030e1a279c37f81d506861924348817904a217242ed86250f061b1437282051976032407b84b50a0605d2083c335067a229c4358b051306084c2bc8917191a34d4083825a83530ce419d832f10d6209c01b88a712a6056e1cf898302061e8a060c4810a26013c29f819109b625442d98361187501c60ad882700e20cf401f888912960784180407d83661454027407182b6209c03e81a911b201c419a81aa80e306a446c80c100b201c448b886b0afa252c2a5863d0ca21e7c4d582810c4e18942cd85c90d4a15840ed89ce8503056c038891700b22bc424041a980fa21ac0ad81a9104d030603e886b02b6209c02c803f05f6030446c407d90d601644a9828105f601f446c428182b6209c43584c300b201c448b857d09021fcc31285930ab9023e17e808e80fb056c413894b0c7a00fc444833b00fa19420adc071122e0164147848502b60a04435830305290a06171828112a5056e02c8071122e0a3c24288a702b621ac17182e712a5056e453805900e2245c147894b0afa0c0c4a9815b11b20cbc19186190c1a2d12191c0610afa29b44f8824703b6088435285e719d5056e181895300e2245c03080590afa0a3c0ad894b007e222417d83c713e226fc11083510bce2502181c05900e2245c2be810d1296152c01f8889006e236417d8951196e2e140ed88bf06b62b2a147c10d00e2245c02c828f12a600dc46c82e310d615f403082fb078e32dc4f886251a6a29ac543822085c7043401b88d91296152c02c803f111207841718b39114e0ccc180c9fb0d490b8e1a88acb12a10a3e147809305c621ac173839f114d0b9e4a5803f1112130419981e105922cfc3778aa285c70a3c04d8071122e252c2a5863d00b215f403082e305f62364173824503f20e7c453822118ba001c3cf89ab0ac2158c2e483e7080e1872173c0611a6a037c0bf42e380c215f404d89f1048e0e7c110428f80e2245c4a5854b0c7a0164140886b0afa0184494828f0c4a091c12480a10b9207e40ed89ad0cc50a0601f8889129607844a885b30d4a0ce419981ab11b1056e0868071122e01644a5803f111212040ad88d9006e254c14081910362070c0dc80a110920a3c4358b5912a10a3e2be8a6e850304340ad88d9006e254c02c8071122e12044a5854b007e22242a4804f09b6145c4a883610b6619b43da876d13be353c2ab8c5d10d6076c09a88a682b725444a5805900e2245c24081c50a92013c269808510d6136c0ad818f0f55056e01f8889170a0f0c46e88be810b15f417d8ade80e3252c2a5863d00b200fc44487f111e60fd402284b5128e0214453815b11b20c8c43582fb00e225445c285b3117e0d6c1828659097e07141e18379109224fc4a98acb0cce1c040f281df0f5e04ac0968491138d057e1ad899682b712d44a383f5008a131425f80370116254a042c4b5128e252c01f8889010a23644a883610b66056c66986670b2e254a0adc54b0c7a1ebc3da89ab0eda277c2aa865107ee0cec5c68827021f07e45564097897e144a042c38d12a6254425a894707ea01144a5863d007e222432980850f8213144138d5f16c902162d98a0b0f62353c333886b06a20d944a2884880e31314413401d93ce1c341ad86530b5607841668c25185a1bec1408bd10872156c31b80a5177200740bc873900e101664a5803f1112253c2d58059117e0214453815f10d60b8c0ad8953012e2364147832f021e254204bc03f1112025c424838513c22994413833518aa25420adc15b070e23620adc94f114e00fc44482d102b50b8e3f888f306e60dac4a8884911b20a8e197852482b731743d4899f114e0cbc42383ad06be056c424415f807e22243f8809f813e0ccc56482cd03c219042d5828913a203ac3d487a10f221bc450585ff0bf608d46098b6f0ab611bc235801b016f17741f0872d0f11027e19982cd03c216ac0af873313a21e7c3d487a10f221f0c35f86f1141617fc11a8ba30ab611bc2358473003618bc1f087250dad021602c88bf0702236401f8059117e252c444839712a600dc19d873300fb1e843d88cd312a101664a7894b007e222403e8085013e236419c89d100b1027e16683510b561fc447983791092254432c86fb185a01be037806d0c6e15342a7819d0e01021603e894f007e22244358085016e229c1828641013e317446c8af1097e254448b846d00c21ebc381821d87720edc090812301da0c3c64e8326816f021443584b3128e2bc40818d49144634c2042c86b00fa0d444a7894b007e222405b88d9051e02144a9821d104e0a8c19788a71636070c02d831102450a8e1d6872113be317432888a70c7a18fc127c213155a251a10ec86b035300fc060c33b0121021601b833b010902de1a8833f129e00fc44485ab06f20ee41db884912a2196423687af0f6a279c4ef80b712a618ec5a48b990cee0e9427f8827009e150c22080c1091201842bd8123061e0922060c3b716a6016c5e48213061e08fa05bc46d0f761b543d7870d0cb20ea42d587f111e60e3441288a701460c1462487010686209c094812d049e09441268bc90832104c31080d70db613b40d3821c80fb) (ReplayFast.packedGroup 6 0x2e41e888f707ea04d44a3895b0b5615543b4876d13561ed44ae836911f21cc45f043a5874a256a1e3c107076b2c6c02d8d608173010c083888b01720e5c19b8b1b05de0f1c0f783b4878f00141f243b5883e112403c8a348173222c021810700620f3405c8b81163502e644581070172256c1cb821300860f444ab88c1074b2574122c54b0b4e19643b7855481730bc453682368087010c05c895b0afa08de48c84bb128d02e60218749020e17cc122804d00c22c6c1d2820b046e358420287870172039c01943a5820e0cdc2f98043048a01340308749163634cc11f80c30809091600182451116236c4ab810704260e5c460837b8b5624dc2e489e50f1e1ec40af895c848b0914109834d820e0cdc5d78b1b19da2e044d98786848b17cc0218107009a01841cf89b31a5e041c58d89470972070c5b04043848a041c58d8043069a041c58d805b1ac21e1a021c1071636016c021434d80b6246407384bf049f070c0914245848a084c02583371a65091603083f30811041e00188db05ce257a021c20b03d60912001cb11069a2ab408384b9000607ac00181c5024600b412780fb00860fcc08380310f0e12bc3af8405090622921acc48700990d36001820f049e010c08183f3041603ec018823708120d640168787096a1d7a014c0290fc9041e00181071a690d265b68548849f0e245ab40039476000c1da411583aa1ce2013c0610241000e19480271476000c1db8348804f010c1a6820f14be0dec1f98027022a093c4af437b82060ed2127c687158a329208ac027096a04544928a590d0d04561a6820f06b2297c01384b5049e045407f89e1014203ec021820b14da0dec259868686f712741f9837b0ef1093e1c6824f0241009e01384b5069a083c1d280ff01420d6408a80fb004e082c02180e7093a0fcc1e6875f080a12cc24143a5869a083c52f83b4804f19bc1a6820f14be0e9401383b5962204821d2c34d041e0d6452f820b00862c440908c9501f6040c05083f312321e1c64d837b805e10142918482804f010c1fa834d041e0d6452f820b01f603fc081811513c202843c38249004e1f9430d804c86b3297c5e48ae102390d361de83488087084c4c78349131e010c10988a5012a041c0f581f3155a0e3421385ef126d0d26588823e8647070c0d880a0859f070c241804e857f0b3c15f832a860703744238399073606d46914301841a141217ec4810a910b9e086803685c720fc41e829501e90b7e364884e85ab120430e4295852a0dac5284295987222da147c2d5186108f6344823c850312f440841fb867e04ba0e8c65315fe19d419085cd02f61a74486407780ee20ea0e7c7b1146e282c13385b108221cdc0e881cf03f60c7a0eec0db07be18d42ac41d18d361ca40ee830703f60742133ca3717a2199431785550ab20f6439b4261869e0e1454e42058156081420f842904c22d443bc807b03ea1252102c3a90409096e0dc8548849f018449242058156239c2308075070624c41c288bd06da08141a6813b027e1de42118cfe840b02ac473836d0d8e0592087c10f12a506ce2d9866c821f043c0d5c4bd106905663448c2a823f119c2fa8c5a821f25f446a892512e2047c4a988d5124a018425c807110ae13ac0878c0d0cda23341a8836306ca239c44b891503360bb42948a9102621dfa087c9530962257c46a8925097201840ac89710f5e1ed44d5876d13be194408780df0a52335c0be88b518ba239c0e281210202278465b823f0af607e4104854b0ac602842aa83e70906311a038c0e500e106a62be8481081905f658a81030c861faa08fc5b30b4e225c0cd897a821f018408f8103116a0cbc08788e682eb15e410987fa82b318f431f8acf04262ab44af410f92a612ec4928061024612e40e2410781be03ec56b404985b2012411a40c9837a0282060c33305bd01c60dc812280b314445c1403f807e22244a5805900e2254406488d90352041c4a9810f104e024443582c915e212dc54980c1128d043e038894b019223644a8803f111201640d4810712a60d842d98159122e043c435857902ea1e8450587b10cce2a9432c81db0fee22fc1cc8929174e02820bac65118ba18fc12788a6821f0d842d981e105922dc43a686eb096a229c116810f128d056602c8071007e22244a880c911b206a408389530afe0d844a585b30aee056443581e105922dc437685ba82b301c4064803f111201644a888d90352041c4a982670aee15fc0ac8d4d1272202c22485c482b301842408625081a24a466880e702fd041e1b08d19129503264a8894b007e2224064810712a618ec673803f111201640ac8950820f041c064895100e2016401f8889070e22fc1ad817507221eaa0bac57f104e252c4448af108be144c5f98be90f66250c23f8b5d038e1512083c0c912a201c44a58059007e22240ac810705f6010c5c28580820f00fc444805912a20564064894b0b6621ac08388a70c82339c4a9838702fa22fa0acc36506b621240ac88be820f03244a88059129600fc4448b3906a20e3468c89528193252c01f888912a216cc03880590fe223cc0838827019221ac0f08333114e229459c80a306a20de41b5838d109222fc4a986590c7628b45b88c2d0f5e1ed43e086370a9a153c386876d15fe05e438087390dfe156c26783dd0d6d032601f88891296)) (q (ReplayFast.packedGroup 6 0x1b6c0d3447f89e611fa248c4d3009d123e2408772891b004c0048011079d111634385110889122641484bd128d12163258c76884b27c4110441b8836109427b4479947a27ac23c447f891a2f6a23cc5af0bf511de24086830a7d0afe4c382be88e70c8c027447185a21d0a065c38d019511be3cf828888930c1453a41158f821f1450586dd022a17ea1b6c4e30cc90bd617a800a83cf0db400541cb8396079a211c41303c61a5a139c0ed113d099e332865704cd0996240826484df12042ad8a7d07a209962bb8550843b0874132826f107509961328849067e12e40e2827308232d84204427381be039c3be81eb04e6102625d884484e7071418b8061004e09cc0808a8d109509ce4f083c3047e1a1c56a421d90aa196442785a706a21b243d7870304de20ec32083051892204442484bb108a018410e426f80060996541881082ab16cc0af411584e609bc53e40c9833a0552042c1ad019100ee23885fe801710244448da90016222444a84b904ca225c08a83ed094a143c2088895111212e4224887d007621fc25e8815038a02141a8842309f6299423080c30a911126042803b10fe0d7421188388823002c444889504ca225c08a83ed094a17c401d887f097212f440a81c5010a0d4423c8549088e28445474265807621fc44484b90016112208ac03b10fe12e425e8815038a02141a8811510f61904329826510720d7443e80f514ca224c2308c5f05f20ccc42c42658076108c43f400b941e002a0d0c4ff01da240a005c03b10fe045443d86410d0e1a2444a889711260994208857b10b2223c19987330f3e279c57f811510f6190424e85a706662d7c399879f13ce1e9c36e87a114161c0c042803b110213240d0888903a213ac19283090015104608a887b0ba211bc199873303fe1e7c6b1870313561042237c11510f619044478d3b10b200ec43f811510f60cd4211881510720714030812101fa04046d289e1111208fc2758cc484cb099401d887f0d12224c3438897022a21ec23783e708e6216423b8335102a07140308b61004e037c0808da508f7278412444778e661e7c4d58a33111d11ce32083330e661e7c4d58b4c88df0994252803b10fe1a244498687112e2254329811510f613fc29c8bad08161f0c4ef873305120cd442c80611029099601d887f112a1a24343808506a20fb4211883906ba21f42828873101e0994214834f18f6034c2f844598906017c205445584222bea042c889007621fc25d84b9110a12c44458085112e114e34384498a2611163f18824810b00ec43f8889097212f440a81c50962222c25d8885022a21ec22288930d12120403e8549009e1eac2878b8515be021443e857701822162222c03b10fe222444a84b9097a20540e284b1111612ec442811510f61114199885900c22d8401380df01ce04046d2876113c208fc0fc820d0692223a222c89518162d2444a443b838a048a09cc6510b4e1e844ca8a0b0f6218bc33684970aa902362a4867d0a8100ee21d803b10fa0ea444484bb097a023409c8885006e225c5798846887710ec3eb811510f6225444088390546224c01d887d111212ec04684b9006a221444b84438d06144c032443b911612c44444065859e211a01dc11510f603cc08a887b065e0cfc01d83af0322222401a84b9097602342588897110a222c289806511260fa634183e880cb019408a887b060a0cbc32082d718ba0ebc42c879f032210e6381899d004d019608a887b00ca2252216c333124d108e44484bd102a0394211442b8666325c328442382922fbc49e8423081310244424423836e048c011811d03162bcc0308461190a07dc5598455083a0202208c4ff1aed0cae372832a87af0f5c590440989762222183c6550cae1042005c11510f622043eb8305060e002a203c9e1047626e21fdc64113a90fa6240804e87cb0c2424743dd94be0f3658c8b1486d3194c45286770cea028c283850b1aa904564448369097a12e408a40638126018a1e3c6890fe50e960fc8b8904250da61b4888886f7120429f43018af60c021b4c4b9011a21fc25884bb111622141accaad06a703fc0184115896212ec40a888b11ea221200ec35b17821ebc3dd87b50dfa1db400e406980da01a41828114869b0d341a284cd09a228fa1a6c7110e1a18e43d784cb0cd5023e45283bb011d0d2665e8bc0868f084c2bd838b114a278458141078afa041a1a0c2f114d90c2e1858000846f28142bf857707de15d20bec953097203fc3f484bb124a05f411b403186520adc0508b19006105f6556817d056e2c6207fc10d006e0e7c4a9839f031e03fc25482378962257a0b0c1c300b60314091834902c2152208bc48306b1041e03085d481730d043198346801f003c5628107001e02e40818d49022e288c6b083ce820f003c0738d488173003c081812100c2016c556820f042602e40504043801e040c556820f0426010c3f580a1004e02e60c7804516c9010e02d803183860482007c1070006236c0078031072e2302018c35506a6212c66c888a801f041c018800f04162ebc0218d331b2d010e4ab80b9020e010c1cb88c107a20e9205cc03104160d344458107072e230467689570006236c3d1837b12b500c6021810701720cdc1e6802f175e00c411f8887024502e611b81071636024c02183c70062255c109854b03f2) (ReplayFast.packedGroup 6 0x16e613488688b2f26cc005458b84d2262a2c4c8430015161e683800a8ae733640054415882a002a0cdc19b001515c66c2800a85ef0bdc00540ab8156002a2b2c9150015157665c800a8aa7342c00545519702002a029c0530015127e45c800a892b30ac005448b91ae002a229c269173510f63df800a883322f40054385903e002a1bfcb6700150b96172800a86fb09a45b64377949a002a1baca3900150dc6500800a80eb01d4005407380e6002a12cc2590015020e134808284bf097c005407b80f6002a12ec25d00150bb6176800a810309a40404353936e002a14cc29900150a5e14b800a80f301e400542938526002a14dc29b00150c6e4c6800a861f09a41bf42f98b7a002a179c5bf00150a2e145800a85e30dc400541f183e2002a0f4c1e9001507b60f6800a83eb07d400542ef85de002a139c2f1001507be0f7800a84db0bcc00540db86ea002a035c37d001500564a7800510ea15944188979097212ec258892112b6036c45883330c82005403588e3038a09b4229897b0ca61ccc3cf89e705f209cc46442f9800a21d419987330f3e1c0c07b8a6910a603b46f142878f3e279c139c1c5070611841c286771632120c27f807103ae1502136c1c5000a21d419981ff04da25ec399879f0f521c0c3788231008e09cc090426d800a21d4343838704da2322035c5651062253c25c84bb124212c44ad80db116219040028875066601aa13ecaab113e03b455d831a83af0fb40b581d70755036e47a8aad06a6238a00ac4b112b612ec490897901b6214c00a800510ea03de6068991051100560ed800510ea232407b88e306d625b418a81e101be039c0058015035e2a4412e8131077a0a4a07bc0db10a625e41b184eb0c82001443a83330ca21e7c3d087030f6209f4334866d0c621d3c275800510ea241c402896d03c6154c6eb81ce81b7190400288750666076c49e88e300d7029c4bd8513094a25b41f383ed0ca227745c740058ae2253c25c80db11c6253c01a897b01ee2484002806a81ef12ec4a7406b9b3603dc2bd804b0bd60834191801501ce2d82002c0db11c6161c4bd894f000a037c0358315050e3682035c0db11c601ac2c3897b072e22c44b689790aba214c1b181db03de002c587874c850f03dc2bd80610bd60c8c5b080cf061e261400a40db92f201ac07b855d10a60dac00180db1162253c32084eb0aa20a1c0e2897b0ca619943d789e70976248403080271002033c24f4141970a0be423040f781ee1594418863d0aba214c483880512f225b44a7854b09d60504458832f11c6036c1bb897b0ca619943d787b513561db42aa84bb09260f7c25889c7063230fc4a6437781ee0504458832f11c601ac1b5894f09720a1a0a0c565106231d44a740f792f21594418806b0282002c1b881ef13c603dc18a813101be2a4400a41418aba214c1b281410c7a253c2758201962e19420a0c5651062166c07b8b0f001503de035837103de278c18a80df002a0974548877f069e0bbc0a040db80d6166c1d4836b161e002c501853713c61dfc00a40af8efe002a035c5710aa215cc035894f015e037c0738d9b002a08340258da0815f07144a78b611b4101ae4a784b9091623242c4837712f6197c1828641129e15744298907100a25e41ae84eb181a1ebc3dd87b70e061c344f386d508920d140bc86ff0d2219dc25e858f025604b4286875b0eb21d7436286f30c42106407b806b1976080434d825501b60f6c2db8157015e10f2245c4b1129d0dde4a784b90aba214c4bc88c90cb20d742b98589060a0a1c1bb800b0d0e253c412848b12b612546d0448b8aba214c2758641091625b454d854b147d16264a785731162000c6ca457391c615cc4644587806a253a2b9c979129e12f44188573195d1606258800e8ae7241c078455d8aba15c64188565897a253a2aec0e50aa206e4091805b00aa04744bc8cd90aba0c5464280d31b3515764a7890706f20dcc47188c9006a03c44bd8b1b1161154625c894e8a7303f408e453781be2452298c23f0482018402642918522002a293c89b001e217a292c5d107f5146e32d8bf0893f042c049846081330264005446f86661904328830506661e7c3818aaa88bb12c446d43fb88ba13fc23785070c820a243cf89ab13ce0fec317867312e1117628d849f0666190422e446f8a3611bc24f83330c82144c22ec45d1aed09b628981c51172150c00584db04d70d6c32c830503fe2aac38287090e1e1ec435383430cd609b4135822c819f048406781228a3f0ddc005449f8a0e255c32081ff066619443cf89ab0aca146c24f89c48a3b07140acc159001514664ae84b112a111be25c846f1356146228dc3330c8226ba28ccd7512950446088823088b711d422d874a8a0f35d44d5846e850f1a1c143450587da15c443981f90b923102281c037103508be103822e89a316ac480429f85a228a2079c3ed0949023e0478346815b0c14197835701e60ebc04e80ad053e3172267c2130af632b2266cb2d0015132e2bb88728983130441084bb104d130631e84c10c7e20a426583291205132e31d88350c7e20a45788512898f27442c344c18c7e20a431e83ed0aea18f431d88350c7e20a41f6867f094912be1cd8d2289471e7c4f3865319ba27fa0a0c14104c60282250c36516e1125628987e288e7120423941a78832))) (q (q (ReplayFast.packedGroup 6 0x20fc6ff832f10ae0e5c41d4001897a2044021883d016200041c0883b066620dc0e88141014e07ac025840882830744021883d097a20440588001070220ec199883702820dac06f8315097621142bd8061048e0f0420341d1808620f425e8811016200041c0883b066620dc108820d14be029c06f8410814f02c4021883d097a20441c0883b06660dac6d78dc6808712e405880c1008620ec197833303ae20fa021c281014e215c058838d107e0ce441b84b10085029e06085f3014e20fc05881d110760ccc0ebc21d106d0746058800103a220dc19e88110962212c6a48aad01be039c56941d1818217cc053821d107d02c642a80c10be621043e78a810f3e1e844f387b103ae029c31d883f016220f414181d1107612ec422828111ea0da442541d190aa030454087a10f62075c329884f0b4e199426f80b1107a0a0c5f5863b0f3e279c3818841151a0c140e840b184b203042f981d7014e2a043d386dd0f421ec4505885510820cfc427865317d6169c5e084b90cca0d9c26f87170e761a7460085cd17560f542fc80b108e9075e25c885704b20a1c41f84bd10220a5441e839705e22a0400085c7109e075c41b81ef0b7e08ca0ebc4bd1022030442a85a70976211400087a70dba0b5c2ff84670732211c191839b00ba023409080cf03ae042a14ac287107e2a043d087b110aa030432c835705bd0a1e12c8387107a0a0c1408687038a127a141c85501822a043d087b10cb22c8c1b64259897a2a043d087a9133e030442a881104b2215c1438283107d0a1e1688c588507215406087b108da17aa12cc85501822a043d087b108da20f425c84bb108a030454085f3014e20fc31d88550ca600045468287109507262bd8061060212ac50f40c1839220fc25e88110002214c06088370af22154420803510ae056c25c883b0d060cbc540814b107a2e0c4238487086108ce3be80df06290726060883710a60004546884b097a204425c81c50fba06bc3be80df0a7106be07380550245030642980c106720cf4199883f102220ec0d78b3909721a220d7c6e1034b0c446a440c1909e030442984b9034a071414041a590aa2a043d08689034a05643448a810f4221545b88351078506961d482f5110e2dc41ad82e28183214c41f884f10aa2a043d08001006a215c2f180c10d8612e42de857f0d062e0c4238511099a1a52060ca8110a6000401a88570afe1ea44cf84b90d06330c258884b17e6208c0608b5d0d2903063418513152a150a000c00110a900660ff8339003208cc19c8aab187e1b6444f84bd076629dc0b984b90349003613987f2800312e43708409018220fc25e8811035e18f442087cf06b220ec1978a810f3e1e8450587b115d220f412c835106c20a0c1a68295106e337c59985c70a961a94006877d07ca0724000434d865e2a043cf89e709fe144c6178856852b0cbc540879f13561c0c13ec63d04f90a0e540879f0e0618f4319865310ae0e641918283155620da141ca8108721e7a12cc0c1107e06bc25e8811093a0d6441d832f15021e843d88ae9107a1e7c4d583f50c7a210401a866d0cce215c26d84e90c5e0c1c28984770e622ccc42983eb08e2158c0fc81ff106e36941418530835f030441f84bd1022210425c84b10976212c42281af107a0d64078883a835f030441f84b1109612e425d8845109e12f440885a7006a214c221885682c30d9c38c85988183030442741158d12123a060c85502c2194c060863d0972152c0d78281075221043e784b10976212c42288f5107604541a8829514f22b2c18287af03ca077c1a687010e1a279c1f281790d3104560e28259022a214a12cc68909020f0c03e87aa822b194c2e88b910f82045463041af8502030442a81610ca6213c25c81c502b2214c25884bb1096211447a883b0a4a20dc17681ef0a6207e42108497198d030642a80c10792147a060c85501822c8c42940c18502166c42a884f0b66171c17a80c101be1df40f6829304b2297c25c81588183171c42781610aca0c5441b81db03da1df4225883b01822a34199883d109628bc0d780fd108a0efc583846082c3215c25c8161071a20ea0b0c28102c2214c3438855038a127c2d785e9106e06642f5c387107917a60b088530d0e050410e883c82c31a1c42a8387072220941c6883d0f56121c0e3883b0cb20564237835b106e213c2d98c4902c220422f1c36116e1177e2d38ae30d9114de0f085b306ca2ac2271c8c310f103d623081c701e90bfe1b58a6505fe1182212c821097a245a14bc425048d097e1c686890a6e097c087887884bf25f446187a10f62177c1c488a50702233457a885712a61b4c271835b0cca01d42cd8353052e107c214825f09ee1b1c0b645df91861e843d883510cd2139c1bc88568a6f14dc4be86590b0f0e0446645378ca6197c1c088ca8637001443a415d802614da017c02f0d6504de2c3815d026e0b9418d45d985e2147c45b45d7983a252a29bc011001212be4018798801714dc0054269895e002a0b0c26902c10d061a0800a85070a0c0054205840a002a044c089001513be277800a86070c0c00545d594fe002a112c22500150416082800a835f06bc00541818302002a048c2690121171e4f1800a8b8b2a4400542e185c2002a150c2a1001516fe470800a8b7b177c00545bb84d226ea0fbc26903ed) (ReplayFast.packedGroup 6 0x2fa112cc4b0ccd036e45f80db04490f0628980be861f28244a587f90782037c3bd81eb096212ec4ab891d061e073c030847a87830ea44fc837d92960db65b08369897624721a6c21f0b7d06ce17d868903650c3e2bd806100060ea418780df01ce03943bd894b03d612e44fc81210202278411f82090bda028424180c500562a3c2a0899906fa113c2e0851f05250c3e0308a0908750b8e03082fb0afa29b44f8806103e61dec06f8bd685bf18ec32080bf071a22b2164c96f06c20b2419982df0e420eb216fc64113be115a15acc030ce90a5625e894a851b147c1768290850f0b242f1871f18b10a0e12e834e843f087c2e282ed049f04c4057421f84ba0e0c10f81d8846f25d410b8103046d05b60b6800080bb0174127428181f6351a133c649034232ea132c6891145098645283b7090e189a08cc0b30231097e287804e84b71a2420788d0835706ac00042599242248c07b88bb01630dac058424786e20bb455a8290827b0d0c1a28255025a04f2119c4bd08bd087625b88a8840f352446d4205864629020ebc8df006a252a0eac1e1145d07460fc84fc839f145454c41b3838a0f0a008c54d0b46155a004c013001200440ae8bb1079e041a0d5c14908fd069617081f105210196032886a812f0f442d98ac680d31ec439385a5141616cc05389b10cce13b40f2862f10a21552032c069006a02fc258886d00ca00045da8db110ee12f44098057097212ec28981b910ca291c1f4831a80cb05242588069006a02fc1d48877012e0c3c43684bd10261f4c43084b90976144c432835900ca216c34182a30635025e03484b110da12f440982f110ba30343da89df097212ec432835918ba216a034c4bd0972204c42f887706d621741bc80010a3e0d444fa8097017e01a442d81a51b99050625d886480d313ac5a587af13ce1c343dc863b0cb21f4c4308305089219240bc8069068a075412884ff025a04ac0a08689096214343ad8759009e1a6c310846707b616dc35a417d8f121d04258850c82830c142758b4b0f5e1c3432c8345025604b44f3864903aa18ec0bc87b50eda1f4c430831b096214343ad875910e21a6c0f2869e812f0de434384b110da144c0278543088213ec25d844510c9015e14683a90ffe06ac225805710d61a2c05f8b1b012a05f44368103024212e4191405783560a341d487ff01fe06cc02b8865028201145b2886b0d16025c05f414190da0ea43ff828d01fe06cc0a0805780ae2c6410a8766836706cc1d487ff051a2ab40a0886c83670a341d487ff0676017458d81b283570a341d487ff01fe073c0e881ab1632086419b87670576167c200857483570a341d487ff1ac207443b38975020621b425981cf067606ac0d941d1867606cc14683a90ffe039c6a4886d039e015c09182b51635073e43281bf897621aa0d9c037017d031e2bf8609018d06ae1d487ff051a2c6c0e1809501fe0f34436817d896221aa0b8c4bd10d5050625a886480b3016405f413d882e1bda087c1b900010416508811c81b3016c0678d00818f1524684804e817f23ac4a980d9000225c405f80c712fa043c43c81e10b66230c1b284eb118d036605f88e7021e21e408280bf12e2254c0878879018e230c0f087a90de222d419988e7097206ac0df8379021e21e4072843b023a011c50882350d1229c2063c8e70a3e043c43c897d028222d4567833312a62bbc06381ed127a000427584b112be0364466825d070617140ec834f043e135c07940d9821e21e446187a10f620362063c51f028222d40638aef0b8e14a43bc8171000208140db813d02cd05c64be8141116a2bbc4a9810f10f20ccc56788c30f421ec42758171119a03664888659038a056406c417195de14a41c18a5f08c20174091415f837e00020a0c10f020a21e2063c4db021e21e44be83f5121e1904199815f000205c44bd80871952254c000810f10f2230c3d087b11416147c487880d0282031c13084bd04ba20d42e3877882e32bb441a8b2b09f205620afc10f10f2230c3d087b1040a233432c80d915da20d40db8aeb02b1036667c897a817f043c43c8971121e20341d4833912a612f441a817d116a057c0b887a10f4e282c3d886dd01b225ec16b81b3000202fc4be868d0b4e03c42ff88cd0156073c26d852d18d2099c0ed83d1018e1de403d8d78839f119c25e88350972096a0d9c97102be03644bd810f10f205c419c890f101a16d44be40d992a605c43d087b114161d3c3cf89ab0e06043c25e883502fa2b3c45a887906720fd4487880d12fa249c4668aeb036600041b184eb13961c9c33681dd0c62073c2d884b101b20c1c4af849b0e620f441f58b8f04c906ce17884bd106a02fc0dc855309ea13cc67f82f9026d05c608784e282bf25c4087887912a612f441a817d067222ac3d085e312f904164b8897d1186057c28f810512f60bd4576883516720efc12f410592fa230c0af87a10f6217cc2d38105000203042c341058a3e25f446187a10f6204141028523119a06fc32c866509b604bc245817082bf1e843d885b302be161a0d1c5ab03c21ea43d086f1141613646098b6f17a2163410341418b4e13ac13340f586ba289a060c35d132d0006000884881631a2407a40a786c206ca025c43707c22144395875509e20d842d2404398e2068c35b4001818202c4021883d0002)) (q (ReplayFast.packedGroup 6 0x63c23980e519260c521e6c48d0ad50f1e16e87aa804b100c012840a878b06dc1e143bb8aee28720b4c07502d10ed61f683c109490b562bb82d4874f26d43d743a3895a09742e2813f069d0e7e15e8c9c8567017c241824380ea03120b2c34f056617b417b80a105c2090a01ec9290079052617c84ee81070524041407f829201fa0a1c149028505160a4814480030594000416982d200020b3c167000101ae0358000835b06b400041bd837a00021cec4f500010e6e279800080eb01d4000407b80f60002074c0e90001058e0b18000837706ec00041b5836a00020dbc1b700010de61bc800081bb037400040e181c20002072c0e5000104fe09f8000827704ec00043998cde148a1cbc66f07450e4633783a6871f19bc346438d8cde0fc21c3c66f0a4102fe34080be86e7145c05f432d8d0e02fa181c399017d0bde1cd80be85bb0e4405f42a5871e02fa14fc39d017d0a761cf80be851f0e1c05f428d871a02fa13fc67d017d09a62f380be84c3178405f42458afe02fa11bc67f017d08861cb80be84171a1405f40c78c16031a0f8c339053907a61dd826083a70b3423c41cd865a0a3a0dcc5791099069600181d283470c1418f419f878a21420cec3570489023e1c6808e832f194c33a41958672309a0c0c1ef0519056e17d83c682a7221c0c040db8a3e171a055c2a50399029e19d80a680af0ce402b4035806a005a04bc01711b101c631d88d906a2226c038885f1ab2339c2ec806b01ee0002038c8d906a201c404b852e80e32364055807111a5025e2758b4b09761ebc3da88d313ce1db425888db0972025c47180db0af60c0449c81c919fa3194108820481b7194c5c8409780c2041c0cd81a9012e0fb2038c001097a206c03084b900e102ae25d88d8814f0cd444d4099915212d4450409190ee2184078885c811b152c2d582d1053e2b742aa85ff03260f6422d4085810a0002045c511017d01a632f863b182619d2026c15302ae01b40ce404b88fa336a021c847017d00de1b98000802f005c4a5803710d60ce41438950806f252c00b88f3009a229c1978037011612fc59f804b0f4100de0218015006e02fc2bf803f0d0635342658d70809b005c021804d0029012e4a887b114160d842d98bc7154a029c6388069003e012a045c043002a00dc05f8683007d013601b80bf0116003c026815a811700dc05f882706760242026c49d096e12cc25a83f3032a209a021c017006e02fc1d485f3008621ac01f8547009a0cbc19d88a7104e003c1cf839d093a2c6c191805b165e34d425a8123122e120c58583f3011a00bc6fb404d92a20b4401b80bf0122269c413863f0c82003c4534043802e252c2d580370fe20ce404f84c703c21a940d186510c5218ac3558950802f0ea400b8827009a21ac0218015011600044a88a31007e03942a381b90b5a09fc06d408b80860054026886b006e02fc47987f112a228c41518363114e10fc19c834b15d1010e026886b067200dc05f8043000200fc341895100a61ea43dd862d0ca1014e4cf8d828087005c4138037017e010c0298037017e23cc45f895101e2229c072806b0b8e08dc58d87a5036a1e2a021c04d10d60ce44a58017104e00dc05f88f30fe22cfc3d487a1133e1ec401f868312a2014c45f8ae906ae16c42d08bc3032e010a029c06b01ca0c0c05587a5108e0e6c028807b03ea0bdc20a8d12809b005c4138099009a005401b80bf0116014c4538c5d0f52267c197819f0ae600040f48037017e069402d884683d300dc05f88bf007e2f3c34141a584e607a41248037017e000401f86830c1e2f3c05788be833f005413987a500aa07c411f8177856e0882029c00f033e1e940f8834118e5013600b88270132022c01b80bf075217cc0bb88a7033e1e9401f80e70a8e2c6c02e804d00a5067e0f4820b172633b4170408b91e61fc40cf8015034a022c45341a5806e0ed405f419f8c7a00dc05f819f076a229a0cfc037017e0cbc32887a9133e00fc0f7857301be1a0c0008315179e0b7204cc017104e00dc05f8099114e23cc0d28055033e00dc05f8099114e19041978269002a00fc0f7857301be1a0c000831512a2244416ec2f1117d09a601b80bf013205dc45341a5806e02fc04c88a702ee00542bc8374833f1e942df88bf01e225420bbc8f30fe2022a04cc21316360cdc049805b0aa2165c3d2408b8ae600041518950811305dc366401792a20cec01b80bf075200fc04c8a310a8e005c45f865906ae1eb4549823307da022a00bc03f0752151c00a82f1006e02fc47987f1108e0e5c1cc839b0146229c32082a318ba00043cf87a10112175405581bd00ea1c0c3d884db09e613d41348665087a1e9431981a5002e1aec4354099807e00dc05f84c30d0500de04c8951006e252c19d81378c760d84673409987522544337803f0d1a17cc3478099026d06560838916831310bc219855a826f22fc32f863b06ae2414431866909b600dc0868137025e06442324137806e0ea401f866f0d1a17cc45f83570c7623cc3f8865108ca1ea4251819f032a267c16e8c1e8133005401f8683017e18ec4a88653026e166c01b833b1326199c332836309b6026209bc015007e1a0c05f8037002a00fc34180bf0c760cec3288015021a04dc000895106761ea44cf8188826f0bc404484f309ea04dc0ae43c98d06) (q (ReplayFast.packedGroup 6 0x4461e080be805f113469685930792166c26d80bf0782114c4ab8ab10e3e00bc0ca88da811f023c226809904b616ec21c408f89b6166c003801301f2023c344803f0222147419d82a516be2f8a088c0b10d1200fc00980f9005e0ea4003844d0b762cdc1bc82eb02ea0442047c68900ca023c16e80550f5609c20bac44d09b617cc2dd8b37110609ac25e88188223166c419896f0aba22cc0f08dad03fe1da43b887030de2044418e408f96be21da017c689089a023c3098175085200ba0bac1750d1200fc2268d2d0a3a05920c6c48d0ae905d63448013089a12042bb862505ea09942dd8b3706f20f6a0b2ca931a1d023e3448013011e18943c287ab031e013a047c689089a186429d802d08161252009c593089a34b4009808f0133147c12d408f8132004c04786050c0e164c3018601089a00fc01a812584d20c8c25d804f09a62b7c50b40998026023c2c98603089a268c2698411007d023e2c98603000e11342cd84db02ba0e6c01f852f17be12f41b184c10401004e30385930c06180422685f30026023c111823901320ae419d815d09aa00fc68a852f17be12f401a87cb048a12ec05684251032369c0b2408f8026180c003859b09b6023c19d803f1a2a175c29785c9097a00d440985070489023e2e485e5011e09a2009c6070b2618042e48007089a166c26d8013057217941348099011f2d7c01440138c0e164c300844d0646004c047809984720902047c51d0c0a164c30185c9089a013c2698ba11762268c1fd82e7048900a643b83fb1165004e19186050b26180c2268029043612440094029864618143018601089a0dd402d80a1013200a40c6811c80531814301804e800f1134201808f000e180430185930c0e181411c8241057234b419d80a7064600a404cc3cf01c900a600386010c0e100c22685930472090415c808f0c061814696833b014e0c8c18a83cf00d5001e0038403089a084411c80290d12185c1e48a6d041d00a62268007042200a4696851c805311342018007024a05d4014821108061134003823914da01140478625048214cc24382b70142062c2538098847334b40f74175800e023c201844d0afa083c0ba821389a602fa108c007011e100c22680a70d120bec108836f0a76189415b8370842334b40ac4007811e100c2268429000e029c34482fb005f2cdc016c15f06f20f0a003c44d0852103422684030852023c01780070c1e1844016804f012e083c1e0803883673774472405585ba0a940504007880610a42268007005b10e40d940078806023c0178007041e0f22003c08f089a001c201802f085200b42998055084e2ccc04cc09708ba0cbc04c420f812e06e601a81778976234a02ac1eb00aa0c5405f803503ae01c44724055966e0392016c403005a001c2ca86251252013c0c6811d0242037c11c823b03b2109a017c57d01f2029c02a802e81f315f4240868913e500be0308b61005e06a2003c429011e100c226800701f206bc05340f9881a029a003c0070c26183c214844d01f22cdc0af40f9887a0f0a003c0070052023c20180f905f605dc67140f9811e100c07c80a7814e376440d40f9814e03e41e481af005b06c401640f98a0606bc02ac1b10a7a00b629d83928053023c2018579041e015434486150c2e0f2429e80a70a0606e401680f900b600a412441b980c22d8401783e881f3029c2818989005a109c02d80ce80ab083c21484030af2023c22682130372186429d8487090200b421c83c2805b2624053850301f2109c02a8123005a092207cc0df023a03e407e80a107de08442b741b98af2189417d82e91252029c2818323009e063428a802702420fbc0dc42138af202fc299823c841f100c2bc844d041e100c2268d2d04e615e4047821304820844106828b06770dbc0ac428b814e075c01a881b11ca01c467e8314842707bc201420f879201641e6417597420cbc4d1408f88061134145808f02ea084c092cd2d04e5023e201863d024a1054047828b089a166c19d84211a5a09cc04b843f0b921804120820f074a0e343ba8a0b15ba0a7409a8424887f025c1dc8431806a14ba210c5930772108404b43b9879202fa19dc82d0676237a092c4150806113429a84d30a6605742c98125047b18940c78928824b100c20a808f0afa201c54985030781023e20a840309b608f41a8828d011e049427f863b152620cc5218b4a842715e41098240824b100c11e83b9024a2292145c403086208f4145844d1a5a100c218823d087b11342148439966e0de221bc8331b6620b2219c8e511be0d946d94431882a100c226809703de34b42c98421079210be05f83c116d11086345852e882b100c0018581012d103659b810e8807100c20a840c879f0f3c02741638d122ce40e2828d114a0e2c243804f09a60e1c6a48b3702c51056344844d0a3a102c175440d80ae100c226885f1ab2103417c89a309a6025c208c4b1150a236a206c0570806217c6ac8409089a102e2dd8b368813039404b84079a9211721e7c4d3166d0bae0e2837907860bac1e787aa8807100c1f0c3d507c21ffa201c40307aa1ffc40b825b0b76147a201c44d166e0f543ff807707e30de412d43e9890215dc20643e1867a216c032825a86e315f4696856515f20dc21edc689007e057c1e182fb05d61eac1e78b6887ab0ccc19a8812879f) (ReplayFast.packedGroup 6 0x147c0f48295105a075c4a5807d0962255c07380df0ef6005c46f81450105075e00b88df052a20b40e2807d03e6147c1b58b0f118a075c456819906fa21c20ebc29503ae20b20f9c295105a07cc45681d79a92075a0f9c1f3008e01f414a882d002e237c1878871062a076c0f481c512da0b7c19982890f3e1ea43d089e70de21ec411a82bd07860cb43298197129617dc275866483e70a5441680170876237a0f4c01711be0a5441681c501ca048c00b88df06f20a5441681c503d20f0c196807d061e21c4072831503b625b416f8047016622b419982890a4a1e7c3d489e70de2065c11885c903f215b42ba84010b0902ce0e288a5070202cc000816d07362d8a0f4c01711be0ef414a882d01ca005c46f8379020b0714082843a80fb005c46f8295105a2824344807d005a0bec175407d83ae005c46f8295105a01f443882e31a2101f600b88df052a20b450481c50d120b7c0f488ad167222941c583b7090e031c2a480cb00f9031e063854883d3005c46f8a090162231407b894a83af27dc4ab41bb84160de40db83c7078506d62a280070c4505ce2e483fb048904ae2bb850480c70e442bd806281eb0a840dd88a4813b114403f4019838e313a00bc01709621ff400c80f5002e25bc0b988c509d60d7c2dc87af0e061c343dd899f013a22b42eb800f10e2015c6b4409d8cb212f41af832f0c820c142588a5b013a1abc190812b057d05ce1d481d70bae005c25c84b112ae0f040b9896d17ee044415d82f7064624ec05041738ffa23fc07a896f02e622b419785b5057105ce2eb817310e2160400b41738752075c00c8221047103d607a85d6828b07cc0f5877a81eb005c07a82b70972043c1b640f581ea247425d801681eb00d44a583a9056e21c400c823901fe12e402e829f0141014e19b8b2f04322c62028c123053e2c62019c261029100664b783a9002e175c0eb801912da00cc028806b05e213ac46280f50f76267c104805701fe12c44ab829f179e02841e48323090e084a028c3a90bae00cc0eb801712de171c0288053062a037c3bd81450f6a303411088c4828b277c2588957001e040c02b8b3f12e9014e00b896f00a213ac1d485d70066171c0eb801912da07bc0f6805701fe1dec06f80fb0896088412280d5118a051407a84d70f76014c1dc40518bae00cc2e382b7060207b4140877a806700644b683a903ae175c4b781e9118a0bc4181817306c60adc1d182f705ca028403a81b5000205b4142813b0ef607d4028803300e60f8a0b9c017003225b42eb817310e208260cd836882e70ea40eb8017003207a44628303115a0cbc4b682090f52267c0b94209967e12e410441738752075c4b78017003207a44628303115a0cbc4b684bd0ffa0eb41d782c3141231743cf87a10e061ec4104889f155605cc31989cb0e1508261e482450b7a01645c382f70411006600c88c503d20064462896f05ce07b4164830180d60adc18a42e78752175c4b78019118a075c14e829f01420b2403582b700ea06d42e380010da21dea164c3570bae005c27580f50f76267c2c08057125a21c200cc3a903ae006411088ac803325bc47f87fd065e0ae42da83a300310ae61d481d7002e12ec59f84b909620ae448e40198bae0cbc3208cdf10e20b5c22b87a9133e0ecc1d481d706060bdc05086410bae337c43884570f521bc44cf879f0e060b5c15b801711fe1ff40c8801905e201d40b68001027e04ec3bd81f500a200cc22384b109ee0f8c15cc3b512ad0ade07285d6820304041f542ad80ea0282104c4cd014107060e2893482031cbc61f831e810707140308027060204044f085310412028424181c1010600ac2278a8f0a810a2e31f8641001e22ca138c3730e0d09ae25c809684bf0d441af823b81ca0c52107c8b306b622620f4c96f11fe03c4456407380e6113422086cf0535075628f8b010629037651d8975023a32c406e879a82c7115452f415b80ea1182092c01302b6065203ec689000601f459c40c78026013c31184d3070e08da017c87703aa00bc19988b3018e23d428c40c783aa21dc01783331166096c03ec1c50d12004c47d87ab02c607a45ae85830ace2ab4063402f90ee00bc03e812483ab01f441983e1005e21dc092c92303aa254203ec951004b049420f8429166e12040178013041e00941f9823b02b601f211dc8e517be00d408783c904270f04027420f8afa120410788e500fb1a2410986230f5601f46da420f806a083a109c5c904c200a401a83f111c904960098125041d00965928024841f0f2424084bd096220cc4ae83c108e609a41568622824b12040178013006a2394344815b097a12c4419895d038a097c47a807d17b600a43d585c916b900be4a8802f048a00d447284bb124609946da402f802600bc01a88e50d120b540ca402f92a2004c1e482d5155d004e0098007005e023e01a88e4805f023c0ca80078026001c2cd83fe8027004c1e481110792084c0928481079211342cd84db04762574544895705f2083c46d83610cda1ed43b6826b007a21b46d6802e84d70f2404d837308e6122211ec361040108ee1078210847322b416488de842312c404b420f811e0496107844d122e0f2425881651232044430085930c0e1814092420f87922a4c25a84bb104e251c04b81c50782013c2438054832b248c0bac4bb12a1))))) (q (q (q (ReplayFast.packedGroup 6 0x5c01485b30042217c009809702e213ac4098057047a12ec31f864110ca21b41ac885a80530084029802110ee008442f8013012e005c3e9886100520f2418d82a30056216a014c02910b612ec43283591b9900ae1b1805710c212ec43280870c7e0d64436402989d60d8c02b87d310c2190415184bb06362194240809b027e0b94100859b01ee188c1e0808b04c209a41f98bb1064637dc22382fc8043025c0148b690042025c25e8029002e004c0158831106612ec212848107920f040278191008a345426081f0808b19040f8402b897a20cc19c80fe8053008419c80970042004c01483c9002e00ac00a80ff008a0d6404888b30f3e1c0c4d583c104fa03ca022c01701fe2aba015c01501fe36d2014c0970042004c01580e3002a36d408883c10b9209a4122802916ca11cc022411b811614fa071cdb501c60b5c1d684bb0e42277c048892281c70d5446583030646088407188b31b1a1e42015c017012e0084009836309d603fc00a811b0902026c09f863d0a962cfc100879f0b3616cc4d582e509de172413483230abe2c6405083e7080a00ac142413f890209142bb82d50c4a166c00382bd1876064417e411b897612c448c83c11666046c4508d49020625fc4ba8462823705cc05f40ff86c613ac2d3834b0cd903de240809b08e609a4277402191ca008402840d186ba22da010c0170026025c01083c911c6169c25d88d30962236c0688467090603fc2d384eb119e1f8414480f70f421e9c45b8a0b0f621b741818c690cca28dc2ff80a107b2195c0b782c481a3234c46d80d101ff226c556829d0061034646d88d309d6233c14480f70f3e1e8445b89ab14161ec41818c690cca0f441ec83070e620fac5c783ed04e237da010c0970042117204dc09b027d00861e0802111362ab46a48b6519fa0a7410b8031008900861e08097002612ec07b88d3116e0b3c02140138026008402b885e8043025c00980570ffe03942038d588027004c010805382e2204a010c013002e008402982871066016625e80968043004c00b8053012e12f440e8bdf00b220c407f8021032206b40de80a10606206421683571a2a1304232402180d604bc1d182f700860b9403a848702d203140b680d1004212ba07fc4bd00b220c41e4839b073a0574130842e80b312f45ef85a700d601643d087b115d220640218075037a03fc1d1816902da034407484ae81ff12f45ef85a700b21e843d88ae910321e9c36e8a0b0f521bc43cf870309b605941fa86650c5208840e68d1480b3115c62e84c11a29014e00980518a5e025a019c7b102c219b2009c01310ee004c0878033012e0f245578481004a1522019c0330026043c472897901ca025c00b85ab03c2043455783f500a2014a019c01310ee004c087809700b20f2455784810a92013c0d583730065016600988e5002a03940358aaf01221ea4584805881c70f04027811108ce17242fe405981ca043c02c409198ba12c4459835912b9016616b86f1046a011c091405385ae156c2ab83d907be18ac22b87a90f4e1bc436e82350bfe02a4358405185ae04343b88a0b0de21e8411a8c5d0962011c4598e010235004e04b80170426004c143806501ca043c25d88651612005c07283610b661d3442d80ff00a1004e04b8213021e005c02c80e300121f64029400987921204027854906e6022c1ce8013001209842774053821e03940358b0900d60394352809110b603fc18a80531b4902460358c5d01221e8450587b10086155c03a862f138605b2071c14100b3084c0878231079201642408549009e004c1b982e509de09a458c824301410166072806b1612039400b80e30b36016425d88a11a92374a02cc1730512016425d88e9029622ea02cc3c900b2010c2c18b2881c70394352818d00b212ec45088bb1a9219641ab80e31231016612283c906060e8c1108058831b1a9412283c9062e1d3425d835711760c0c1d180598b7a010c10d8059099a0632118c0170426043c00a80e500d62c2411841cd85ae169c2ff85fb1be631a451b866507b218cc32b82a90c421d143c084750bba02a40e6423180d6169c16b852d0b86136c3da879102da2ba42ff807508ce15041b983c101420c0c25888c08427217c109858b012e043c11883c90976234c240804f07821172118c017021e238c29685c309b61e4426884670a9209fc2a0421390be043c072806b012e08c447183c902ee12041098549009e226c009837302e613ba118c10f00d6025c07280170b4e12ec109889b05121e843d88231066219b432c84db116e05b418182f7055908c62d380e500d6084c44d82890f42282c5e883250f3e190446787e102c2137c27486610462152c28383e50b961cda118c8d3076a1172109cd470b8e0c5407d81ed0f2505863d88a0b18d2199451b83d90cae19640b0420985760bdc05041f384160eec02a41e9800e14fa0c1c4810aee0b540038182827f0dcc239407380ea05b4000813f027613dc1bf807304ba106a0ebc3c305ba106200bc01712dd051620782a080fb1eac5394017929612e400b88df052a20b44a5807d0f4212ec0a2891d115a23d458f407d83d20a5441681d7129613ac07380df0ef601f44b6801711be1ec42588c0d147a255c462851f039e171420c824e828b0a54416894b00fa005c46f82df097624741fe8871061e) (ReplayFast.packedGroup 6 0xb3c555823703060052012c013000e005c2d9828f004a00f60cc8818804b001c196800c8027001c00980391065004e0038017004a0a3c01c881906ba19644098641066620bc418817300260a941b7401385ea0cb416e801300a900e628f832d038a075a01bc1c5065a0b7402a8487024e0f040634025800e0cb416e84190059004e24384cd029206d40458bcc801b0de407281048013051c098829a800f001c04b84bd0026005c004800d106612ec2128025078200dc2608da3053e0a746c580a1026a028c24184cf00be001401c82d10a9612f4260883309760d842d987cb103a021411085411032136c0aa8659033a19343da89a107b20f7c249847503be18e45ee8746806f12f441983610b66205c0538037000a0f24240811b009e14fc15e819109b630ea01bc64106c204e2012c117001b002404b80070026005c006849d0782003c5998037051620240d988b30976248c012800518ba1ea43d087a7029a267c50586dd0042097c04382c705b60232012c3c9004a0dea01bc013001a127400783c1000e12ec01b80050792049c04e803d02360ba4239403d914223a407888ba806f005c00384bb002600341b085b307822ccc24e800f006e018401084eb147a1ed44ef8c5d168e021c31e8038806f22843f388e90e9a03c415181db1176039401b403989d6005c2a583610b660b4451e864d0f5e1eec3da87b71356267c3b686dd0aaa1b9c1ec811f07ce158c1d88dbb0326193a006cdb5000e004c00b8581007a00141e4800d007100f6071810f01ca2d8401c4037806e0c52006c4810136041c01e83f30489002600380970026005c079800d0012010c00281ef053a0a7c5308164808b046c0b24043801a001c04b84bd002e004c07980090be607bc14e829f05c20284021806b010a01d42c4829b052203a407081310b2a1e645e683a3073a051c0b44043897a20cc26085a706c613ac33681650f5e1ed402f84cf13561db411f854b0aaa07e41e8856307ce0eaa004c097097a20cc3e5881d0446205c05386410086001405683c91032027408880a30b9209142a586510f3e1e844d587b10ac2080c004836308ca064c1554009844606f40048164808712f440b87cb103a20cc15180f102ca010c40c400d802e004c00380f3093a025c007800d051606cc45980f7079231743cf8703019a07bc25d892300c2011407f83c116660bc418185c7039e0c8c050879b090609742e287d10a81011600983c11666001c1a88355008a171c46581310b8a1e6a07bc49d001e22cc14583c118ba1e7c38180cd03de12ec4918061059e0274465835501ed01161a883550b8e232c0e7879b05c202ba006c0f3093a003c1e08b33012e01141e480050b4e03341b184eb0cda1ed44ef8c5d0ae212ec450800d0c7a021a006c49d001e0f0459980cd06c6169c275866d0f6a277c62e876d1be61f6c25d88a10ae2088c043854b14fa15541ef8493001a22646268225061a0c2a006c49d001e0f04599800d06060bc419182050b8e073c2a08a9f05061e52022c49d001e0f0404b8223008a0014139811b024e027425d88a10fce02b445d4127838624ea08dc48103d21fca022c0970976169c24e800f019a0d8c275866d0f6a277c62e88a107820b3c04e849d001e0112079c0f3022f08442444043808606f417782b281e7025c2c080f31b6903fe46580f794aa0e7c0d140f3819a12ec07180050336374a071c4eb06c62cf46ef8bca819b07bc028c06b047500a635080a0800f001c028400d8906010a003c8e5001a025c0098223000e005c07183c9000a12ec01484b10a4d00a646985b3044600a446787e1004213ac1b284b10cda236c3d787b50f6e0f0459989ab0eda1b7469b80870a96332c2aa81df03ca0f441ec84930932294c45b83030646301403083230142009c05183ab01da0f9c4fe856303f20c6411f8225057a195c3278737024e0332071c0970026160404b8013009611741e082cf008a02761048110810f01842bd81c907da21cc12481af04e20aba025c177012d003604b800d0026088c01480070792239400284bb0ca2234c3d087b1004213ac51e400d812e0034472404582220aec32e83a10316009a006c013044600a400388cf002e003425d836511a6021c03088e30afa120404d81a9007a24a402582611a5a1fca006c4bb0042234a003c8e50026001c0f7800d11c60114053807911a60a7409a40798976025a022c00d11c6004c501809703de29b40bb40298c7e1904293400d802e004c04b8029044617cc25d85a70962234c46d84bd1036003c2938641008a01841e081ef002e092411f800d0af6045c2f681c3162601742a08079166e04c418882928123236c111800f0a4e0b3c320800d008b0b840d88c04801b01840f784eb049208fc2bd85ed0a9600341a885d90cda196418287b50f2e1db4015c4930aa900362e38293013a0a42003c0970a5e025c00980070792001425d88d3002e169c0f7802909d6233c11184b111b6149c3208651010e1e7c3d083510f62171c33281cf039218cc31782e10a6207e42424007812e004c01588e30976234c240800d000e0be4179811b134500ae04b80290026005c25d852f11a6233c11184b111b6149c1e08641059e021c1ae88b7039e0c0c05040298026025c0f7806b047614ba010c10f01ca2d82009c02110ee)) (q (ReplayFast.packedGroup 6 0x1a24026802b104212ec01f402b8022012c344803f0022012c0158265009a2da2015c0170056013440981e1005e001402583a90b66004421b86a506a20d94199825b11050136015801100961a241d482ff05d6013c01f8017005e00141b28a2d0f6a1db43dd86fd0daa1ebc4f3870d0c7616cc00884eb09761f9c47488bb10ca07841658b6f17a2156c57283d9093205e437f81a70099013e00b802f000a0044015804b0d120bac1b28a2d0f5e279c0e2863b0902013c022c4ff15fd00ae008804b0d1200fc008804b0056005c01780050d120bec0168365145a1ebc4f3863b0ca612ec41080f90b9219cc27f80448057005c01780050096004434482fb005a0d9451687af13ce02c431d8003032e172407c803f000a18ec00b802f06ca28b43d789e715fe065c3da876d0e1a194c2d98011097622ec450830508920d140bc86ff04a204b40be85db0a9600ac31c404b805e0014281808500ae012c04b8011090202140178005002e16cc01a858b10be022c6ac808f06ca28b43da84b10eda09bc46d408f81ca101a045c017005e001431d86530b6600443998b5f0f3e136c27589e7021e357c2a04085811602140028011020e025c01a83ed08b902160178005002e16cc04280570b16217c352843308123562042c0170a960214045c09703720012042c017005e16cc0088005004201841b281a9145a0f44512402f802a254425e8951000a004401a88e51066005c045802f0109022e0928085822a2aba008c0110029015e002801700ae04da008c011097202742618085012e0d940028cab010f1ed44ef84bf000a18ec413886b122e12cc14489470196229a042c4c3012e005c1b2800519561ed43b684bf0b660bec00b8827122e15f465b84b303b629f4045406f81ce037c3af81c90f0d0046261809d097209ac037805506f20ea441388f310d606dc008888309661e72008c01703c2001432985b30c760cc4144833306b61e7c3d487a10d4a2d7c4f386fd0de2282c26d84dd09ca00445e8816d082e0ad403386f7045a09e40fe825680df0de402a8315104e34d40db84b30a72251a02ac0e5104d010e4f387030c920684534403d811e001201bc00310ed001600284c3008602840028085006e12e401e864106662444056403d851a229a01bc00515e2001401e84b90086015404280a1015a2bd43d78703008600f400284b9011a1904259803f1ae221ac030808b03de00da02ac51f041601540374085810a02dc0028af1000a12e4021803d0a3e005c05080db01ca01440db808703b607b408e83330a5a136c0b380d30f4902160028043010a005205bc005007a12e405ac827019a21aa056c28f117d01560f782ed0a3e0f0c147805502a602d405d81810b2a091a055c57b196d029e5f780f481372fbc17683c4807b001400b803d014e02ac050809b059a16ac0f0836509ce2ae425f864d03a61eec3da846b0dfa1db413b827b0b3a156c153806d097202da04dc017000a029c05580a10136010c199808681570054002803d008602ac3f68017000a010c01e80a7014202ac0dd84a10f420a2425f828d114102ae12283c703e5029e00280a7140d01be0378812814f00145788043007a001425984b91ae2022e05380610af6022c09140a781ce07244a340a1800a027625c895080730c1401c8326813707844e8852d0f2214ac3b1408d90d6000c453408b82fe27840b1403d800a2bc400284bf0079017e1bc823a807b00f452c8004807b010c002801700be16ac31e803d03c236b4352876d09660ccc3da80871572257406588b2810f0a3403b403d807a281c002405f8086001400b805f010e02144bc85b306ca139c6728d4e810f010c002831b010b082c03ec4b9007d01be16e807d00a9017e02181bb002900f600280170086017c111803d063601bc0ed84b90c7a018401f895115721ebc38180378086000c453828f077e0ef445f81210a620c14076803680df12e42d58a7d0eda1ed455c8950807b010c030800305f615f401e405f80c206dc0728122808709ac002403d94c60a5a01bc1f9064d00660cd81768027028458c80c4801b076c5808b2f03a20cda003c1ff02022e3a002c007051a001c0068005065a015400c83c1006e004c4194037859e065200cc055038e257425b80d9106500160068007065a01540e38019006e24ec0024037807a00dc1b280170b6600640038055038e0cb4415804f09b6119c33687b70dba17e42e480be8033001c02a800d051a0a3c00b832d078200dc00c85b306a2010c02f8c490439017e32c84b71181010e0e3803f096203644144037800e01541968037001900f6003832d001a0b744f0802c80730d0c1a2824d015604a419540378a3e0062006c00d000e0cb4012c4bd007d004e3f18a92801b001c009800d051a22ca006c013000e00e40098007001a0a3442d400d802e00940f085b30026001c196828f051a083c44c8c4d0fb62274006803711620b342ef806f0df500960098007004a00e61468816804b00e400340138026001c02a8951002620cc003832d155e12c416783c112b9004e18b8007065a004c40981c500ca0f0c16e8055018602f40278121019e0f040854013804a005c00985b3000e0a3c01e80170086001a01bc2dd0f5600da021c33300aa0d940f085b3065a00fc27584bb0a6e14b457282590e0a) (ReplayFast.packedGroup 6 0xd7406b80130b52019c28d80c8808b001400b8cc7044e332a021c005114224640818d49136a25d46fa4037801e001431d80310976248c01b83331166032c6da4037801e004406d851f000a18ec28e8015006212ec49186510f3e36d4002801111ea22cc29283ed0956010c252879b1196143c2e24031800a003c008851d002a18ec00b80190ca613ac25885a70cca12ec3d789e7006200dc43683a7007300141f68045094900de008800505da07bc5c880aa8063004406d800510ca2464005800303de1d7c5c881cf0b7e329c1c840198022147c28e81c5000a00dc43b856505da07bc6ed8ca70976248c01380ab0316087c1c8400f800a00d404b845d002e00642a58097000a00d402c804d001e356447284eb0c7635240818aad19fa07e410a8323097604844698b190062145401c8b6516960f9c57b4019812e001401a8059009a003c6ac809f08b9003e02c8097000a00d4008885f001e006418d400f80b2025c00b8005006a00442f988e5071e194c27584bb0b4e12c44698665001e236c04887af00e213fc4f385c7175a0722026c059000a00d404b804d10be00440f788e50976234c1a0804f0635013604b8005006a013402788e480a7001428d8736809f00145e98016809b005c02c8005006a1f8446780970c760054472873309d61e7c3d0870313ce1d3c50587b103ba303445b84bb0962234c46d8031113604ac003c9ab0e06001a018caad072a00c2024c017000a1ccc3d08a0b0f521bc43cf86bf13ce1c0c2d3863b149616742ab8621033e18dc024841316ea30ba025c01104ba079c0258299052609b403f404b802204c42e2403b85b200ea023c33d0666205a01cc36301a100a6002863b1a75008e18d8011097221ac0cd8d70804317240cb401d841a0dda00dc2071135004601080110be6001431d801700fa008c05488270976001400885f3010601f40148023003a0d6c01087cb1032006c1c08816803b004401082cd002e078400280830ca616ac5a486c90df630946168c35067a1eec21a80a5079615342a785d30f961bf423a801d04ee1d1437982568047001400885f3002e020c03e802103c2194c086802306ca011c3648c250f6a0fe43b68a4a8047001400885f3002e01f401481c500420b340f082230c760de40728039062a047409181f7004602cc0c2810b0002059c049844f0101011e00b8011000a008447782cd03c2020c32985ab06ca128419886fb184a30b461a86eb086a0294036854f0ba611d43a386ad0dca08ba01cc1c501ca35240918077008e10aa014c005002217cc00b808300fa0084111805711de1f8404b8079003612f4258889b0a06027c46d4021804206fc00280110be6020c03e8021013a131425d84b5104e251c0e2803906ca027401084c5097612d44a38005002217cc00b808300fa209c0e28039011a1fc4329863b0d921ebc4f3804b005222fc0e789e10706118433b8a4100b613fc1898249047e15a4252404b8f6a1db43d789ab0106004400280170a9628cc1fb8b208073209c02a805f023a03f469a402b86120f5a014c017000a020c32980110d921edc36e808f0b561ed43b68df30f5e279c3868703004218ec522830509fe1c040bc84a9025a04240768c6305a600e2010c021013a014c00280830052245c413802b068e229c19a87330f3e279c2bd863b010a08ca014c005002217cc03e8165010600a41ad802b0af612f45b4881907da1164230402b800a020c3298011136a00aa014c0050106194c008863b002e1b243d78b6913ce00a4017c57b010900a6002804d0105008604e8083002217cc002807d00422194435802906ca0d6c017885c8053019404e80050106194c00880170d921ebc258886d11ea216c02784ab07da00a403085c90aea07e415881cf0096129442e850f02860d3a030c017000a020c32980110d921ebc4f3863b032d00a604e88f510b6020c00b80110b560014017885d094a13fc5224021813a001400885f3010601f40e280030042245c014835106ca0d6c11d87f901ca22ec0f5875f0276035423080fd01b100a600181c50042228400280830ca6004400b86c9009e1ebc258870d123201840f5820d03b2092c22488bb04c6073c4f0802880c324640d7806f0a721d7a010c083004201841b280cf035e022c2bd8a1f03d62612045c017000a020c32980110d921ed43b685f3069233546cc808a813b01e404e8059800a0164281409d813a09ac00280830ca6004431d8017012e00d4469802106ca12c436488db0f5e013c4f38800813b020c02b885e810705d4041408f80220014047801681070044002863b002e027404180a1106602a619e84bd01d5028601e80050106027431d88091246006c45980cb0a31027e6a48aad042e33f2041c951124621dc01e809d00222f8c2f981c5004201840d78b61019e376c0a680831b69027600880050be601f61cc807c811f174c160401b80220b3400b81e10b56027c1998289097a27443d487a10f221bc450584d1046a156c0c480a900361ac2045c1f9057a14c2042c653115d013e002804d8ca6004400b83a70d91012e38189e704cd00be072805d08c100ae00b8011000a17442d587690f1a1ebc665827514f100460088014804b13b41e98c870cd50046008802f0d120094015402d8d120bec016402f812e12f4015c0110096))) (q (q (ReplayFast.packedGroup 6 0x2d7c2ce84db17fe006435188a709921922004c00b0002025c0af8005002200244a887330f3e279c009800f94622d7c26d83a31442003a004c0070016000404b815f000a254409784db007e2d7c3448a30800f00040058011016a000404b801110d6002c0038335114e159407080e90f4a1ddc5494007800221ac0058011019a00044358009000d003e04b8bef02da059c03d813b0f4900260088001012e0e04005802d0aca038407480370f49001e000886b000e254404b801105da002c0af8005005a15940f7894f01c203a40148b5f0f4a083426d801d194e09040048062800f00044a8809714621a2401f40018016001401a8011001e088c0008025000e356402880e503da07d43c980fb066e112c06a8187043204ec1cb4007800a00840058025002e18ec32887a11416001c5af8015092e156a00ac01103b60142003c0010042005c2d38015000a18ec00786510f42282c3cf89e70e06009401a87e1119e002c07284bb0962234c46d801b0056152c2ac8006805704ac00240278022001447e869117762df2012c005000210c2010c03d0003003c0058001066601dc01283810041009600780010022002c5f7833300ee05143448015002e0cf401285a7000a194c02881db004e1da43d78c0f0ab5009e00780010022002c5f7833300ee05143448015067a009400284bb01ca036c32988a500ba12c40214021801e0004008800b17de0ccc03b81450d12005400b833d004a169c002865302be18ec01a812f103a136c29a866500661ebc3e0816516d226d448183ed065200842ba40259066039402881d501f6069406e401f800a18ec230848715fe13fc0e04013800a002c0af863b00220bd43448461090e065c57f85c909fe06d2000c0110016057c000800d82b20052000c001000a194c00b800f0e661e843d88b8b0f4e1b7450589df0016057c31d80350b4e20bc5af8df317a2136c26f800d002607ea00ccbef01ca05b403a88a480270014005801700021ccc3d085a714162d7c008805103b6125c525400d802201040088005002e1bd434e854d0b9a16442e782528003002c0af800f00222f8c0068bef02b60394000813b03a90036005815f000a1ccc3d486f10f3e1c0c00888cb01ca014400688b314d203b408e400f8016001401a8011001e217c0668430801f002c008800f063614740168b78801f002c0af801100d6003c06680e50476369408e80fd1b99003e00780110016004c25e88130aca038407487990eee343a004c01100d60bb42b281ef01c222941c58075001205a2009c5f30022001403b833507aa15940f780e101d21e6401b8ca70722062c0c784a916d1003e00780170b4e0044005815f00d600145af84db0026039411d81670da23692009c00f002612ec25e8813104200a41a34013800a00d400780170016169c5af80050ca618ec00b882f0022169c399879f09be13a43d08a0b00320d9c19f801300ed006600b8df30022001438a87170dbe1a742a6859d1802173435c801f0395004e0028011097612f4409881910420bb40f78029137a15ec598400f80322f8a005c017001600bc47987f1001e001431d8035002200fc3448951129e28c43298027067a0ccc41388a7038a0e0445f835d01821ebc3dd87b50e1a279c36a876d17722f4445280a3012a024c1368aff006200ac012891707ba0174241894701ae004c2858067034e055a012c02508d208ac56d402b80620014008851b15fe028c5dc835d0ca6005c015813d0a120c342118ae480630d7427684e1005700145dc80110146146c6be859902521be412a80b8804f0014017800f007e254432986891462253c008851f002e002c47987f10c7619444178b5f0f3e1e843d3835d09da138438189e714161b7445f8bd1004e036c1c088a70d7e00ac02481db062a037c3d2804b083a1712015c03b000a005c57f851b1afa05ec19086370055009e017800f007e2544344894f000a194c31d8017105e28c400586510f42282c5e88b5f029e138427684db02a223cc3f88827004e00e44534027800a18ec00b86510f521aa4262879f13ce1c0c02481e300a603bc58682290225002e017886b001e0044002803f0a3e07bc3448031104e071400580030ff21e9465380370722062c0e78027026500de00881ef0a3e0d32018c02f12a2003c01f86891462253c01880050ca621ac19a88a7070222fc06087af008a2a4a018c005005e2544329800f11e61fc431d8017007e1a244a78a31105e1ccc0148b5f06ba1e7c27684e1117e1c0c4f38381114e1184051819715fe146c2e98c670c4205ec6fe402f801e005c0088005006200bc01b84eb009a005417a86890132011c3998b5f0f3e166c4d584bd102e059424086230c4e17246ba8576809b00dc27580050ca6005c017800f0022147c01885a7009e199402387af02ca2da40a289b507120e041de803902d62cdc20f844d089e0d4a01cc381077e04ba017c00f002200c401b84eb009a12f44098039000a194c31d80170b4e12c433288290f5e279c3298b91005d01360188164808b26d41a3403986360cec15d80f8806f2f8c018c00f000a18ec00b8011038a147406d8015006200dc32984eb0962169c0278665066612ec3d787bb0f6a279c36a87510eda07746f98bd10086011401c87f511520e0445288c1012a024c136805d0906) (ReplayFast.packedGroup 3 0xa146b84009800e004400480b48017001c0008011000a21ac011809b0be60e62004c007104e001c4a8800b000e229c000800505121ea4378879f13ce1c3438183330ca606dc31d8011000e00fc02a839900a217cc00781db117e01a4348800914d1003e0088bef00020bd4006c07308c1002e25980008013140404480270b1e2df2003c4b9000300440058001012e2fbc0af800700120cf41998827114e015406d805103da1e940598b2e8013002c000809702be00440028009001a22fc4a887330f3e279c00f800e801b002400b800b0002025c0af88f3002200144a887330f3e1e844f38a0b0a3a00340288a3103b6)) (q (ReplayFast.packedGroup 2 0x2d7c45f859b015e1e9406f80fd01aa0efc23081190709002e57880008013001c04b800909860002004c007104e004400481b7014e0014003800f00010026004801117de001c0008005104e229c0db800b0a4a11bc4a788bf05ea01540064009801200440038001000a209c05381b7001f0e6417a88a500ea) (q (ReplayFast.packedGroup 1 0x25440008381117d00060048001000e025c0438af4800b002c00380970022036c01f8005000212cc4a3863b001225441cc84e70be60bd401183331222) (ReplayFast.packedGroup 0 0x1c0058005114e001c04b8003021a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2292555 : (runProg 6 (evenMask 217) (s2292555,get4 s2292555 0) p2292555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  intro h44 h52 h60 h64 h90 h92 h95 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2292555 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3929,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z932,Z1854,Z2886⟩,⟨⟨(R Z296 u69 69),Z4003,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1108,Z2054,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z526,(R Z4092 u114 114),Z526,Z526⟩,Z1231,Z2385,Z3550⟩,⟨(R u95 (R u71 Z739 71) 95),(R u95 Z1580 95),(R (R Z2695 u114 114) u124 124),Z3820⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3948,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,(R u101 Z1895 101),Z2908⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4038,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1135 7),Z2188,Z3327⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4110,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R Z1364 u31 31),Z2434,Z3616⟩,⟨Z777,(R u95 Z1600 95),Z2758,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3966,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1018 u92 92),(R u101 Z1933 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u71 Z369 71),Z4057,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1186,(R u44 Z2241 44),Z3405⟩,⟨⟨Z641,(R Z4129 u126 126),Z641,Z641⟩,(R Z1468 u31 31),(R Z2483 u108 108),Z3677⟩,⟨Z801,Z1652,(R (R Z2800 u114 114) u126 126),Z3882⟩⟩,⟨⟨⟨Z187,Z3985,Z187,Z187⟩,Z1058,(R u101 (R u71 Z1997 71) 101),Z3168⟩,⟨⟨(R u90 Z472 90),Z4074,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1209,Z2339,Z3495⟩,⟨⟨Z696,(R Z4147 u114 114),Z696,Z696⟩,Z1515,(R Z2616 u52 52),Z3756⟩,⟨Z877,Z1734,Z2834,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3935 u126 126),(R u65 Z23 65),(R u65 Z23 65)⟩,Z944,(R Z1868 u108 108),Z2890⟩,⟨⟨(R u7 Z314 7),(R Z4008 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1115,Z2060,Z3310⟩,⟨⟨Z540,Z4096,Z540,Z540⟩,(R u57 Z1251 57),Z2398,Z3577⟩,⟨(R u71 Z746 71),(R u95 Z1584 95),(R u37 Z2703 37),Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3952,(R u65 Z67 65),(R u65 Z67 65)⟩,Z973,(R u101 Z1901 101),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z340 7),Z4042,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1148 7),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3339⟩,⟨⟨Z602,(R Z4115 u106 106),Z602,Z602⟩,(R u95 Z1384 95),(R u44 Z2442 44),Z3633⟩,⟨Z785,Z1606,Z2765,Z3864⟩⟩,⟨⟨⟨Z153,(R Z3971 u106 106),Z153,Z153⟩,(R Z1022 u92 92),(R u101 Z1937 101),(R u57 Z3013 57)⟩,⟨⟨(R u1 Z398 1),Z4061,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1193,(R u37 Z2278 37),Z3439⟩,⟨⟨Z652,(R Z4133 u106 106),Z652,Z652⟩,(R Z1473 u31 31),(R Z2487 u108 108),Z3692⟩,⟨Z811,(R u37 (R u1 Z1677 1) 37),Z2806,Z3886⟩⟩,⟨⟨⟨Z261,Z3989,Z261,Z261⟩,Z1076,Z2023,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u90 Z483 90),Z4079,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1215,Z2346,Z3508⟩,⟨⟨Z702,Z4152,Z702,Z702⟩,(R Z1525 u26 26),Z2630,Z3775⟩,⟨Z891,Z1773,Z2843,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3939,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,(R u37 Z1879 37),Z2897⟩,⟨⟨(R u71 Z319 71),Z4012,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1123,Z2086,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R u44 Z555 44),Z4102,(R u44 Z555 44),(R u44 Z555 44)⟩,(R u122 (R u90 Z1333 90) 122),Z2411,Z3593⟩,⟨Z758,(R u95 Z1589 95),Z2722,Z3828⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3956,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z994 u52 52),(R u37 Z1907 37),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z344 7),Z4046,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1167 71),(R u60 (R u44 Z2226 44) 60),Z3359⟩,⟨⟨(R Z621 u5 5),Z4119,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1402,(R Z2459 u64 64),Z3645⟩,⟨Z791,(R (R Z1630 u31 31) u64 64),Z2770,Z3874⟩⟩,⟨⟨⟨Z178,Z3975,Z178,Z178⟩,Z1032,(R u101 Z1941 101),(R (R u60 (R (R Z3074 u52 52) u58 58) 60) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4066,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1197,(R u37 Z2294 37),Z3446⟩,⟨⟨Z671,(R (R Z4138 u106 106) u126 126),Z671,Z671⟩,Z1500,(R u57 Z2499 57),Z3710⟩,⟨Z833,Z1712,Z2811,Z3898⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3993 u114 114),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1089,Z2030,Z3225⟩,⟨⟨Z499,Z4084,Z499,Z499⟩,Z1221,Z2354,Z3515⟩,⟨⟨(R u7 Z707 7),(R Z4157 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u90 Z1531 90),(R (R Z2644 u113 113) u123 123),Z3783⟩,⟨Z902,Z1814,Z2858,(R Z3921 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3944,(R u1 Z38 1),(R u1 Z38 1)⟩,Z961,(R u101 Z1889 101),Z2901⟩,⟨⟨(R u71 Z327 71),Z4034,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1127,(R u44 Z2132 44),Z3321⟩,⟨⟨(R Z593 u92 92),Z4106,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1343,Z2420,Z3604⟩,⟨Z770,(R u95 Z1594 95),(R (R Z2748 u113 113) u125 125),Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3961,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1002,(R u37 Z1912 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z364 71),Z4052,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1174 71),(R u60 (R u44 Z2235 44) 60),Z3385⟩,⟨⟨Z629,Z4123,Z629,Z629⟩,(R u60 Z1412 60),Z2469,Z3666⟩,⟨Z797,(R u95 Z1635 95),Z2776,Z3878⟩⟩,⟨⟨⟨Z183,Z3980,Z183,Z183⟩,Z1050,(R u37 (R u7 Z1971 7) 37),(R u57 Z3112 57)⟩,⟨⟨Z447,(R Z4070 u106 106),Z447,Z447⟩,Z1201,(R (R Z2325 u105 105) u125 125),Z3470⟩,⟨⟨Z683,Z4142,Z683,Z683⟩,Z1508,(R (R Z2565 u52 52) u58 58),Z3752⟩,⟨(R (R Z859 u89 89) u113 113),Z1729,Z2824,Z3902⟩⟩,⟨⟨⟨Z289,Z3998,Z289,Z289⟩,Z1099,Z2048,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z520,Z4088,Z520,Z520⟩,Z1225,(R (R Z2378 u106 106) u126 126),Z3525⟩,⟨⟨(R u7 Z720 7),(R Z4163 u126 126),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u90 Z1538 90),Z2680,Z3789⟩,⟨Z917,(R u44 Z1829 44),(R (R Z2880 u52 52) u64 64),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3930,(R u65 Z19 65),(R u65 Z19 65)⟩,Z935,(R Z1865 u108 108),Z2887⟩,⟨⟨(R Z298 u69 69),Z4004,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1109,Z2055,Z3298⟩,⟨⟨Z529,Z4093,Z529,Z529⟩,Z1233,Z2388,Z3572⟩,⟨(R u71 Z740 71),(R u95 Z1581 95),(R (R Z2697 u114 114) u124 124),Z3821⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3949,(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,(R u101 Z1896 101),Z2909⟩,⟨⟨Z334,Z4039,Z334,Z334⟩,(R u7 Z1139 7),Z2214,Z3328⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z4112 u126 126),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1365,Z2435,Z3619⟩,⟨Z778,(R u95 Z1603 95),Z2760,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3967,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1019,(R u101 Z1934 101),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z370 71),Z4058,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1187,(R u60 (R u44 Z2242 44) 60),Z3424⟩,⟨⟨(R Z647 u69 69),Z4130,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1469 u31 31),(R Z2484 u108 108),Z3689⟩,⟨Z802,(R Z1658 u92 92),(R (R Z2801 u114 114) u126 126),Z3883⟩⟩,⟨⟨⟨Z189,Z3986,Z189,Z189⟩,Z1060,(R u101 (R u71 Z1999 71) 101),Z3178⟩,⟨⟨Z477,Z4075,Z477,Z477⟩,Z1210,Z2341,Z3500⟩,⟨⟨Z697,Z4148,Z697,Z697⟩,Z1516,(R Z2618 u52 52),Z3757⟩,⟨Z880,(R (R Z1759 u106 106) u114 114),Z2837,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3936 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,(R Z1869 u108 108),Z2891⟩,⟨⟨(R u7 Z315 7),Z4009,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1120,(R u57 Z2067 57),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z545,(R Z4099 u126 126),Z545,Z545⟩,(R u57 Z1253 57),Z2401,Z3579⟩,⟨(R u95 (R u71 Z748 71) 95),(R u95 Z1585 95),(R u37 Z2710 37),Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3953,(R u65 Z68 65),(R u65 Z68 65)⟩,Z981,(R u101 (R Z1904 u69 69) 101),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z341 7),Z4043,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1161 71),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3341⟩,⟨⟨Z605,Z4116,Z605,Z605⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u44 Z2446 44),Z3635⟩,⟨Z787,Z1617,Z2766,Z3866⟩⟩,⟨⟨⟨Z155,Z3972,Z155,Z155⟩,Z1023,(R u101 Z1938 101),(R u57 Z3014 57)⟩,⟨⟨(R u1 Z402 1),(R Z4063 u126 126),(R u1 Z402 1),(R u1 Z402 1)⟩,Z1194,(R u37 Z2281 37),Z3441⟩,⟨⟨Z656,(R (R Z4134 u106 106) u114 114),Z656,Z656⟩,(R u95 Z1476 95),(R u57 Z2490 57),Z3696⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1678 1) 37),Z2807,Z3895⟩⟩,⟨⟨⟨Z262,(R Z3990 u106 106),Z262,Z262⟩,Z1080,Z2025,(R Z3183 u58 58)⟩,⟨⟨(R Z488 u106 106),Z4080,(R Z488 u106 106),(R Z488 u106 106)⟩,Z1217,Z2348,Z3509⟩,⟨⟨Z703,(R Z4153 u114 114),Z703,Z703⟩,(R u90 Z1527 90),(R (R Z2641 u113 113) u123 123),Z3776⟩,⟨(R u90 Z892 90),Z1787,Z2850,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3940,(R u65 Z33 65),(R u65 Z33 65)⟩,Z952,(R u37 Z1880 37),Z2898⟩,⟨⟨(R u71 Z320 71),Z4013,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1124,(R u44 Z2119 44),Z3317⟩,⟨⟨Z567,Z4103,Z567,Z567⟩,(R u122 (R u90 Z1334 90) 122),Z2414,Z3596⟩,⟨Z761,(R u95 Z1590 95),(R u101 Z2729 101),Z3829⟩⟩,⟨⟨⟨Z87,(R Z3958 u126 126),Z87,Z87⟩,(R Z995 u52 52),(R u37 Z1908 37),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z361 71),(R Z4048 u126 126),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u95 (R u71 Z1169 71) 95),(R u60 (R u44 Z2229 44) 60),Z3372⟩,⟨⟨(R Z625 u5 5),(R Z4120 u114 114),(R Z625 u5 5),(R Z625 u5 5)⟩,(R u60 Z1403 60),Z2463,Z3661⟩,⟨Z794,(R (R Z1631 u31 31) u64 64),Z2771,Z3875⟩⟩,⟨⟨⟨Z179,Z3976,Z179,Z179⟩,(R Z1044 u5 5),Z1957,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z424 65),Z4067,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1198,(R u101 Z2304 101),Z3449⟩,⟨⟨Z675,(R Z4139 u106 106),Z675,Z675⟩,Z1502,Z2560,Z3742⟩,⟨(R u65 Z840 65),Z1724,Z2815,Z3899⟩⟩,⟨⟨⟨Z285,Z3994,Z285,Z285⟩,Z1091,Z2031,(R Z3232 u64 64)⟩,⟨⟨Z503,(R Z4085 u106 106),Z503,Z503⟩,Z1222,Z2359,Z3519⟩,⟨⟨(R u7 Z710 7),Z4158,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u90 Z1532 90),(R Z2645 u123 123),Z3784⟩,⟨(R u90 Z904 90),Z1817,Z2859,(R Z3922 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3945,(R u1 Z39 1),(R u1 Z39 1)⟩,Z964,(R u101 Z1890 101),Z2902⟩,⟨⟨(R u71 Z330 71),Z4035,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1128,(R Z2142 u58 58),Z3322⟩,⟨⟨(R Z594 u108 108),Z4107,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1355,Z2424,Z3613⟩,⟨Z772,(R u95 Z1595 95),Z2753,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3963,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1008,(R u37 Z1913 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u71 Z365 71),Z4053,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u95 (R u71 Z1175 71) 95),(R u60 (R u44 Z2237 44) 60),Z3386⟩,⟨⟨Z631,Z4124,Z631,Z631⟩,(R u60 Z1413 60),Z2476,Z3668⟩,⟨Z798,(R u95 Z1636 95),Z2777,Z3879⟩⟩,⟨⟨⟨Z184,Z3982,Z184,Z184⟩,Z1051,(R u37 (R u7 Z1973 7) 37),(R u57 Z3116 57)⟩,⟨⟨Z458,Z4071,Z458,Z458⟩,Z1202,Z2329,Z3472⟩,⟨⟨Z685,Z4143,Z685,Z685⟩,Z1509,(R (R Z2567 u52 52) u58 58),Z3753⟩,⟨Z864,Z1730,Z2829,Z3905⟩⟩,⟨⟨⟨Z290,Z4000,Z290,Z290⟩,Z1102,Z2049,(R (R Z3236 u31 31) u64 64)⟩,⟨⟨Z522,Z4089,Z522,Z522⟩,Z1226,(R (R Z2380 u106 106) u126 126),Z3531⟩,⟨⟨(R u7 Z723 7),Z4164,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1540,Z2683,Z3801⟩,⟨Z919,Z1831,(R (R Z2881 u52 52) u64 64),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3931,(R u65 Z21 65),(R u65 Z21 65)⟩,Z940,(R Z1866 u108 108),Z2888⟩,⟨⟨(R u7 Z305 7),Z4005,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1112,Z2056,Z3299⟩,⟨⟨Z531,Z4094,Z531,Z531⟩,(R u57 Z1248 57),Z2392,Z3574⟩,⟨(R u71 Z742 71),(R u95 Z1582 95),(R (R Z2699 u114 114) u124 124),Z3822⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3950,(R u65 Z65 65),(R u65 Z65 65)⟩,Z971,(R u101 Z1898 101),Z2910⟩,⟨⟨(R u7 Z338 7),Z4040,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1141 7),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3331⟩,⟨⟨Z599,Z4113,Z599,Z599⟩,(R Z1366 u31 31),(R u44 Z2436 44),Z3620⟩,⟨Z780,(R u95 Z1604 95),Z2762,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3968,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1020 u92 92),(R u101 Z1935 101),(R u57 Z3011 57)⟩,⟨⟨Z386,(R Z4059 u114 114),Z386,Z386⟩,Z1189,(R u60 (R u44 Z2243 44) 60),Z3425⟩,⟨⟨(R Z649 u69 69),Z4131,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1470 u31 31),Z2485,Z3690⟩,⟨Z803,(R u37 (R u1 Z1666 1) 37),(R (R Z2804 u114 114) u126 126),Z3884⟩⟩,⟨⟨⟨Z190,Z3987,Z190,Z190⟩,(R Z1072 u69 69),(R u101 (R u71 Z2000 71) 101),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u90 Z478 90),(R Z4077 u126 126),(R u90 Z478 90),(R u90 Z478 90)⟩,Z1212,Z2343,Z3501⟩,⟨⟨Z699,Z4149,Z699,Z699⟩,Z1520,(R Z2619 u52 52),Z3762⟩,⟨Z883,(R (R Z1763 u106 106) u114 114),Z2839,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3937,(R u65 Z26 65),(R u65 Z26 65)⟩,Z947,(R Z1870 u108 108),Z2895⟩,⟨⟨(R u7 Z316 7),Z4010,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1121,(R u57 Z2070 57),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z546,(R Z4100 u126 126),Z546,Z546⟩,(R u57 Z1254 57),Z2404,Z3589⟩,⟨(R u71 Z749 71),(R u95 Z1586 95),(R u37 Z2712 37),Z3826⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3954 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z992 u52 52),Z1905,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z342 7),(R Z4044 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u95 (R u71 Z1163 71) 95),(R (R Z2222 u105 105) u123 123),Z3353⟩,⟨⟨Z609,Z4117,Z609,Z609⟩,Z1399,(R u44 Z2448 44),Z3639⟩,⟨Z788,(R (R Z1628 u31 31) u64 64),Z2767,Z3868⟩⟩,⟨⟨⟨Z161,Z3973,Z161,Z161⟩,Z1025,(R u101 Z1939 101),(R u57 Z3015 57)⟩,⟨⟨Z410,Z4064,Z410,Z410⟩,Z1195,(R u37 Z2285 37),Z3443⟩,⟨⟨Z664,(R Z4135 u106 106),Z664,Z664⟩,(R u95 Z1487 95),(R u57 Z2493 57),Z3706⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1692 65) 101),Z2808,Z3896⟩⟩,⟨⟨⟨Z264,Z3991,Z264,Z264⟩,Z1083,Z2027,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z493,Z4082,Z493,Z493⟩,Z1219,Z2349,Z3510⟩,⟨⟨Z704,(R Z4154 u114 114),Z704,Z704⟩,Z1528,(R (R Z2642 u113 113) u123 123),Z3778⟩,⟨(R u90 Z895 90),Z1799,Z2855,Z3919⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3941,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z954,(R u37 Z1885 37),Z2899⟩,⟨⟨(R u71 Z321 71),(R Z4015 u126 126),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1125,Z2122,Z3318⟩,⟨⟨Z574,Z4104,Z574,Z574⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2415,Z3601⟩,⟨Z764,(R u95 Z1591 95),(R u101 Z2736 101),Z3830⟩⟩,⟨⟨⟨Z88,Z3959,Z88,Z88⟩,(R Z996 u52 52),(R u37 Z1909 37),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z362 71),Z4049,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1171 71),(R u60 (R u44 Z2231 44) 60),Z3382⟩,⟨⟨Z626,(R Z4121 u114 114),Z626,Z626⟩,(R u60 Z1404 60),Z2464,Z3663⟩,⟨Z795,(R Z1632 u64 64),Z2772,Z3876⟩⟩,⟨⟨⟨Z181,(R Z3978 u126 126),Z181,Z181⟩,(R Z1046 u5 5),Z1958,(R u57 Z3110 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4068,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1199,(R u101 Z2311 101),Z3458⟩,⟨⟨Z677,Z4140,Z677,Z677⟩,Z1503,(R (R Z2562 u52 52) u58 58),Z3745⟩,⟨(R u65 Z843 65),Z1726,Z2817,Z3900⟩⟩,⟨⟨⟨Z287,Z3995,Z287,Z287⟩,Z1094,Z2033,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨Z509,(R Z4086 u106 106),Z509,Z509⟩,Z1223,Z2370,Z3522⟩,⟨⟨(R u7 Z714 7),(R Z4160 u126 126),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1534,(R (R Z2646 u113 113) u123 123),Z3786⟩,⟨(R u90 Z907 90),Z1818,Z2862,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3946,(R u1 Z42 1),(R u1 Z42 1)⟩,Z966,(R u101 Z1891 101),Z2906⟩,⟨⟨(R u71 Z331 71),Z4036,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1129,Z2170,Z3324⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z4108 u114 114),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,(R Z1362 u31 31),Z2430,Z3614⟩,⟨Z774,(R u95 Z1597 95),Z2754,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3964,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1012,Z1931,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u71 Z366 71),Z4055,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1182,(R u60 (R u44 Z2239 44) 60),Z3388⟩,⟨⟨Z632,Z4125,Z632,Z632⟩,(R u60 Z1414 60),Z2477,Z3670⟩,⟨Z799,(R u95 Z1641 95),Z2783,Z3880⟩⟩,⟨⟨⟨Z185,Z3983,Z185,Z185⟩,Z1054,(R u37 (R u7 Z1974 7) 37),(R u57 Z3117 57)⟩,⟨⟨Z467,Z4072,Z467,Z467⟩,Z1205,Z2332,Z3479⟩,⟨⟨Z687,(R Z4145 u126 126),Z687,Z687⟩,Z1510,Z2594,Z3754⟩,⟨Z868,Z1731,Z2832,Z3906⟩⟩,⟨⟨⟨Z293,Z4001,Z293,Z293⟩,Z1103,Z2051,(R u95 Z3247 95)⟩,⟨⟨Z523,Z4090,Z523,Z523⟩,Z1227,(R (R Z2381 u106 106) u126 126),Z3534⟩,⟨⟨(R u71 Z733 71),(R Z4167 u126 126),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u90 Z1543 90),Z2692,Z3805⟩,⟨Z922,Z1850,(R (R Z2884 u52 52) u64 64),(R Z3927 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3932,(R u65 Z22 65),(R u65 Z22 65)⟩,Z943,Z1867,Z2889⟩,⟨⟨(R u7 Z306 7),Z4007,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1114,Z2057,Z3300⟩,⟨⟨Z535,Z4095,Z535,Z535⟩,(R u57 Z1250 57),Z2394,Z3575⟩,⟨(R u95 (R u71 Z745 71) 95),(R u95 Z1583 95),Z2700,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3951 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,Z972,(R u101 Z1899 101),Z2911⟩,⟨⟨(R u7 Z339 7),(R Z4041 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1145 7),(R (R Z2218 u105 105) u108 108),Z3335⟩,⟨⟨Z600,(R Z4114 u106 106),Z600,Z600⟩,(R Z1367 u31 31),(R u44 Z2440 44),Z3632⟩,⟨Z783,(R u95 Z1605 95),Z2764,Z3862⟩⟩,⟨⟨⟨Z141,Z3970,Z141,Z141⟩,(R Z1021 u92 92),(R u101 Z1936 101),(R u57 Z3012 57)⟩,⟨⟨Z387,Z4060,Z387,Z387⟩,Z1191,Z2276,Z3427⟩,⟨⟨(R Z651 u69 69),(R Z4132 u106 106),(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1471 u31 31),(R Z2486 u108 108),Z3691⟩,⟨Z804,(R u37 (R u1 Z1672 1) 37),(R (R Z2805 u114 114) u126 126),Z3885⟩⟩,⟨⟨⟨Z247,Z3988,Z247,Z247⟩,(R Z1075 u69 69),Z2011,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u90 Z480 90),Z4078,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1213,Z2345,Z3506⟩,⟨⟨Z701,(R Z4151 u126 126),Z701,Z701⟩,(R Z1521 u26 26),Z2627,Z3763⟩,⟨(R Z885 u26 26),Z1765,Z2841,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3938,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,(R u37 Z1873 37),Z2896⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4011 u114 114),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1122,(R u57 Z2074 57),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z551,Z4101,Z551,Z551⟩,(R u90 Z1331 90),Z2409,Z3591⟩,⟨(R u95 (R u71 Z751 71) 95),(R u95 Z1588 95),(R u37 Z2716 37),Z3827⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3955,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z993 u52 52),(R u37 Z1906 37),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z343 7),Z4045,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1165 71),(R u44 Z2225 44),Z3357⟩,⟨⟨Z611,Z4118,Z611,Z611⟩,(R u60 Z1401 60),Z2450,Z3644⟩,⟨Z790,(R (R Z1629 u31 31) u64 64),Z2768,Z3873⟩⟩,⟨⟨⟨Z163,(R Z3974 u114 114),Z163,Z163⟩,Z1028,(R u101 Z1940 101),(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨(R u65 Z415 65),Z4065,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1196,(R u37 Z2291 37),Z3445⟩,⟨⟨Z668,(R Z4136 u106 106),Z668,Z668⟩,(R (R Z1498 u89 89) u125 125),(R u57 Z2497 57),Z3708⟩,⟨(R u1 Z828 1),(R u101 (R u65 Z1698 65) 101),Z2810,Z3897⟩⟩,⟨⟨⟨Z267,Z3992,Z267,Z267⟩,Z1087,Z2028,Z3211⟩,⟨⟨Z496,Z4083,Z496,Z496⟩,Z1220,Z2351,Z3512⟩,⟨⟨Z705,(R (R Z4156 u114 114) u126 126),Z705,Z705⟩,Z1529,(R Z2643 u113 113),Z3780⟩,⟨(R u90 Z901 90),Z1813,Z2856,Z3920⟩⟩⟩,⟨⟨⟨⟨Z35,Z3943,Z35,Z35⟩,Z958,(R u37 (R Z1888 u5 5) 37),Z2900⟩,⟨⟨(R u71 Z322 71),Z4016,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1126,(R u44 Z2128 44),Z3319⟩,⟨⟨Z583,(R Z4105 u106 106),Z583,Z583⟩,Z1341,Z2418,Z3602⟩,⟨Z768,(R u95 Z1592 95),(R u101 Z2742 101),Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3960,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1000,(R u37 Z1910 37),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z363 71),Z4050,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u95 (R u71 Z1172 71) 95),(R u60 (R u44 Z2233 44) 60),Z3384⟩,⟨⟨Z628,Z4122,Z628,Z628⟩,Z1411,Z2465,Z3665⟩,⟨Z796,(R u95 Z1634 95),Z2773,Z3877⟩⟩,⟨⟨⟨Z182,Z3979,Z182,Z182⟩,(R Z1049 u5 5),(R u37 (R u7 Z1962 7) 37),(R u57 Z3111 57)⟩,⟨⟨Z440,Z4069,Z440,Z440⟩,Z1200,(R u101 Z2317 101),Z3469⟩,⟨⟨Z678,(R Z4141 u114 114),Z678,Z678⟩,Z1504,(R (R Z2563 u52 52) u58 58),Z3746⟩,⟨(R u65 Z849 65),Z1728,Z2821,Z3901⟩⟩,⟨⟨⟨Z288,(R Z3997 u126 126),Z288,Z288⟩,Z1098,Z2034,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨Z515,Z4087,Z515,Z515⟩,Z1224,(R (R Z2376 u106 106) u126 126),Z3524⟩,⟨⟨(R u7 Z716 7),Z4161,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u90 Z1537 90),Z2679,Z3787⟩,⟨(R Z913 u114 114),(R u44 Z1820 44),Z2863,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3947,(R u1 Z45 1),(R u1 Z45 1)⟩,Z968,(R u101 Z1892 101),Z2907⟩,⟨⟨(R u71 Z332 71),Z4037,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1132 7),(R u44 Z2179 44),Z3325⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4109,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,(R Z1363 u31 31),Z2432,Z3615⟩,⟨Z775,(R u95 Z1598 95),Z2755,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3965,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1017 u92 92),(R u101 Z1932 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u71 Z368 71),(R Z4056 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1184,(R u60 (R u44 Z2240 44) 60),Z3390⟩,⟨⟨Z635,(R Z4128 u126 126),Z635,Z635⟩,Z1447,(R Z2482 u108 108),Z3675⟩,⟨Z800,(R u95 Z1642 95),Z2795,Z3881⟩⟩,⟨⟨⟨Z186,Z3984,Z186,Z186⟩,Z1056,(R u101 (R u71 Z1988 71) 101),(R u57 Z3118 57)⟩,⟨⟨(R u90 Z469 90),(R Z4073 u114 114),(R u90 Z469 90),(R u90 Z469 90)⟩,Z1206,Z2335,Z3491⟩,⟨⟨Z689,Z4146,Z689,Z689⟩,Z1514,(R Z2615 u52 52),Z3755⟩,⟨Z871,Z1732,Z2833,Z3908⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4002,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1106,Z2053,(R u95 Z3257 95)⟩,⟨⟨Z525,(R Z4091 u114 114),Z525,Z525⟩,Z1228,Z2382,Z3545⟩,⟨(R u71 Z736 71),(R Z1550 u126 126),(R (R Z2694 u114 114) u124 124),Z3816⟩,⟨Z926,Z1851,(R (R Z2885 u52 52) u64 64),(R Z3928 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2292555 ok2292555)
