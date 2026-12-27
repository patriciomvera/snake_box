import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s1966552 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 93696104730989123407855638) (lf 132507192058031) (lf 141839281831940)) (node (lf 86321931657349) (lf 128107668906183) (lf 115457138711701987074490430) (lf 86321931657349)) (node (lf 12819095703) (lf 5973401625) (lf 3490121) (lf 12819095703)) (node (lf 1044931881915941000) (lf 1603340847951921220) (lf 1245208) (lf 1044931881915941000))) (node (node (lf 22541666230281) (lf 855787295844155546) (lf 111225898279994892218925104) (lf 22541666230281)) (node (lf 100615985504407) (lf 5436448837) (lf 3482023) (lf 100615985504407)) (node (lf 2617548835) (lf 1008925627905540248) (lf 3424599) (lf 2617548835)) (node (lf 1433647) (lf 1908841) (lf 126456051843126) (lf 1433647))) (node (node (lf 112711552966797) (lf 105015911309471) (lf 811059) (lf 112711552966797)) (node (lf 84628054252200188107194376) (lf 12396644407632368042000) (lf 3277083) (lf 84628054252200188107194376)) (node (lf 30239321546787) (lf 123709890863261) (lf 3408231) (lf 30239321546787)) (node (lf 16040583343) (lf 16175145161) (lf 126458870415456) (lf 16040583343))) (node (node (lf 11879587985) (lf 56630687899719) (lf 8523833435) (lf 11879587985)) (node (lf 103914386186389) (lf 1531274456344330260) (lf 3359031) (lf 103914386186389)) (node (lf 819750800968704162) (lf 53332690051153) (lf 3187075) (lf 819750800968704162)) (node (lf 417827) (lf 7584194637) (lf 417827) (lf 417827)))) (node (node (node (lf 10872832132) (lf 12752183462) (lf 1080995317913796782) (lf 10872832132)) (node (lf 85772108734596) (lf 128107132035209) (lf 17114579134) (lf 85772108734596)) (node (lf 53328528793625) (lf 6510288969) (lf 3342667) (lf 53328528793625)) (node (lf 1053937981860438178) (lf 1603340847951675428) (lf 94569274638376) (lf 1053937981860438178))) (node (node (lf 9740205143287027277828) (lf 499771) (lf 1085498367919587504) (lf 9740205143287027277828)) (node (lf 118209782210711) (lf 14832738501) (lf 3227913) (lf 118209782210711)) (node (lf 1351717) (lf 14967070875) (lf 3375457) (lf 1351717)) (node (lf 4228243499) (lf 62129454243913) (lf 1753174) (lf 4228243499))) (node (node (lf 1433759) (lf 140200551833775) (lf 8523800663) (lf 1433759)) (node (lf 7969714099905612644488) (lf 132506252353737) (lf 3375401) (lf 7969714099905612644488)) (node (lf 56628540137507) (lf 69825498701911) (lf 3359083) (lf 56628540137507)) (node (lf 11215841098488869093392) (lf 1925227) (lf 139654083887216) (lf 11215841098488869093392))) (node (node (lf 1543675923) (lf 14362935495) (lf 1711438235333132380) (lf 1543675923)) (node (lf 8117414155484147122316) (lf 103367511432038939215151126) (lf 3522871) (lf 8117414155484147122316)) (node (lf 22542605918217) (lf 106390194929469984315408416) (lf 3416479) (lf 22542605918217)) (node (lf 4094058533) (lf 132507057627309) (lf 4094058533) (lf 4094058533)))) (node (node (node (lf 11074084997) (lf 3825655849) (lf 1974385) (lf 11074084997)) (node (lf 30238650343447) (lf 8560262138234951729288) (lf 8657969249) (lf 30238650343447)) (node (lf 10625756950164884652048) (lf 15101272279) (lf 3375445) (lf 10625756950164884652048)) (node (lf 130304007577765) (lf 108203214782563847118798886) (lf 117659019165736) (lf 130304007577765))) (node (node (lf 110511187370117) (lf 1564735) (lf 1007735) (lf 110511187370117)) (node (lf 18143619768341) (lf 8707854109071898083468) (lf 3244303) (lf 18143619768341)) (node (lf 335909) (lf 761947) (lf 3514795) (lf 335909)) (node (lf 11879702695) (lf 7584161833) (lf 2080894) (lf 11879702695))) (node (node (lf 5435957257) (lf 1613893) (lf 7986667575) (lf 5435957257)) (node (lf 972865490711117960) (lf 712787) (lf 3178801) (lf 972865490711117960)) (node (lf 100616656707747) (lf 140202833862875) (lf 3408241) (lf 100616656707747)) (node (lf 132503030849705) (lf 16040960235) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 84672462880915) (lf 44535120453701) (lf 1711438234393477180) (lf 84672462880915)) (node (lf 6375612447) (lf 119311441649815) (lf 3547567) (lf 6375612447)) (node (lf 89464347826474012186542088) (lf 1013431976446263456) (lf 3539325) (lf 89464347826474012186542088)) (node (lf 4093943829) (lf 69826572574823) (lf 4093943829) (lf 4093943829)))) (node (node (node (lf 13221798021) (lf 94905178124558541550665770) (lf 111225898279995991999184976) (lf 13221798021)) (node (lf 47832447049751) (lf 1925325) (lf 3285391) (lf 47832447049751)) (node (lf 123705863938201) (lf 14564384921) (lf 3490133) (lf 123705863938201)) (node (lf 8707709976289488486564) (lf 130857454854342) (lf 139649252048936) (lf 8707709976289488486564))) (node (node (lf 110512261243017) (lf 69823216672799) (lf 1007715) (lf 110512261243017)) (node (lf 31337759285257) (lf 62128917192777) (lf 3211543) (lf 31337759285257)) (node (lf 95119098552483) (lf 6510321693) (lf 3457381) (lf 95119098552483)) (node (lf 12819226795) (lf 132506789404873) (lf 131954818023496) (lf 12819226795))) (node (node (lf 14026940557) (lf 565253) (lf 1007723) (lf 14026940557)) (node (lf 102814874558611) (lf 5973254165) (lf 3424565) (lf 102814874558611)) (node (lf 127005875314855) (lf 140202699579551) (lf 3359091) (lf 127005875314855)) (node (lf 132503030800529) (lf 1941613) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 204821) (lf 99135754527523827993837576) (lf 115457138711704186634747998) (lf 204821)) (node (lf 12819112095) (lf 122060220711062) (lf 3375433) (lf 12819112095)) (node (lf 1044931881915957412) (lf 811043) (lf 3441023) (lf 1044931881915957412)) (node (lf 1387141673934684180) (lf 69826438291503) (lf 1387141673934684180) (lf 1387141673934684180))))) (node (node (node (node (lf 1204357) (lf 93696104703966975552176150) (lf 140203907735727) (lf 1204357)) (node (lf 85772108734610) (lf 119310502125705) (lf 140203773386943) (lf 85772108734610)) (node (lf 14966579351) (lf 53332287348809) (lf 3195211) (lf 14966579351)) (node (lf 102816082665643) (lf 1603340847951921188) (lf 123155503644696) (lf 102816082665643))) (node (node (lf 40133852274697) (lf 103366643761306) (lf 132507192107241) (lf 40133852274697)) (node (lf 118209782161559) (lf 6241787981) (lf 3514795) (lf 118209782161559)) (node (lf 11208532131) (lf 1794139) (lf 3473751) (lf 11208532131)) (node (lf 3288719399) (lf 7584161895) (lf 131953610063926) (lf 3288719399))) (node (node (lf 148437157003280) (lf 140200551866551) (lf 679987) (lf 148437157003280)) (node (lf 119307280507029) (lf 12396716465226405969936) (lf 3178785) (lf 119307280507029)) (node (lf 56627600613411) (lf 123160135155916) (lf 3424615) (lf 56627600613411)) (node (lf 1450033) (lf 16175145129) (lf 139653010145376) (lf 1450033))) (node (node (lf 14027071633) (lf 179227241021511) (lf 8523833403) (lf 14027071633)) (node (lf 6936696433977169445004) (lf 1531274456746983444) (lf 3408183) (lf 6936696433977169445004)) (node (lf 1035923583082487970) (lf 53332690051105) (lf 3219847) (lf 1035923583082487970)) (node (lf 417811) (lf 893005) (lf 417811) (lf 417811)))) (node (node (node (lf 1089541) (lf 12752183446) (lf 1144046262788374702) (lf 1089541)) (node (lf 1237015) (lf 8560262142083443769540) (lf 8658083953) (lf 1237015)) (node (lf 53328528777241) (lf 6510288921) (lf 3178833) (lf 53328528777241)) (node (lf 1417261) (lf 1892455) (lf 100066832859176) (lf 1417261))) (node (node (lf 9740205152083120300036) (lf 499757) (lf 8892402629997261095088) (lf 9740205152083120300036)) (node (lf 819742003801809042) (lf 15906480325) (lf 3326217) (lf 819742003801809042)) (node (lf 2751766563) (lf 122060556427418) (lf 3408225) (lf 2751766563)) (node (lf 4228243495) (lf 62129454243881) (lf 1835104) (lf 4228243495))) (node (node (lf 11678236816) (lf 140200551833759) (lf 8523800631) (lf 11678236816)) (node (lf 972865490711134356) (lf 132505178546321) (lf 3408169) (lf 972865490711134356)) (node (lf 56628540203047) (lf 53332690001951) (lf 3211631) (lf 56628540203047)) (node (lf 11216124826914795126800) (lf 7449976939) (lf 11216124826914795126800) (lf 11216124826914795126800))) (node (node (lf 10134659219) (lf 15436677319) (lf 1711438235333132348) (lf 10134659219)) (node (lf 8117414157133615890572) (lf 103367511405016791359471638) (lf 3359035) (lf 8117414157133615890572)) (node (lf 89462576903014139050622984) (lf 1013431976714764496) (lf 3441021) (lf 89462576903014139050622984)) (node (lf 4094107685) (lf 130307833036972) (lf 4094107685) (lf 4094107685)))) (node (node (node (lf 10000375941) (lf 3825655833) (lf 62129856946257) (lf 10000375941)) (node (lf 47830836387863) (lf 8560262142083443753096) (lf 3195139) (lf 47830836387863)) (node (lf 88521357631641) (lf 123709622509721) (lf 3391829) (lf 88521357631641)) (node (lf 130304812884133) (lf 108203214755541699262988326) (lf 123156577386536) (lf 130304812884133))) (node (node (lf 92919001391241) (lf 69823216705591) (lf 974947) (lf 92919001391241)) (node (lf 31337759301653) (lf 1712209) (lf 3260687) (lf 31337759301653)) (node (lf 2751766533) (lf 6510321741) (lf 3375461) (lf 2751766533)) (node (lf 12819243183) (lf 7047028777) (lf 117661166649416) (lf 12819243183))) (node (node (lf 3288604689) (lf 5167980613) (lf 1908953) (lf 3288604689)) (node (lf 10404368998033204142098) (lf 745555) (lf 3309873) (lf 10404368998033204142098)) (node (lf 127004935774371) (lf 140202833862871) (lf 3441009) (lf 127004935774371)) (node (lf 97318390276241) (lf 15906726059) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 1220629) (lf 40136939708425) (lf 2089087) (lf 1220629)) (node (lf 4228112407) (lf 122060287959238) (lf 3211591) (lf 4228112407)) (node (lf 89464347826477860678582280) (lf 1013430876934635680) (lf 3359103) (lf 89464347826477860678582280)) (node (lf 1387141674337452068) (lf 62129856897071) (lf 1387141674337452068) (lf 1387141674337452068)))) (node (node (node (lf 7231862348606289805445) (lf 94905178124558541550665754) (lf 111225898279995991999184944) (lf 7231862348606289805445)) (node (lf 10256632915856673923090) (lf 1925339) (lf 3326211) (lf 10256632915856673923090)) (node (lf 123705863938193) (lf 15101272265) (lf 3539285) (lf 123705863938193)) (node (lf 8707709976289488486540) (lf 130857454854310) (lf 1409068) (lf 8707709976289488486540))) (node (node (lf 900803498022609028) (lf 11732412989545260630046) (lf 1007699) (lf 900803498022609028)) (node (lf 31338296188937) (lf 53331750363153) (lf 3408153) (lf 31338296188937)) (node (lf 95119098552453) (lf 761933) (lf 3506533) (lf 95119098552453)) (node (lf 16040452267) (lf 132506789404841) (lf 139651399532616) (lf 16040452267))) (node (node (lf 10805715081) (lf 13423386756) (lf 1007707) (lf 10805715081)) (node (lf 120409073885339) (lf 1531274456747098180) (lf 3473717) (lf 120409073885339)) (node (lf 100617059360931) (lf 1008928926708973726) (lf 3391859) (lf 100617059360931)) (node (lf 1080961229026295952) (lf 7584194667) (lf 1080961229026295952) (lf 1080961229026295952))) (node (node (lf 237589) (lf 99135754527527676485877768) (lf 115457138711704186634747966) (lf 237589)) (node (lf 10671579287) (lf 1777753) (lf 3408201) (lf 10671579287)) (node (lf 8560081976655523119240) (lf 6644342821) (lf 3506559) (lf 8560081976655523119240)) (node (lf 1387141674337337364) (lf 13503521126143666995246) (lf 1387141674337337364) (lf 1387141674337337364))))) (node (node (node (node (lf 1335429) (lf 93696104730988573316399126) (lf 140203773485287) (lf 1335429)) (node (lf 83572884127876) (lf 128106595147913) (lf 17114710238) (lf 83572884127876)) (node (lf 14966841503) (lf 53332287348761) (lf 3244363) (lf 14966841503)) (node (lf 102815948431523) (lf 1603338648525766692) (lf 139648178307096) (lf 102815948431523))) (node (node (lf 40134926016521) (lf 104466155389082) (lf 132507192107217) (lf 40134926016521)) (node (lf 100615985488019) (lf 14832771277) (lf 3547567) (lf 100615985488019)) (node (lf 11476983971) (lf 14967087323) (lf 3490135) (lf 11476983971)) (node (lf 4228259887) (lf 7047274569) (lf 1523770) (lf 4228259887))) (node (node (lf 1302673) (lf 140200551866543) (lf 13651140118577370775602) (lf 1302673)) (node (lf 119307280507017) (lf 132506252353741) (lf 3211559) (lf 119307280507017)) (node (lf 30239724216359) (lf 1826911) (lf 3457383) (lf 30239724216359)) (node (lf 62125695688745) (lf 15638012073) (lf 131956831289446) (lf 62125695688745))) (node (node (lf 14027202705) (lf 179227241136199) (lf 8255283261) (lf 14027202705)) (node (lf 8117414157133615939732) (lf 1761367) (lf 3424567) (lf 8117414157133615939732)) (node (lf 1035927981531652258) (lf 106390194929471084095537232) (lf 3375485) (lf 1035927981531652258)) (node (lf 3959873587) (lf 892973) (lf 3959873587) (lf 3959873587)))) (node (node (node (lf 2483101701) (lf 12282282134) (lf 1144046262788341934) (lf 2483101701)) (node (lf 30238247673875) (lf 7969930299079227113608) (lf 8658083937) (lf 30238247673875)) (node (lf 53328528744465) (lf 5973286937) (lf 3244369) (lf 53328528744465)) (node (lf 130303739125925) (lf 61029808365639) (lf 1376296) (lf 130303739125925))) (node (node (lf 92918464454789) (lf 499741) (lf 1085498367650955440) (lf 92918464454789)) (node (lf 963857191877664914) (lf 15906611405) (lf 3162383) (lf 963857191877664914)) (node (lf 303139) (lf 1810525) (lf 3440993) (lf 303139)) (node (lf 7449468967) (lf 57731273269289) (lf 1884262) (lf 7449468967))) (node (node (lf 2214731785) (lf 1144019321196232862) (lf 7986798679) (lf 2214731785)) (node (lf 972861642219094152) (lf 132506252353681) (lf 3457321) (lf 972861642219094152)) (node (lf 10846928735012546469922) (lf 69825498701855) (lf 3285391) (lf 10846928735012546469922)) (node (lf 97318524526761) (lf 7449960491) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 10403094675) (lf 15436792007) (lf 1711438235333001276) (lf 10403094675)) (node (lf 2214846487) (lf 122610110881991) (lf 3277119) (lf 2214846487)) (node (lf 89464347826477860678582308) (lf 1013431976714764448) (lf 3473789) (lf 89464347826477860678582308)) (node (lf 4094107669) (lf 1957999) (lf 4094107669) (lf 4094107669)))) (node (node (node (lf 11074183301) (lf 31339772715033) (lf 62129856913489) (lf 11074183301)) (node (lf 47832447000599) (lf 181426532859980) (lf 3227907) (lf 47832447000599)) (node (lf 123705863954589) (lf 14564384969) (lf 3424597) (lf 123705863954589)) (node (lf 130303739076749) (lf 128108608413863) (lf 126455112319016) (lf 130303739076749))) (node (node (lf 110511187435657) (lf 69823216705567) (lf 974931) (lf 110511187435657)) (node (lf 31338296188951) (lf 53331750395977) (lf 3293455) (lf 31338296188951)) (node (lf 368677) (lf 794717) (lf 3391845) (lf 368677)) (node (lf 16040468655) (lf 62129453998121) (lf 123158724870216) (lf 16040468655))) (node (node (lf 5436088337) (lf 598085) (lf 1900760) (lf 5436088337)) (node (lf 87421711769747) (lf 679955) (lf 3375413) (lf 87421711769747)) (node (lf 100617059377319) (lf 123710025162911) (lf 3457393) (lf 100617059377319)) (node (lf 132503030833321) (lf 16040943787) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 1677893651) (lf 44535120437257) (lf 69827243663455) (lf 1677893651)) (node (lf 6375596055) (lf 122060287959190) (lf 3227975) (lf 6375596055)) (node (lf 89464347826477860678565896) (lf 843875) (lf 3383707) (lf 89464347826477860678565896)) (node (lf 1387141674337452052) (lf 69826572574767) (lf 1387141674337452052) (lf 1387141674337452052)))) (node (node (node (lf 1122313) (lf 104466222637226) (lf 111225898279995991998988336) (lf 1122313)) (node (lf 100615582834835) (lf 15705260236) (lf 3350935) (lf 100615582834835)) (node (lf 123705863905425) (lf 15101272217) (lf 3359063) (lf 123705863905425)) (node (lf 8707709974640019669132) (lf 127558852591782) (lf 1490998) (lf 8707709974640019669132))) (node (node (lf 95118293082253) (lf 11732696719070832476190) (lf 1007667) (lf 95118293082253)) (node (lf 84628054252200188107210772) (lf 62127843385361) (lf 3490073) (lf 84628054252200188107210772)) (node (lf 94569074278532) (lf 761885) (lf 3539301) (lf 94569074278532)) (node (lf 12819226791) (lf 15638257865) (lf 126458199326806) (lf 12819226791))) (node (node (lf 11879456905) (lf 13691822212) (lf 1007675) (lf 11879456905)) (node (lf 120409073868947) (lf 1531274456747098132) (lf 3506485) (lf 120409073868947)) (node (lf 127005875298467) (lf 1144037465621479582) (lf 3252619) (lf 127005875298467)) (node (lf 450611) (lf 893035) (lf 450611) (lf 450611))) (node (node (lf 172037) (lf 99135754527527676485861384) (lf 115457138711704186634616894) (lf 172037)) (node (lf 12819095707) (lf 6510288983) (lf 3424585) (lf 12819095707)) (node (lf 1044928033423917192) (lf 7315726405) (lf 3539327) (lf 1044928033423917192)) (node (lf 1499191) (lf 140203907735787) (lf 1499191) (lf 1499191))))) (node (node (node (node (lf 1335443) (lf 105015642742935) (lf 140203773452463) (lf 1335443)) (node (lf 85771907383428) (lf 128106595131529) (lf 17114710206) (lf 85771907383428)) (node (lf 1318945) (lf 48934106505241) (lf 3260747) (lf 1318945)) (node (lf 129205167038635) (lf 1603340847549022244) (lf 1277980) (lf 129205167038635))) (node (node (lf 40134926082057) (lf 1548349) (lf 1085498367919587536) (lf 40134926082057)) (node (lf 118209782145171) (lf 15906513101) (lf 3178761) (lf 118209782145171)) (node (lf 93469629776035) (lf 14832853147) (lf 3318163) (lf 93469629776035)) (node (lf 7449485359) (lf 7047274537) (lf 1638472) (lf 7449485359))) (node (node (lf 1433745) (lf 140200551866527) (lf 8523800679) (lf 1433745)) (node (lf 720660063086346376) (lf 132505178579089) (lf 3309863) (lf 720660063086346376)) (node (lf 56628540153895) (lf 69825498701915) (lf 3506535) (lf 56628540153895)) (node (lf 62125695639569) (lf 1080992019110232232) (lf 139653412798566) (lf 62125695639569))) (node (node (lf 1204243) (lf 127008023060679) (lf 8657805373) (lf 1204243)) (node (lf 8117414157133615939724) (lf 103367511432038939215151174) (lf 3473719) (lf 8117414157133615939724)) (node (lf 1384489) (lf 106390194929471084095537184) (lf 3391869) (lf 1384489)) (node (lf 3691405331) (lf 132507057873069) (lf 3691405331) (lf 3691405331)))) (node (node (node (lf 10000343173) (lf 104465886920854) (lf 1144045712696983726) (lf 10000343173)) (node (lf 47830433718291) (lf 8560226109437932765320) (lf 70927023743073) (lf 47830433718291)) (node (lf 10625473221738958618640) (lf 53332287234073) (lf 3342673) (lf 10625473221738958618640)) (node (lf 130304812884139) (lf 108203214782563847118798918) (lf 109962437656616) (lf 130304812884139))) (node (node (lf 92919001325701) (lf 103916399599773) (lf 1085497268139327664) (lf 92919001325701)) (node (lf 1253401) (lf 14832738445) (lf 3211535) (lf 1253401)) (node (lf 3020234789) (lf 6510321755) (lf 3490145) (lf 3020234789)) (node (lf 7449600047) (lf 7584161865) (lf 1966192) (lf 7449600047))) (node (node (lf 3288473609) (lf 1144019320927797406) (lf 7986798647) (lf 3288473609)) (node (lf 972865490711134344) (lf 1008921229187940496) (lf 3522857) (lf 972865490711134344)) (node (lf 10847144907794660253730) (lf 123710025195735) (lf 3375473) (lf 10847144907794660253730)) (node (lf 132503030849709) (lf 109412288176133265261609002) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 10403111059) (lf 1646665) (lf 1711434935858593852) (lf 10403111059)) (node (lf 4228128799) (lf 122610110881943) (lf 3350935) (lf 4228128799)) (node (lf 89464347790445215167578120) (lf 1013431976714698912) (lf 3506557) (lf 89464347790445215167578120)) (node (lf 3825508373) (lf 69826572574827) (lf 3825508373) (lf 3825508373)))) (node (node (node (lf 13221666949) (lf 3825541145) (lf 62129856716849) (lf 13221666949)) (node (lf 47832446984211) (lf 1794253) (lf 3252619) (lf 47832446984211)) (node (lf 88521223381137) (lf 119311441666201) (lf 3473749) (lf 88521223381137)) (node (lf 6936768500368374268044) (lf 131407143297191) (lf 131952670539816) (lf 6936768500368374268044))) (node (node (lf 110512261177481) (lf 69823216672815) (lf 974899) (lf 110512261177481)) (node (lf 31338296188949) (lf 62128917192781) (lf 3326223) (lf 31338296188949)) (node (lf 303109) (lf 6510321693) (lf 3424613) (lf 303109)) (node (lf 11745452199) (lf 16175145191) (lf 126457259802696) (lf 11745452199))) (node (node (lf 5436219409) (lf 630853) (lf 1040507) (lf 5436219409)) (node (lf 102815008792731) (lf 5570600981) (lf 3391797) (lf 102815008792731)) (node (lf 127005338443943) (lf 140202699612375) (lf 3482023) (lf 127005338443943)) (node (lf 132503030833297) (lf 130857723322538) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 172051) (lf 99135754527527676485877828) (lf 69826438225983) (lf 172051)) (node (lf 6375858207) (lf 118761685827734) (lf 3342663) (lf 6375858207)) (node (lf 792726454291169416) (lf 876643) (lf 3408255) (lf 792726454291169416)) (node (lf 1387139474911428628) (lf 61030076833839) (lf 1387139474911428628) (lf 1387139474911428628)))) (node (node (node (lf 22541666164741) (lf 104466222637210) (lf 111225898279995991730552880) (lf 22541666164741)) (node (lf 118207768879251) (lf 1679437) (lf 3449251) (lf 118207768879251)) (node (lf 1335331) (lf 14564270233) (lf 3408215) (lf 1335331)) (node (lf 8707709976289488437388) (lf 130857387475110) (lf 109963377180726) (lf 8707709976289488437388))) (node (node (lf 95118293049477) (lf 105015911309487) (lf 811091) (lf 95118293049477)) (node (lf 84628054252196339615170568) (lf 62128917192721) (lf 3522841) (lf 84628054252196339615170568)) (node (lf 1368103) (lf 123709890977949) (lf 3359079) (lf 1368103)) (node (lf 16040452263) (lf 15638257833) (lf 139652339056726) (lf 16040452263))) (node (node (lf 14026940553) (lf 1630279) (lf 8523833451) (lf 14026940553)) (node (lf 981886983952629915) (lf 1531272257321074708) (lf 3522869) (lf 981886983952629915)) (node (lf 127005875364007) (lf 1843297) (lf 3449251) (lf 127005875364007)) (node (lf 483379) (lf 925805) (lf 483379) (lf 483379))) (node (node (lf 86321931657363) (lf 119311039013063) (lf 115457138711704186097745982) (lf 86321931657363)) (node (lf 14966579355) (lf 5973401673) (lf 3457353) (lf 14966579355)) (node (lf 1044931881915957384) (lf 7046996005) (lf 85772107743256) (lf 1044931881915957384)) (node (lf 93696104730989123407855654) (lf 140203907735783) (lf 93696104730989123407855654) (lf 93696104730989123407855654))))))
set_option maxRecDepth 524288 in
private def p1966552 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xf7c248807900ee01f40f881ed0b0200a400086330b1a0ec429a85690a3e132c0ba8171038a050c021826306960b9a20ac33505a20f7c24885650ace15ac2ba85690abe14742a885150a6e1a8c16d807900ee01f41288581063e18cc2c683b10262106c1c181c508660dd41bc85ad00020ef4249828b0ac6097c25782e70696010a0b7c33505a20ae42d382bf056e0acc1ef849105fa0fb420a84170bea14d42b4851f02de1464298856f0a76188423485a5086210e422b864f07060e042d8813104a2121c2c685ef0486160404a859c82df12441ef85350ad2132c19a86a305b601f4128816e822716ac2d78113066a0b441ef84910cbe0e841d183af076216b42d3858d0d4a18cc2c080790d46144428985190aea15a429884e10a5615bc1b2862108d20d141a485a5087a16c42448231048607242ce46a588aa18ac2c082130b3a05640bf82830739197e19a82d107be124429a85690a5615441b2841907da17d61a28349048f12142d841138b5616bc123825107be124412c825505a20bf419a82570b4e17d41d083a307620dfc2d6858d0d6e160418f85ef0d4a00e4159806504be1aec351807300f603442c381130096197c0d8839a8d77144428985190aea15a4298851d0a5615bc1b48469020e10c406786b981160baa35bc33500f21a8c28c85310ade1374310847108d21694113822d045610f42c3859b03ee074c109863d0b3917d62d3833507be070c24885350ad212ec26585510842106c15982bf07da05bc35185190a6215bc29d862108e211a42d28227045a08ac21c845b08b2161c2cd8383052a04b409881eb0a0a16342ae81d30bde1254254863d0b020004015859d011a02fa0b7c5a707be01e42c0831f0bde163409885f50ad6157c29b838306ea16b41de839b052604fc00e816e8beb0f7c238846903da116c22c85f5052a00a4282866d8aba12a22f7c31f078a00e41494535866a144c29a85670d4611c423481f10cd9091e1ef849105a20bf419a82db0a3214c42b7853b0c4211c423485a5044e08b4115843908ae161c2cd83810b620ec42c681cd03a6012c12385ee8d6b0ffc1cc46b383ea1ac62f982dc8d5f0ce423645098a120a522fac131076205d226bc30b00f20cd406085f509ad1ab615d827a81f3083410581bd01f1188611486208d5710f4220846f097e0e0a354c2d105fe095416f86a78c320e02352c31f078a00e414846a3866a0b72350c3c10d3f0c6c22a469d88760b72276c1dd09d90246048808d0bb51a6e098869983ba07da2f2c2290bc91a5e09f820c8bd309542f444d789ae144c34ac1f70c2b110c16e44cd8c2a1332349c46f0c8e0b720b9c13f02e505460a886028393025422882008237072408d80428c3f12fc1c0453988d212fe30f8538894b129425f4691895e010a347c375071d128625084cc8d1b0564104468b814e0832344c50505291a1e2fa85128d0b0e2430984ca8bd30dd41c0455986ea0b4422682df0bd214442ba85588d07028c17b436386c602f2340c255075e0e2233fc07b0cfb0cdc33b467b870a10fc16f4677861219da33cc2550c1d19de12a82e28ceb028c105467384620822338c30d004e0302283c07905bd126614a84990a0d19be020819e897b14c425e449f89b2136c24f84a10ad614e4237866d88720e0a335c0a3041919a6227814703fd199e1d3814702d919960a383ad02e1198e03c81fa8a9b15d428e44ed845607ca259c4b30a9a13b21cbc39702f507460e8804a8cc305641ce465f80c206d4025465d86ea0e0a32dc5630925196622b846a8caf077c11481f90bce11aa32ac55f0ad5194e1e8840b038206ec10e465181fe0ca41ae464f85a20ba2240c079061a07d422182de88ff1204218847e8433118c10c464d886e10f423e464b870a17640f94119823216aa324c1bf036a05fa323c56b0c8b157c28a4643887a11b231ec63d0096035c120821e8c7b060c31e464185a60cc4170463f8a060a5231ec23f043909161228247009518ee0c282228c730d2423e4637839a012a31ac243041518ce1e2862a8c6305fc09181808c5f124419a83688c5b17cc16f462b863e1152314c1d50301189e13382f68c4b115c1f2846a8c4717841c9462188ba11b230fc5570ad918760a8820c8c3717641c246198a72155c28b4617836603e607c804a8c2b128426d46138ad214d2308c18102fe048c09e460f85a20b7a306c59b03aa16ba305c55f0a6d18262b9852889931774264460780860a5425785630a05181608184888c0708241068101015914be298852e8c03159c2b4852a8bff178c2a8454f8ae6153a2a1c55f0a8513a625284e88ae715d42b945fd8a86157c2bc45fb868a11e2272c55f09c917e62bc85218abe148226fc4a509bd17de26b85f58ad212ea2f9c4a309b917c62ac8444894f010c01584ad0ac2129a2f7c0d7043d13de01e819e896f13dc24ec043093a12da2f6c12f03e517ae09881f28bd30b4422245e78b9e15aa251c4a30a3117960ef81f48bc715a42b345e18a66177e2ba853e8bbb15d427045db8002010c2498563095d125e00084970929176626d85d78aae14e22eac1dd03e9174e2b485128ba3000414a84950aba14122e7c49f09b1173616681d9085913462b484d6823712b42b084d0822b046c08a804a8b97114404a830505d50fce0a583f30721) (q (ReplayFast.packedGroup 6 0x15c42b584df0c8a159a31ec0790c8611b431e843b0d611c7e12a862c85df1224177820a8e3b0ec4098816c8e370fd41f786068e330b4403c86a28def1bdc13e46f187be09541d786ed01721bc2317c3df057217a4317852f0a75026e034809a8e2f14bc13882da8d1f0e8c22383f10d1d197e1d1865e86c708541b140ab85ee0bcc081806b01551c56136831504d51c4e16882e68c4f09dc1c785df09f10afe15f86268e2310fc1c345f780f217da367c1310d9d1c3e19783330ba1150e1d283750a8517ae0ee85ea8a87147c2918613096212d41c2827902d20e4a044c38f0a8e150c292857905ce10ec36a40838106000c044470d8ba6147a1b1c07906c61a6a30cc61905b518b603c862c8dff1bfc2424087819e033408b808683eb17cc0fa470b84521692384c1bd037e121a383c255076619dc30c83888e0b04dc0fb41d183b20742270c31109c11b5e12a8375061a113413086a90c1e144428b85df09620e3c2098276890313442e984808c5b085c09886d7088210fc31681f68e07176433146d782621b5a164c2c90525024e049808f0bb51bfe1f6838e8dab11241a4847884a711242a6857305ce1b5423c413386120b8c36c82530c0d04ae184833508da15ac30586450aca09541d986770dfe1bac16d83e307ba110c21a82d505ae1424095813300011c061ce8399037e0582343c2df0d0e02fa37fc25507661bf61c0843f05b51bee18d83728dd70b4c19886eb08d91be61688301066a11a42b5864500f20b72307c3010c1d1bb618583350dda11a237bc4b10a2d1bd618085128de70c2c15f810d0c5d1b261338399073a1b240df829b08151bc619a82b908d209f427e856a8ddf0c2c35146ed8ad6191417146eb8ad6191416d46e985aa0b7a373c0ed01ea0d9a370c68906f2125a269c15d0735072e02184d3039513c602082b087c30f6c37083e109e11a5e04586968dcb077c31e46e3847208dc34842a385460a8417144c5856e0ccc1b244c389261312231c0ef01e211f2088c4c3022108d6231834d046904ae095837905ae140a370c3db0712095c27846df86361b761de84548db70fc4223847887b70f6c1bb83828db30b4c19782dc846b08d423e4049809201140ed454f8a9e106a36bc3850a7a14ec26f84a303ee110c283467185e208322fbc6630bee19c2364c6c905ed1b5612f86d387da0e62368c4b509b51b3e1ba83a707051b3630984fa8d970824106810100d602b2364c0a906ba0bca363c1bd02c5174603b807d0ba117e623c85f905cd1b1612a838485770aec15a86b68c73112431c46c3888e0fc423d44bd87320bb6176848486c70254168830b09aa13742a684bd09460d8a360c1470d7f0dd41c9436385d20d8c16e46bd87da0e6a33dc3b304aa19ea35dc3bd07351ade1a3834d0c0d1ace010810d018105d601383b502e9196e188865a8d4b0b5416e4657862a169a31fc267077a0e6231ec07903e9189e15b8606896f099c1464265896e09922bac3d1081515a6166842e89ef08bc27b4563880a0f5a06ec0dd069e0caa2b0c2430449157e0f081e3092d090606b824104411576121821c8ab70f7c2cb455783ba08022aac1dd03fd152624b83e30d1115160cd83e7053914c60c3829c8a4f08bc31e44ef88ba195a174c45105d100062778000895713bc25540438a4e010a27ac55d09e913c62b1863e8927158c24944ad8ac212b2267c4f1099d13f62af84fc888b15a422245258a621492280c5310a0113fe2ab8554896b155c2a244b18aae13fa1e7c575079d11162ad8444879f15241e74043896a010a256c4ad0085126e25880428003126c0004271860609c2174c30105d10fce22783f283db0c5431341bb877607b20c4c1bb0311197e1f883750721196e1a9836c8973099c1cc42e985a2025417444b38002196c25c43d5867a0f5207bc47b0836071423c841b01ee071c11dc4b30475124e24980008cab00b40bb44eb8aea13aa30bc0610c2d17c6053820a8a9711040fb45038aea17c20e7c1d7039e012a1fdc18504390a5614a83fb0a06158c2a546158382012a2fdc34505e517d6054820a864b0c9424445678c2a07d2157c2ad055e066a29fc187043914de16b82da8987130c021427186ca09c4173410f8086043c261c4ad0ac2130a1eac22d00f60f5229ac45708d90326045801d019108f611e84b38966010a28ec1dd0cd1146622b847c87730ee41ff842c8a2b099c17944cd83ee13340b642d7887e0b5c1c2451385a20b72145c25f051514161f685fa8517094414544e186a60bca26cc2490496012a257c0a3019d12a62198382892b11b421d82da882f0b44175415782ae101c1cd4415886e10d435943d587aa07d2200c3ff09090f5626c865508d90d2e045834505e906261ea818883e304e40c2819682a704e40a98185024d07b60ab8401073505be0ef822903f1050e01e811701d5044e2d582fd0b5e044c19a82d10572169c15f82b705660f7c24882fd02de1054310847108d2169421e84310872115c22d84590b620a5428285030aba158c27a8495095212bc0a186a30a22144c28c85750ad214c4270851d0a7e14ac2a8853b03da0d141a58489008608c4121859d03e20e8c1d882630b1a172c319858083e30e0c20d81eb034607fa0f6c2d106ce0b9c327826301da0e8c1c880430346106a0a1c2d10b4e) (ReplayFast.packedGroup 6 0xb7a0c9c2ff04c20b441ba83a504aa0e14299853b0a9a140425182eb04f20b7c0c6c08b003a01cc0664187830e088a0bcc49108e1059609d865482a30be414082f4829b0f7c2344089811216b2081c6130ea102d60aa823f041102a60818151015205341af841108e6085c0b28595077a02d42c883150d9105961f8844702ca177c2b9874d027e123c22b86730d85059610b848f082214cc2b2855b02ca1d420a6c2170b1d02a60a880af015a059c0fe848f08ae0c2c03c833507be053423485b70aca15ac1df81590ae61914054820905ba0fb4118843508f505361f8833508ae123c1d183df040a1d6428281a3024204dc3ae814d05aa130a0a8c0af02a202b4081859e82cb07ac32c41518426085c2c54103861e123c22b86f08203122c234408987520fc4247808881770e9435f40b9800e054205bc0a705f102a60ac839a802300443a5405988761822008c0110786115417d80fb015a011c0e88059016604fc2c085ad0b5216c42d38255074a0dd4223826101520e4a059c20d02020822054c5410a8e174c292860f0166105a02cc26b03a202a42fa810505f100461e18455015a00443a580478c7a0564338826880230f0c07d80ad008e0acc0084047885e05e4216401187861154008831105f603ec056804707da10a41ec85a90b4e16b412a8261074a0dd436640478b5216c42d385ad04aa112413083a506ea189a008c3c308aa0bec07d80ad002210bc15985810b62169c2d585ad091a095419a83a5008e0da4295852d0ba613f433b80b904f9011e12a80bb016e1a4a008c0ad0786115407d8011064209ac17d83d902f210b41c782b3054e0b3c023804500be01640c0817f02520594016801507d60a6c1e9835d0686092c1038103044e16c42d385ab0b5a115c12a8335074a1022081c0eb043a16940c685b10b561234081418d8b0a160c2bf848d00f613ba0b2c63102fe06043088193031a059410580a70011059612682070446194417c4011802210a421682a7059e011c0b2401182f210bc14c8047037e004214cc40f05320b3c0b2c05f02c905e61e88425081e1d3c02380118c9200440bc456988ae123423c438f885210b41538063059d092e106875505f103ee12585af071e02b41e184550e96169c2d582fb067203ec182875b0b5a0cd412a83a506ea15a41ec8429085e0fb402f818102fe04a409f83850a6614ec2ef84a3072210d416d4569815a0f0c22a83390b5a0dd42d383a504aa0bec3008380871f092c056874b0b4e16bc1e1845506720c4407d875b0b5a16a41828569074a0dd422682610b9a0f641f685e90bc20e3a37ec243090d1bde24885aa8b3f084c2cf46938dee19da302c5250a75092e056824b0b4d1026237856b0c8a182c37e424b84aa160418683af07be092c2b586010bd21a041c081eb087211ac2378491065a0cf4056874b081216b417282690c7918062c080790a76128c30782e3065a0cd419e8408892b08ac09a81f8881316ac3a585a90b0e03ec08a865a84970ebc12a86450c16092c39e43398d6a0ffc1768268860b1814025424b83de1a02085c5d30bc61252081c587045a042c19c83690c0211c207dc15504920822016c1d3005a04ec0c040ad878a1d841e2845501f616c418a82fb06be16043a583c5015a090c1258249022616a42d2804b00f20b443ad82cb085e0f64385833508ba1a4a056c3c50912082410584870e120564081804b04da02b41ad803700060a5c14d825d08120b2c14740b5860a02d23b3c3c50ecb0c5422a40fb8bfe16041e2845505f60c543b2406f80de03ea3b2c5a9016b123405a4763863616aa3b0c69f0b5517fe3ab85aa8a0b0f7c19a841b0bfe11a225cc26709721414179475f82b20a0a3aec33503d607bc23886470d451d6e0ec81d10c0b1364302820a8077115c1ef803a88270bf419a834908ae15ac296857908d20d9420986d4816b112405a4757878a1a7a05ac34905a21d6c05b80b50eae1a8a3adc305066a0d9c294852b0a9a174c32780b30de90aae155825c8eb30f7c3a8853b0c16128c2b5873e897f0f7c25f87508eaf1c34327475582b21c523a9c403090d1d461ef837507460e0a0b2c17f0c620592102c3df08ae081232fc4470cbd0816234844704091d2e3a5859c8e9f10bc21681bf07a2103a102c3f10aca177c3a641e583ca08cc102474d86ea0e8c1c8474b842616023a4c3c50072060207dc0fb01591d1e065800f019d1d162c68743842e16023a0c58d0e3f08442ce42f1861a0ecc38f4113822616a20bec17900ba05f2141c20d05e20a0c301817d02fe000c00381d302791abe22b86ae8bf305641df839a85070a0c134408984c211241818349011210e421f85f8837306e40de81268e631cc4101473f8d3a11a239ec2df087e0e0239dc2b906c91b861bb86e08a97152c1c24739825a125a39bc1d50cdd1cd61ff8485020a121a399c669028e11041c8472783aa10a22edc3350acd00ee1d187268023004401d44bf897e19620a0c1450282176a398c169017d1cbe045825f05ed1cb61db86b48b970b442e5472b86160cd41b3460988fa18241b3454f8a9e11ea394c5770c260e02393c6c307e2153a392c31908a91c8e12a86cd87021b3413b47218786115237fc3b708a91ac625a85168cbb0d1437f464387be04c432e463d877e19822b3c0790c7a))) (q (ReplayFast.packedGroup 6 0x4f201bc4470482000c2ca80370362115201bc4470006170403c84350862123c19a83df030a1bba001c0b90482000c37f8596800702bc2248241000600dc0e1817d03830efc023417d882210d4219858f061a0ebc2ad813d836609543534037806e02e61df8454806f104412084350862164c03c848f066a1bbc2ad81848007164431e83bf02b202e413486030d76082405980030382012c0be8037027a074c0bf42a7886610dc09883b103ee136c2eb829f87be0e0a120c2170892111c21a84370b5a16a403c813105e207dc2d384dd0386128c37785aa847f0c5425642218262085c21a843700f20bc40fb85b509ba128c37741f18be607da0f3c2f10b71076e1d8838283870ef418884548367095428341b1878617120cec5e10409049e24883df024d066e1df8398832f0984173419184aa0f7c16d81858c8e11a2014c0290cda126a0bac13b0b3d0576098821102e104e61ba82610c460812093c3350a72081208fc33508d1040e108851c811b079c0468202809302cc05a804a8083019401dc22f030a0104024811f0482040c093803a824703cc05e4103839e0fa40cd403b845e01040c2811f048218c42ae8103045e04a40cb81310075040e2d681030b5d047e024822f030a010408f812302ba185c0ba81390c62067406b85fa82eb047c2c6415d83e21632091c11f045e0614020822101ae048a01dc1c3039e00ea08fc185045e047c0ba815d0442035c0e785ae82eb047c024822f030a01040ba819a82bb047c024822f030a01040ae8175033905760e18231023e04a438f862702b905d61f485ae824f08c41fd411f845e0fec118871f0c5d012611785e9030a010414e83fb044608c406b811f033a066c1eb81290386073c0d98127009210342ae871f0c5e05762e284b30b45012608f8185045e088c06b8049053d049e0c2822f0446035c02081238c62163208fc22f0082061411180d70c621634098811f045e0fec118818500ca16b4081855d0e3e12fa081c63b0205047e2f4829d07ce16ba032c11f0262189c08f822f030a01042d780650386048c0cb4065845e00142f481850082047c31385af07620f7c024859d03ba054c3a08123032e067409382ab027e06c438e84cd03b6132c039806100ba019430980eb0d020ab41a185a706360ef41494123824605d208fc1530b1901260c2811f02ba049c0c881530092163208fc185045e17a4020854502a608bc0c2815d0336047c2c641b580f20cd418584690ae215ac26f86450d2905d611785e9009206440ba83bd07360e741e88267053a0a9c1fd8185045e17a414e82af008215140e08113022a1bea0bac041025208bc2f48185009206442a2811f07b205d410e8245036a18dc094811701d601cc11f865b0b4e16ac19a8706847f09a41cf839d08a6120c1b68112836b0abc1a1829d07a212141cf835304d105d631b863b045e16c42ce85a708ae1a0429e860b09be15ac125846900e60cb419a811901d5047e0c2822f0aba047c31b866b041209a411f8575073d047e1de86530735012611780410c4e01240c2855d0252066c2d781c30272047c0da84d3073e0ef4134866b0b4e09540ba411f8aba18ec1d883df0a7e0f5c11883ed0b62106c22b85510a9e184c254404982720614020822f0336189c024829f023e16ba14fc185008208bc0cd85e9053a0fec2b18610823f189c08f822f030a04a4020819b053e17441d883df0272087430b81b303b6167402e80650c86180434082510b4e0ac425b83410225190e1ef853d0c16137c2b5824b00e603ac19683410dee11a22e8c3b107be10e422d8459070614f426f859d0ba2092a31dc48b0b6117ee15680e68817177c2b9868f0db6097c2fd434b869611f20dac1b5081518de2c084c985e2169a25bc315096d12ce33384c90a39026e259809a808308bc02083fa8c6307c40e98636820716c422b86c3020615da317c5ad097f167425f838e8077165c2cc803b0b29189e0c2822f043a088c07e80410bd2073c2a241c988ae18e20dcc59d032b07740e44041830a17a41178041007a0a74122822301fa149c12781b9038206541eb40898b5616bc2d380890b6115160cd83e90a8918460d9824e897f077425f86688c130ec41d985b88c030f7c1c441758b5e16042d3858d0e8a0ecc1ef868502e917de18c831f04d117ae01286ac8bd308bc06d863a80eb01d435245cd885a0a9c214450b866a142a2cfc03f033d161623e81af08f1160e18e84548aff174c2f1873e8a8f174c34a450b84560f9409a845d02de179c23745058306065a27ec0db043d011e023845489eb0d4c189836c89df193433444c384ce1c021c9c3a7072512fe274853c895b0f0422a439386ea113c0a3824b0da20e4a238c13f0d7903a606d80e8884b0c74390432b81b60caa150c2110bd509c619a848d08ae11b42b285730daa0bf42a682d108920d24173856b0c8a0b6c2b7852f04e218e40d7864f01e60d9c1b28055093613d413182a1095a142c1f882c2842b0854398440f892214121d4c3a90c5d064e226819287a7113c399438f8756190a187c2170bed0b3e1d486d68533122c25f403b891600ea140c3e90e6d093618587188497084434d420788b61baa0b2c1d302c908161d285e883cb112c0f241eb815e1d2a092c12502c506fe1ba82d104c20bfc12a83930d62) (q (ReplayFast.packedGroup 6 0x26e184809a818b0cbc38d40bb81b2061c14e409f8a3a0fc4272857908fd026e1d8829b04aa0ae427d855104fa107c13b802507ea0fc413240898dce0152031c05106d100e603f806280331444322852d0ae6177423e80190c9a11fc1b2824108be11840ff82b5007101561b3805506c901a6040815080c7027c0b1406186920cd40e981c8806f145c21c8036803700fc07580e300360c9c0af4039828a0a5200cc5dd0ae613ba003c5b1000e02ec0fe80b90b5a006400e803904d6169c34180610b51006631980b9003216a42d680890b4e064c09481350076166a030c261074a02bc16882ff04aa064c13c812d026e13e427d854d0ba6105c17382df01ea01a404d403b878618a200cc0a30d06033c0f3826b01f20bd4022806100c60d740c085ef052e006412e40078b56163405d800700761b742d3403b82620cd422b848d015e0ecc184812b050608b42958577021e0d141a4811d0b51001e19a8457091a02ec05780070b520d2413882fd0e1602cc09e822d00760874045864f0a9a14842948579021d022613580890d0616a202dc0a3019a032c02d80f8817716c42d5831f06320ab40e782fb0562022c05080c50b5a16a42d38089069209841e181d10c9e05fc291813f096a02ea158c31f0632073c17d85ad0b52169c13082a50a4612d4063c20d027e02ea019c033022e031a157c43908ea0e42156c5b10553073c17d858d0b5616b418c831f0b52169c1a482d104c20aa417342ab86ea095430c8384855309542a1421d841a1b1c10541b7843a0824092c1b70249043e2c2836706ca118c02ac055021d0a9e19b807b0a250a961a487128537095430985d302620e14141867b06ee0de4387428384aa184c2e985370ced073e18c81ce8483123c39d41cf8b6216ac2fb831f05f616a42d3834905a2123422b8335039e0edc0e986d30ad1074e16885770af6174c2928716839f169c0c885ae82c70364038416185960ee20afc2a90685021e159827c80cb0eec393405f86ae1212001c05f0482019402f8003077e160439281d280cb017c120815f00be1d042c685a700ca0ecc098829a80cb057c2d3808700be058c2d783ff076e0e6c059813d0e161c24032816082c7073c0e983190166058c2d5811906a60dc427a8485054a0cfc202829c82c71244141415f80be090402f81cf03a6044e1de872480bf017c08981cf063209fc0f38454824f012c26c85f482270abc0018581077e18cc023405f810e000c089805f0b020c441a9811d81460bd202fc2af010e044c00184350866058c2d785810b1a16a418e86df0b4e182412a82ff024e0f7c0af853b0d520474251807305b60344196805f06e50a16196837282c70edc0b182690d69058e1db869e8227021c0018113055e160413f816304d509fe18c868282c7028c18c866b0416092426c827f02c5044e00184350862044c2c085ab06320cd422a83b7077a16bc2d3849106120642141c3090505044e14283b702250a6e12a8433086e192a142c08700061604089822188aa18ac19c415f89b20824105815f0142012a01ac0350095021e04385b108961672043c221010d05de0178747019a185c00a81768443000c2c085b1088e11242d685a902b219aa0f3c3bf078a09aa0dec66b072a1a0a0a8c07f0011021e0e7808705360882043c1e70632001e051845505ee09ac335820b02a20a140de8163020a001c002808700950a6e18c80a30cd611541ca82f684ff001c0028035010d08862d484490b61079e1b68447089216f20e7c0030b01071615885708363007413c417d8bb20e1a0abc2c306c9049e21981b08007000c057812703ce1d12093c15702fa09ac09382fb038a090415782ef09c2090c2d5870b0731049e0ab817d04d6071409384e1055d049e0be81cf02ae10c42d585a70e42049a0bec1cf078a1d940be41cf82ae07140e7826b04fe13840e782210b1909fe0ab82aa839f05f418a84ad0739061626c8489090e0d64201804a82fb0abc0abc17d077e055c0018185062a073c19c85b0839f06140ab831506220bec2d785a70b561bdc1414185817205f6057874502ae073c0c28453062a0ce40be418588aa0edc1de817d830a05f20e7c1570006073c18a86dc839f0ab42dd4157800602bc0ab81cf03cf03ec2d841cf82ae02bc3a24157839e0efc05781c502ae074c1df8455060a1d7c31e41cf854e073c1ce4185830a079a0e7c3b707fe1ad439a8455090a09a413f831b06b60ee421382970536073c1f5439d873a1632153c003086e16fc2cc82ad026201e42dd82a703ee172426e86a1094609342e1439d830a16ba06bc48901b6035c1ad439980f20cd420a43838e12058a093c5af024e16b2156c2f10b3105f60be859685570ab4155436d8b8e11342df406f841601bc10f42b189be17b20d9c30d03650ab617882ac855f16a422685ac855b16dc22685b2855716542268590853f04d40988588850710d42188335032109062ce844f0b59074e2ce84510b51071600185b08387071413241b182620a7a0c2c079054d04f6115859a816708b42c340038896000c2ce40378bae0e02001c003088e16b2001c003015e00dc1df81590cc20e6c10480b30506185201bc2410b19000e120844b088e000c2d080b90b15000e1208447086a10cc0018595006e1c842e283df0eae11542db83a1061a) (ReplayFast.packedGroup 6 0x1ca2052c33f0655026e17f85d50be619e2028c2d10cf21444130854d0d720142023c3c30d42011a03bc2ff0cf1019e08a80e680c70cfc1a080ba80c3029406a807080ab0f7c12a846b0ad61914305873c80a3177c063402b85a20bfc0cb4025874a06fa00fc31507820a4a000c0070b0216ac03c830b00ee123419a8567044e02cc09e870b0456007c09481e9004a08c402885af026204b409b858d0c1a0a0400083d9033213f42984001866a115c246830b0dda11a42bf837b04ae15942b584bb0a56140c322802b01360b4c16a810d092600043488509035e06a41e74051800e16042d5801f091a115c03c81310b1a0f7c37c86ed0b5209543b385a6804b0c2c24683350ace07a409480b30e1604f4020822b044e01e401285af026216343068281025a04dc02883d907ba06640cf8531007e0c8c00480670a91014619a8457091a0c2c37c86ed08d215fc2d4837b04ae09542b2856b097614ac2bb85a70a061914015847b08fa0c5416982d5021a04241a282f30002124c13385090d220fdc2d6402580f20f7c19a8457091a0c2c234857f0ad614ac2bb864500c1007e00385ab00ee1604185848d066a159c059870b027a0104115822908ae01e40da802509c614ac2bb801f0b1a01442d7860d078602a4118809b07ba0f8c0318055034208dc0d7859d0daa16a410585f5014e012c016800880c701e41858335004a14ac086806309ad0156303823b00aa1b62054c3c307b2115c246847b08fa0fb41e5842b05660da408683e30d6e0fe40d685ad0aaa17e42ce4051800e16042d5807708ae12341ef81b4803f001c2c080790b560c2c03b8335004a15dc29584cb0976115c24681b50d6601441ef809b05e20f741f180a9034a06ac2c2816b02da0d1c00f837d0d120b8c2af81f08153127435b850f02ad026e246834d01de1caa028c07906160cd401284bb0d6615dc22b848d036a11ec23e863907da0f2c2d482f107c6169c35b83f90c7e16b2015c30b05c60da40608051054609d4161802b0956143a03bc58101521d1400885ae80c30c2c36c82dd087611f423d834d07ea0fbc03082bf0b4e0da4086813280c30b7437a843b0b5211f43618315068a14542d640598a4e075c27b40558a36137c34c403984ae0b8a012c4d10a8d001e00385b0803701dc0fa809a8033105c2798262800f16ac00d822704e216a418c8019000e16740578633044e09c42d4848d066a14d42b7852f0ad619142b285730bba115c2d3830904aa19fc0308587021e08bc1a282f505e6169404581e704d608cc0f2847108f5006e00c801b0612009200dc019000e16740ee833508ae1234057801b0b5209c411686330b520b441a485a704d2074c36a810f07da03b200dc019091a006c11686af0ad6191433f80248037006400d80258c66169a00dc5870032001c2ce805503ba0cd422b848d04aa018400d80390b4a1c2c11986210216081c2b2856b0aee13ac322860b08f608d410c821b00b20b6c33b83cd01a610fc01281ef09820e1c1f18498807300e40208008803700bc040813b003600ec08385af01720ea42d640618b3604f409a83e50c4a033c2b5405583ba0cd422b848d015e0bec18c831f0bee16a42d3834905a209c403081d30ad21614116823907da0154076c5290a9a140c152838d033616b2067c60b0c8a1c4416d40c58242053a012c43b004901f603e8259013e17cc171409f80fa1c1204dc0770dd102260e68504803300642d540258bba15cc1a585568033123404d85af066a115c003859d003208dc11c80af03ba1d041ea80250b520d2417e82d100aa14a42a685730a060a942b4838d0b5a0edc1294025800e16740ee84570e820f542c38019046616942c68335013e01040c5809b0b5e08dc11c82a9015e00e4004800b026202242d683b70986169c18483b304aa03e406284cb09f60d1401282f304be09dc2f582bb02820f7403b8706804b05b40b880250395031618480f90a560152044c1dd028e0e9c04484e30a82080c39786c081130e9c1ba813103ba134430980890889027e2cd813d038a11b204dc007003202bc2ce858d0e82115c0ee83d5066a08dc11c809b068e11dc09883b107be103c23481c70ad61b8c30583e081370cd422b813107620f7c23485710ad615bc26f860b0a5e092c1c482d900a9022616b824a80330aa42468335003216bc04485a906920bf416881c900c215dc2bd85a70ba6149429783c1023902261548007066a115c246858d0b3a02bc0ee874101120d141a3809b0262027c26886130bc6092c234807700fa0f8c370844505ae0bcc1d982670b4d027e271855701160bd204dc0cf0b590226246845703ba0f5419a85190afa15ec274852f0aae14742aa808b0b5a05140f685a70612022200cc33508ae123400380190b5207242bb85e3029900662c6859d0e3e027c2d681130b4e026c0628018813f03d404f40c585720ed418480f904aa138c27d852b0aee09f42ab8241098a11fc01280ed0189026e15c83b506120d241a680f904aa026c27d8277038e070a02cc0770d49006612a83090032016416d40f581ea04ac21e866882570fc41d586c301ea17f41e9411d86ca0b6c15282b3051503e6184829a81eb13942bc84e7096a051c1d582af0d85033e09881dd028e14741d3837509c6139c2688613096a092c15782d70889)))) (q (q (ReplayFast.packedGroup 6 0x160ee800304aa0c3403c82d100ee025434385110a36008c2ee84a5032a080c05e80ef03560442000c5af000a169c1e084550b5e00142d3800100e60c7c18d83150b0216a4042814d018601ac0098345002e144428d854d09be0ba42ce85e50c6a169200bc24d0b55004e06185ab049a003e288851b0bba137c01284890462090c0dc400580e6003c00280130b5e16ac1378453066a000c0a680c30cee0c6419c85110b5216b42ef811d04c20dd41d2865c802716bc002845507860edc2c685ad0e821d0c0988013032616a2002c00f00e6001412a80170b5201dc28d851709be175c00d801f0b1a0ecc098854a803f000c03985af0786007c012c5e50b49006e13785af0b020c8417887210b19005e00280138b5e055c2c0800f0b560c2412a826f0002021406182f100d616341e181c10282048409981270c6a16b424181d90b4a1c2c1d28429066a11741ec8408800b167400785ab04de000403985af00260f0c00285ad04d6005c00d85a90e4a0214041806b00da0be41ac835703a2077419a86770a36145c26f85d70baa07dc10282270e1604f409483d9044619bc298401b874a0dd40ee800f0b5601cc18182550d52026c2328558802f003c0614005801e030c2d7800f00e6004c1e1859d0b5609bc1ff801704d2017c00d835903a210a42e683d9053a0f9c2cd813d026a0014276401b880216ba00bc72d0b5d001e1e18221000d004e2ce85af0b1a005c12585ad09aa0edc2ee80c307fe0e6c09f8487046202a2007c0730b5e003c212831d0b1a004c2ce8741002e1bfc2d640178496136c2eb84a1076604c41ba83930cca09cc1c24013863a006a007c5af029a09bc000825b0b0201cc2d7808501060bc4036858d001e089c385813d00c603e405d80dd014a13f419582230b5204141a28183023a093c02385ac801f1604178858d000202140358083061a01cc2d7800f0b52026c2ce80470d9600942d6400f8b5e0954137831105ea006c17b83550b3a09ac2ea81bb09ba045402584a3059a0a14171400b875a009c17f81fb01620c3a000c5af001e005c00085ab0076169c00980150016089c09e870b016602042c082f10b1a0544140808907ce0a7406d8066801716bc0078017000216ac01d800b0b4d00ee18d80d6801700042d5800f002a01cc2d7800b0b3a006c18e83110b0216a417880770b1a145c023803b0bae16b42cd83e50409006e2d787210b1a04c417885810b06055c1db85a9032616b2005c255000600042d58017001e005400580730b5e077402c8065026a04b4098859b0b1a07541e18425002205ec2c080830baa026c240813f061a13742d484e30406006c251808b092e190417182f5065a0cec1a780f90d120f2414e40658b5e01cc00085ab00b207740fe825503f2137425180770b52019421f81b305c2160419e80ab8102161a032c07303f2136c2eb80010b56003c00a85af01aa0e1c1d083b3074a0f641f2858d0b5a166c212860d00ca0e5c05540d787820b2206ac61b03f1016618e831b062205342d3809b0b5100062d7807300b204342cd835f000604f4000850b07ca04d42d28005092a07ec0ee814d003e1672002c33509ba173c251856b0cee11bc2d3843b0c661bbc2c040018b1a0d7c06180030b5e01cc02c810d0b36005c00780050a16169406a8001003e090c04180d7022503562c68017001e01cc2ce812b0496020426e858709460352086c59b066a0f0c1e0858d053e169c1f2870680b3003c00a85af00b216740868581025e0f0c1e084c90b1904be2d7803b025716042ce858d08aa0d8c17886570b5104362d78015002e003c03980810b0e02cc08680d50a36137c150803b0b19035633f80d50b4e16a418f86330522163412f8267072616b2086c3c3078216342d3824b0be619f202cc5af002a005c001835f001e0014039803b0b1a04c400085a905a20bf4351851b09be05bc2d28059000e007c09583b7070501660418059018704342d84059848604bc02c401f800e11540618634800316bc0ab858100060bc42d3801f059600040c285b082af0c6422a83b7078209ac3414151831618340ba414f8c3e11a20a6c0110e8904be24383ff0b5a0ff424487450b1a108c0a7822702a208940c7859b025e0f640a6858082a3089c1ec87450b02163419480ff053a04e4084829f0299053e243842307b20ffc2d683fd09121d142c0858d043e0ca407f829d0272042414f813d029b1c0c36741498616176a033c33f00cd000623980008227044c2b040e9864a03a20a2c6210bce179209bc1370e7105060aa8249041d02961a880a4827711a421c81da8273012c122875282670bd438a82f8820f012c26c8407090d00e619980388163135426e854d0a02128c08382d1089a098401582eb04f60d1405882b30dea0cb41b7412b84860822091c2d305b9009609f802482130b1c0eb810882430f0c177845481df03bc091411d80ee1c3401541138312121a048c1ff0402052c0a48090821f11041c340a78746029a086c0030001042e09f865e82130fa421740f9858a0fa427840f5863a03b60018006806b00d414640e7874a0aaa067c44d019d035617e82a681a70c640de40cf874a04e200dc1e3003500962268024818f122c2094063845e018a015c44d005502ee11780ba8173000c2ab40a980061552053c6c306ea) (q (ReplayFast.packedGroup 6 0x12ec29586f30066007c05c808b0099007e03c833507be0c2c2bf852b0de6154425d84e3003e04b40ee807d028a000c077823d034a06bc04281ab083a0dfc04682b700a61bb2019c3a306ea02441f9809a802f17fc000848f00060cd41ef845708d218cc2b285710ad615b42b78581015a17742b984df0c8a182c27f852f00f20c2c0a481450d2a01a436c86f30dda00e403a80b106fe005c38d8085006611ea020c0b1008101be2c0800105ca0014126859d0c8a031c059806e815f020c05740818102161a044c0890b0d034e0708586819b12242d84047808e16c2064c2490b6102ce12185b080af122c02b4029826200a2015c3a50055010602080b2801b0034059404f85fe013a041c0830b6103161ba83a50e45030e00080250b4d030619a8178814b04642c3404388aa029402140bf8ad6182c1c740a9807e1152008c22d067a0042042c0850836068c0d280a8817704dc24d407f87ca095403c813500fe06cc221843f02fa125203fc13507ca146c28b84df0bae043c24a402b80fe14ec28085330a9a0954130819305fe0b44015807b04ee0d840734015860e0b4400a40b789220002020c0410b35017602e859a8163062c09e40a387f6166a04ac1650b3500b6016859a810b06b40d780a880271674009858c80e310840d3841880830464385800d0082022404080bb0011014e24b805280af115c2b585530af211a420c8479065a0252029c45908b61a22019c0f7083610640d28057023500be032810b0411001618580050499005600281b2802716a418c85a9014618740298009002619d40bb8045004e1a0a009c02f002600cc00a86750c2e1d22029c6330b521a2c022802704fd00ce051861d00a6002434585f100b605540228317004e00ca029c0a3005e0c64066403380b60214051803300e202dc07e832900a618d406f407f86ea0e94362401b8922006a00fc30b066a01e40da843d03e21a7200dc21706160cd403c813107be007c00d81b480c307740ae80c9040500ce04e807f0066018402540af80da0bca04ac3450566025204dc0ef0479014e194809a8043133c2528021017e0304045805302e60832052c411000102462278090800b084c0024055875e015200fc3df003d026e1af835c812b0dac2d5408f86e616aa044c33f0b55021618985aa81070d4c2d54081868216aa03dc31d0b5501b618885aa80d700f422a40598ae60c54205803d00b1013e130844d082e18141024029828e08440ee80030406040c079866702ba0694027802880d30d342318366804b0cd424883af04aa0f7c012843b087e053a033c38b036d019634685ac80c7034c2d6405f8716049202ec1530b59016625c85ac80a318f42d6404d83da16b2023c4050b5901160ac85ac80870e2c1e3403f877e16b201ec3bd0b5900ee1cf85ac806f0e2c1364027871609aa012c2550612124419a8191006e0b6a011c3310245007e2b7853b0275006e251869c8033056c10440178936181c09b83da80270c5c25740118d56127c03d81f8801f0f7c1d78380801b1c2c09e804100d208bc02080eb01ca00fc06c800880170ebc0004007811e0062002c09500f2077400185110a3617742a684df094a0654101841703ee02fc05e80ef03560854006804d094e010c13084c702d20312000c5af00020f0c22a82fb000a007c18c83110b4e16042d5807904aa0cd406186770672145c2d684b10bae0e941ba8205070a0f641f280230c1a007400540058b5e00041e1845505f616a400785a704d2000c0038581000a18f42d6807900a1001e001800f0b4e16bc00083c308aa0bec18e80070b5616b41688261066a09541d282db01ce145c01184b1036100162d4859d001e169c2d780010786115405781eb064201e41af8059045a0012007c5af00020f0c22a82fb0d4218ac2c080110b56000c0618079049a144428d800f0a9a137c1a285e50c9e0ba42d2808b0c6a1672000c025002616b42c685af0b4e000400b81310b520bc40c985808003169c22982fb002616b42c685af00021d040a6858302ae16ac2d482d10262006a012c0130b5a16342d783c10c56053400040138b1a16bc1db8455004e0c6c31585ab018616040128012804f0edc2d3833905e203d42c0401786ea09542c683b300060bc40988581070a055c18c853d0b3a1d040a38016804b03ec3a24023825204d43068180803f08fc2d7401783ba137c27484cf0d32080c0c6817080270bc42d785a70782115400983150ba609342d4401386be030c00085ad0a3e004c2ce84550b5e0ffc396825f0b960bb42d4401386be16bc06183ff0dfa169438586e509ba128c2d780c307fe01e400180af08aa0bec39a8485020e0d1400985a906420b44173860f02c20b2c12f825100ba0a3a009c3ff0979000609880008017021c217400188aa00042d38013002e007c18e858100f2002a00fc4550002169c00b82fb0b560b4400dc33501cd004e00085a708aa004c00bc5a90632005a009c5a708aa004c18e801785e21602009c455002e0b94190400188aa00042d7831f06360c5406185810b5616a403c801b044e1c2c059813d0026093402281d7007a0b2c007835b01d2120c216401b8b0216a42d5866309ba128c126401781da00042d782270e1602cc09e8013022e050c084803d0686036c0714013848a04e424480ff043d) (ReplayFast.packedGroup 4 0x175c367806a801700142c681310002000c21e844103be07740ed85a50b3a14cc005848b00b1001e002858d0002006c10b82f100f204c41d88003060218b412c8257000e092c0fb81fb0b3a11040f0855f03b61434299853d0a76182c2a684a50042128c2a982c10dea119c0388093093602f4078864e800f0c04178807902620ec400184d509ba136c2a684a30bae008c36781db07c2001c370400b810602cc0664005800a169c0008025000a169c12a8013002a01b401383750016000c00080af07e20f7c007860b00ad005600980050b4e000401f802500da1152009c013000a169c00085a9002a160401283df00f602a417f802b04c2013c06780c5012e02640a582bd0175004e00285a702ce00042ce80170b02004c172826907be01440278697019d005e00285a7000201e400b85a904d20b3c0284017800a169c0008017005a08c4186807904aa01fc1ef84570916029c02a80450e160124345805d003d00b600b80050b4e00041ef8065033a00ba00bc0050b4e00040128016803f0254004401780da020c22a81e705e500161e285ff002e02dc002859d0c6616040568149044e1c2c058806f016602d405185a90be217d4025802d0011001631981dd00020f7c2ff8335016e005c2c080ad00f20c2c00281450afe01f42d484e30a82))) (q (ReplayFast.packedGroup 3 0x1cc0b785a50166019c10480d300be0892004c05b01a2032c01b8289050e027405080350012032400c400f806202ac068400d8b3a1c7c0ee809f0051002e0028003000e160403d80428007001c2c080050b1a00041d883df02620044052807b08aa00f42d382550d0214ec28084a30006018c2d482d105fe01dc16d8073065a0344047801d010d000e2ce871f03ba0ec41ef81310022029400185a70d0214cc29e860b0bba137c267856b049607cc039800d00c20cb40408089027e0a7400584570201002e02382470076020c134400780020f7c002858d05e2169c10b80790262000400d8763000e16a400581f709b6) (q (ReplayFast.packedGroup 2 0x24003800f04de000c002858d00020ec4299853d0c16177426f84cf0ad6003411380b707be047c005870a80130024007c0c30005002e22b80b300cd002601e80070c561602001c0070b0201ec002858d026200041d883df00220294001838f0a6614f42ee84df099e002c137800d08aa003c02082990012) (ReplayFast.packedGroup 0 0x48007000600142c6800107be02fc0604007800a16340008009071e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1966552 : (runProg 5 (evenMask 217) (s1966552,get4 s1966552 0) p1966552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h32 h42 h50 h60 h92 h96 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3909 u32 32) u96 96)
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have u124 := (R (R (R Z4076 u32 32) u60 60) u96 96)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u26 := (R (R (R Z4019 u32 32) u90 90) u96 96)
  have u62 := (R (R (R Z4077 u32 32) u96 96) u126 126)
  have good : Claims4 f s1966552 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1364,Z2839,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z477,Z1852,Z3236,Z477⟩,⟨(R u71 Z748 71),(R u42 Z2227 42),Z3658,(R u71 Z748 71)⟩,⟨(R Z1022 u92 92),(R (R u50 Z2562 50) u58 58),(R (R Z3945 u32 32) u96 96),(R Z1022 u92 92)⟩⟩,⟨⟨Z158,(R Z1497 u125 125),Z2885,Z158⟩,⟨Z525,(R u37 Z1906 37),Z3335,Z525⟩,⟨(R u1 Z814 1),(R Z2271 u106 106),Z3719,(R u1 Z814 1)⟩,⟨Z1129,Z2647,Z4045,Z1129⟩⟩,⟨⟨Z293,Z1591,(R u57 Z2927 57),Z293⟩,⟨Z572,(R Z2033 u39 39),Z3446,Z572⟩,⟨Z919,Z2370,Z3786,Z919⟩,⟨(R u71 Z1175 71),(R u124 Z2690 124),Z4148,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1773,(R u57 Z3117 57),(R u71 Z368 71)⟩,⟨Z684,(R (R u42 Z2142 42) u58 58),Z3572,Z684⟩,⟨(R Z964 u67 67),Z2437,Z3866,(R Z964 u67 67)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R u50 Z2765 50),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2855 u103 103),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R Z492 u90 90) u106 106),Z1863,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R Z492 u90 90) u106 106)⟩,⟨Z765,(R u42 Z2234 42),Z3670,Z765⟩,⟨(R Z1072 u69 69),(R (R u50 Z2567 50) u58 58),Z3980,(R Z1072 u69 69)⟩⟩,⟨⟨(R Z163 u3 3),(R u62 (R u26 Z1507 26) 62),(R Z2907 u128 128),(R Z163 u3 3)⟩,⟨Z538,(R u101 Z1936 101),Z3353,Z538⟩,⟨Z864,(R u101 Z2317 101),Z3758,Z864⟩,⟨(R u7 Z1143 7),Z2653,(R (R Z4071 u32 32) u96 96),(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z330 71),Z1597,(R u57 Z3011 57),(R u71 Z330 71)⟩,⟨Z594,Z2054,Z3508,Z594⟩,⟨Z932,Z2388,Z3801,Z932⟩,⟨(R Z1203 u32 32),Z2700,Z4164,(R Z1203 u32 32)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u62 (R Z3179 u58 58) 62),(R u1 Z389 1)⟩,⟨Z703,Z2193,Z3579,Z703⟩,⟨Z973,Z2461,Z3875,Z973⟩,⟨(R u26 Z1293 26),Z2795,(R u26 Z1293 26),(R u26 Z1293 26)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u26 Z1396 26),Z2859,(R u65 Z64 65)⟩,⟨Z499,Z1868,(R u62 Z3278 62),Z499⟩,⟨(R Z782 u32 32),(R u124 Z2255 124),Z3707,(R Z782 u32 32)⟩,⟨Z1115,Z2616,Z3991,Z1115⟩⟩,⟨⟨Z182,Z1553,(R u57 Z2919 57),Z182⟩,⟨Z547,Z1957,Z3385,Z547⟩,⟨(R u50 (R u26 Z879 26) 50),(R u62 (R u42 Z2335 42) 62),Z3763,(R u50 (R u26 Z879 26) 50)⟩,⟨(R u71 Z1161 71),(R u50 Z2660 50),(R (R Z4078 u32 32) u96 96),(R u71 Z1161 71)⟩⟩,⟨⟨(R u7 Z341 7),Z1712,(R u57 Z3015 57),(R u7 Z341 7)⟩,⟨(R Z598 u92 92),(R u57 (R u42 Z2067 42) 57),Z3545,(R Z598 u92 92)⟩,⟨Z945,Z2411,Z3827,Z945⟩,⟨Z1215,(R u101 Z2729 101),Z1215,Z1215⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1819,(R u62 (R Z3184 u58 58) 62),(R (R Z436 u89 89) u105 105)⟩,⟨(R u7 Z714 7),Z2205,Z3620,(R u7 Z714 7)⟩,⟨Z994,(R Z2486 u128 128),Z3879,Z994⟩,⟨(R u26 Z1305 26),Z2811,(R u26 Z1305 26),(R u26 Z1305 26)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1469,Z2880,(R u65 Z71 65)⟩,⟨Z512,(R u101 Z1892 101),Z3324,Z512⟩,⟨Z797,(R u124 Z2259 124),Z3713,Z797⟩,⟨Z1124,(R (R Z2641 u113 113) u123 123),Z3998,Z1124⟩⟩,⟨⟨Z187,Z1572,(R u57 Z2923 57),Z187⟩,⟨Z560,Z2028,Z3424,Z560⟩,⟨Z891,(R u62 Z2345 62),Z3780,Z891⟩,⟨(R u71 Z1169 71),Z2679,Z4110,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z364 71),(R u50 (R u42 Z1732 42) 50),(R u62 (R u57 Z3110 57) 62),(R u71 Z364 71)⟩,⟨Z631,(R u42 Z2132 42),Z3566,Z631⟩,⟨Z952,Z2427,Z3833,Z952⟩,⟨Z1227,Z2753,Z1227,Z1227⟩⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z1842,Z3232,(R u42 (R u26 Z456 26) 42)⟩,⟨(R u71 Z739 71),(R (R Z2222 u105 105) u123 123),Z3652,(R u71 Z739 71)⟩,⟨(R Z1018 u92 92),(R u57 (R u50 Z2497 50) 57),Z3883,(R Z1018 u92 92)⟩,⟨(R (R u26 Z1313 26) u58 58),Z2824,(R (R u26 Z1313 26) u58 58),(R (R u26 Z1313 26) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1365,Z2841,(R u65 Z21 65)⟩,⟨(R (R Z489 u90 90) u106 106),Z1853,Z3257,(R (R Z489 u90 90) u106 106)⟩,⟨(R u71 Z749 71),Z2228,Z3663,(R u71 Z749 71)⟩,⟨Z1051,(R (R u50 Z2563 50) u58 58),Z3953,Z1051⟩⟩,⟨⟨Z159,(R (R Z1498 u89 89) u125 125),Z2886,Z159⟩,⟨Z529,(R u37 Z1907 37),Z3337,Z529⟩,⟨(R u65 Z840 65),Z2276,Z3721,(R u65 Z840 65)⟩,⟨(R u7 Z1135 7),(R u50 Z2648 50),Z4046,(R u7 Z1135 7)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1592,(R u57 Z2928 57),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z576,(R Z2034 u39 39),Z3469,Z576⟩,⟨Z921,(R (R Z2376 u106 106) u126 126),Z3787,Z921⟩,⟨Z1182,(R u124 Z2691 124),Z4152,Z1182⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z3118 57),(R u71 Z369 71)⟩,⟨Z699,(R (R u42 Z2143 42) u58 58),Z3574,Z699⟩,⟨(R Z966 u67 67),Z2439,Z3868,(R Z966 u67 67)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R u62 (R u50 Z2770 50) 62),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2856 u103 103),Z35⟩,⟨Z493,Z1865,(R u62 Z3266 62),Z493⟩,⟨Z771,(R u42 Z2236 42),Z3689,Z771⟩,⟨Z1076,Z2594,Z3982,Z1076⟩⟩,⟨⟨(R Z164 u3 3),(R u62 (R u26 Z1518 26) 62),Z2908,(R Z164 u3 3)⟩,⟨(R Z540 u67 67),(R u101 Z1937 101),Z3359,(R Z540 u67 67)⟩,⟨(R u50 Z868 50),(R (R Z2325 u105 105) u125 125),Z3759,(R u50 Z868 50)⟩,⟨(R u7 Z1146 7),Z2654,(R (R Z4072 u32 32) u96 96),(R u7 Z1146 7)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1598,(R u57 Z3012 57),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z595 u92 92),Z2056,Z3509,(R Z595 u92 92)⟩,⟨Z935,Z2389,Z3820,Z935⟩,⟨(R Z1206 u32 32),(R u37 Z2703 37),(R Z1206 u32 32),(R Z1206 u32 32)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u62 (R Z3180 u58 58) 62),(R u65 Z415 65)⟩,⟨Z704,Z2194,Z3589,Z704⟩,⟨Z991,(R Z2482 u128 128),Z3876,Z991⟩,⟨(R u26 Z1299 26),(R (R Z2804 u114 114) u126 126),(R u26 Z1299 26),(R u26 Z1299 26)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u26 Z1397 26),Z2862,(R u65 Z66 65)⟩,⟨Z500,Z1870,Z3319,Z500⟩,⟨Z785,Z2256,Z3708,Z785⟩,⟨Z1120,Z2618,Z3992,Z1120⟩⟩,⟨⟨Z184,Z1566,(R u57 Z2920 57),Z184⟩,⟨Z549,Z2011,Z3386,Z549⟩,⟨(R u50 Z880 50),(R u42 Z2340 42),Z3775,(R u50 Z880 50)⟩,⟨(R u71 Z1163 71),(R u50 Z2663 50),Z4106,(R u71 Z1163 71)⟩⟩,⟨⟨(R u7 Z342 7),(R u42 Z1723 42),(R u124 (R u122 Z3092 122) 124),(R u7 Z342 7)⟩,⟨(R Z621 u5 5),(R u57 (R u42 Z2070 42) 57),Z3550,(R Z621 u5 5)⟩,⟨Z947,Z2414,Z3828,Z947⟩,⟨Z1220,(R u101 Z2736 101),Z1220,Z1220⟩⟩,⟨⟨Z440,Z1822,Z3211,Z440⟩,⟨(R u7 Z722 7),(R (R Z2217 u105 105) u123 123),Z3644,(R u7 Z722 7)⟩,⟨Z995,(R Z2487 u128 128),Z3880,Z995⟩,⟨(R (R u26 Z1310 26) u58 58),Z2813,(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩⟩⟩,⟨⟨⟨Z87,Z1470,Z2881,Z87⟩,⟨(R Z514 u3 3),(R u101 Z1901 101),Z3327,(R Z514 u3 3)⟩,⟨Z799,(R u124 Z2266 124),Z3715,Z799⟩,⟨Z1126,(R (R Z2642 u113 113) u123 123),(R (R Z4002 u32 32) u96 96),Z1126⟩⟩,⟨⟨(R Z189 u67 67),(R Z1574 u32 32),(R u57 Z2924 57),(R Z189 u67 67)⟩,⟨Z563,Z2029,Z3433,Z563⟩,⟨Z902,(R u62 (R u42 Z2346 42) 62),Z3782,Z902⟩,⟨(R u71 Z1171 71),Z2680,Z4113,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z1762 u97 97) u106 106) u114 114),(R u62 (R u57 Z3111 57) 62),(R u71 Z365 71)⟩,⟨Z635,(R (R u42 Z2138 42) u58 58),Z3568,Z635⟩,⟨Z954,(R Z2430 u103 103),Z3835,Z954⟩,⟨(R Z1233 u96 96),(R u50 Z2754 50),(R Z1233 u96 96),(R Z1233 u96 96)⟩⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z1843,Z3233,(R u42 (R u26 Z459 26) 42)⟩,⟨(R u71 Z742 71),Z2223,Z3653,(R u71 Z742 71)⟩,⟨Z1019,(R u50 Z2551 50),Z3885,Z1019⟩,⟨(R (R u26 Z1314 26) u58 58),(R Z2829 u39 39),(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1367,Z2843,(R u65 Z22 65)⟩,⟨(R (R Z490 u90 90) u106 106),Z1854,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R Z490 u90 90) u106 106)⟩,⟨(R u71 Z751 71),Z2230,Z3665,(R u71 Z751 71)⟩,⟨Z1054,(R (R u50 Z2565 50) u58 58),Z3959,Z1054⟩⟩,⟨⟨Z160,(R (R Z1499 u89 89) u125 125),Z2888,Z160⟩,⟨Z531,(R u101 Z1933 101),Z3339,Z531⟩,⟨(R u65 Z849 65),(R u101 Z2304 101),Z3722,(R u65 Z849 65)⟩,⟨(R u7 Z1137 7),(R u50 Z2650 50),(R (R Z4050 u32 32) u96 96),(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1594,(R (R u57 Z2929 57) u58 58),(R u71 Z320 71)⟩,⟨Z581,Z2051,Z3500,Z581⟩,⟨Z922,Z2382,Z3789,Z922⟩,⟨Z1189,(R u124 Z2693 124),Z4158,Z1189⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u62 Z3167 62),(R u71 Z370 71)⟩,⟨Z701,Z2170,Z3575,Z701⟩,⟨(R Z969 u67 67),Z2456,Z3873,(R Z969 u67 67)⟩,⟨(R u57 Z1248 57),(R u62 (R u50 Z2771 50) 62),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2857 u103 103),(R u1 Z38 1)⟩,⟨Z496,Z1866,(R u62 Z3267 62),Z496⟩,⟨Z776,(R u42 Z2238 42),Z3691,Z776⟩,⟨Z1109,Z2606,(R (R Z3984 u32 32) u96 96),Z1109⟩⟩,⟨⟨Z179,(R u62 (R u26 Z1519 26) 62),(R Z2910 u128 128),Z179⟩,⟨(R Z541 u67 67),(R u101 Z1939 101),Z3382,(R Z541 u67 67)⟩,⟨(R u50 (R u26 Z873 26) 50),Z2329,Z3760,(R u50 (R u26 Z873 26) 50)⟩,⟨(R u7 Z1148 7),Z2657,(R (R Z4074 u32 32) u96 96),(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1603 u96 96),(R u57 Z3013 57),(R u7 Z339 7)⟩,⟨(R Z596 u92 92),Z2057,Z3512,(R Z596 u92 92)⟩,⟨(R Z938 u3 3),Z2392,Z3823,(R Z938 u3 3)⟩,⟨Z1209,(R u37 Z2716 37),Z1209,Z1209⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u62 (R Z3181 u58 58) 62),(R u65 Z418 65)⟩,⟨(R u7 Z710 7),Z2201,Z3610,(R u7 Z710 7)⟩,⟨Z992,(R Z2484 u128 128),Z3877,Z992⟩,⟨(R u26 Z1300 26),Z2806,(R u26 Z1300 26),(R u26 Z1300 26)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1402,Z2865,(R u65 Z69 65)⟩,⟨Z503,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3321,Z503⟩,⟨Z788,(R u124 Z2257 124),Z3710,Z788⟩,⟨Z1121,Z2630,Z3994,Z1121⟩⟩,⟨⟨Z185,Z1569,(R u57 Z2921 57),Z185⟩,⟨Z552,Z2022,Z3388,Z552⟩,⟨(R u50 (R u26 Z882 26) 50),(R u62 (R u42 Z2341 42) 62),Z3776,(R u50 (R u26 Z882 26) 50)⟩,⟨(R u71 Z1165 71),Z2666,Z4107,(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z343 7),(R u50 (R u42 Z1726 42) 50),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),(R u7 Z343 7)⟩,⟨Z626,(R u57 (R u42 Z2074 42) 57),Z3563,Z626⟩,⟨Z948,Z2415,Z3829,Z948⟩,⟨Z1221,(R u101 Z2742 101),Z1221,Z1221⟩⟩,⟨⟨(R u42 Z444 42),Z1831,Z3225,(R u42 Z444 42)⟩,⟨(R u7 Z723 7),(R (R Z2219 u105 105) u123 123),Z3645,(R u7 Z723 7)⟩,⟨Z996,(R u57 (R u50 Z2490 50) 57),Z3881,Z996⟩,⟨(R (R u26 Z1311 26) u58 58),Z2815,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z1495 u89 89) u125 125),Z2883,Z141⟩,⟨Z522,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3328,Z522⟩,⟨Z802,(R u124 Z2268 124),Z3716,Z802⟩,⟨Z1127,(R (R Z2644 u113 113) u123 123),(R (R Z4035 u32 32) u96 96),Z1127⟩⟩,⟨⟨Z287,(R Z1577 u32 32),(R u57 Z2925 57),Z287⟩,⟨Z569,Z2030,Z3437,Z569⟩,⟨(R (R Z915 u90 90) u114 114),(R u62 (R u42 Z2348 42) 62),Z3783,(R (R Z915 u90 90) u114 114)⟩,⟨(R u71 Z1172 71),(R u124 Z2681 124),Z4142,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1763 u97 97) u106 106) u114 114),(R u62 (R u57 Z3112 57) 62),(R u71 Z366 71)⟩,⟨Z644,(R (R u42 Z2140 42) u58 58),Z3569,Z644⟩,⟨Z958,(R Z2432 u103 103),Z3854,Z958⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u62 (R u50 Z2758 50) 62),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R u42 (R u26 Z460 26) 42),Z1844,Z3234,(R u42 (R u26 Z460 26) 42)⟩,⟨(R u71 Z745 71),(R u42 Z2224 42),Z3654,(R u71 Z745 71)⟩,⟨(R Z1020 u92 92),(R u50 Z2553 50),Z3886,(R Z1020 u92 92)⟩,⟨Z1341,Z2834,Z1341,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1384,Z2850,(R u65 Z31 65)⟩,⟨(R (R Z491 u90 90) u106 106),Z1860,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z491 u90 90) u106 106)⟩,⟨Z758,Z2232,Z3666,Z758⟩,⟨Z1058,(R (R u50 Z2566 50) u58 58),(R (R Z3965 u32 32) u96 96),Z1058⟩⟩,⟨⟨Z161,Z1500,(R Z2906 u128 128),Z161⟩,⟨Z535,(R u101 Z1934 101),Z3351,Z535⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z2311 101),Z3756,(R (R Z859 u89 89) u113 113)⟩,⟨(R u7 Z1139 7),(R u50 Z2651 50),(R (R Z4067 u32 32) u96 96),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z321 71),Z1595,(R u57 Z3010 57),(R u71 Z321 71)⟩,⟨(R Z593 u92 92),Z2053,Z3505,(R Z593 u92 92)⟩,⟨Z926,Z2385,Z3791,Z926⟩,⟨Z1201,(R Z2696 u114 114),Z4161,Z1201⟩⟩,⟨⟨Z387,Z1799,(R u62 Z3174 62),Z387⟩,⟨Z702,Z2191,Z3577,Z702⟩,⟨Z970,Z2458,Z3874,Z970⟩,⟨(R u57 Z1251 57),Z2783,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1393 u89 89) u123 123),(R Z2858 u103 103),(R u65 Z63 65)⟩,⟨Z497,Z1867,Z3272,Z497⟩,⟨(R Z779 u32 32),Z2241,Z3696,(R Z779 u32 32)⟩,⟨Z1111,Z2615,Z3987,Z1111⟩⟩,⟨⟨Z181,Z1534,(R Z2911 u128 128),Z181⟩,⟨Z546,(R u101 Z1940 101),Z3384,Z546⟩,⟨(R u26 Z875 26),(R u42 Z2330 42),Z3762,(R u26 Z875 26)⟩,⟨(R u7 Z1149 7),(R u50 Z2659 50),(R (R Z4075 u32 32) u96 96),(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z340 7),(R Z1604 u96 96),(R u57 Z3014 57),(R u7 Z340 7)⟩,⟨(R Z597 u92 92),(R Z2059 u103 103),Z3515,(R Z597 u92 92)⟩,⟨(R Z940 u3 3),Z2409,Z3826,(R Z940 u3 3)⟩,⟨Z1212,Z2722,Z1212,Z1212⟩⟩,⟨⟨(R u65 Z424 65),Z1818,(R u62 (R Z3183 u58 58) 62),(R u65 Z424 65)⟩,⟨(R u7 Z713 7),Z2203,Z3613,(R u7 Z713 7)⟩,⟨Z993,(R Z2485 u128 128),Z3878,Z993⟩,⟨(R u26 Z1302 26),Z2808,(R u26 Z1302 26),(R u26 Z1302 26)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u26 Z1408 26),Z2869,(R u65 Z70 65)⟩,⟨Z509,(R u101 Z1891 101),Z3322,Z509⟩,⟨Z795,Z2258,Z3712,Z795⟩,⟨Z1123,Z2639,Z3995,Z1123⟩⟩,⟨⟨Z186,Z1571,(R u57 Z2922 57),Z186⟩,⟨Z558,Z2025,Z3390,Z558⟩,⟨(R u50 (R u26 Z884 26) 50),(R u42 Z2342 42),Z3778,(R u50 (R u26 Z884 26) 50)⟩,⟨(R u71 Z1167 71),(R u124 Z2678 124),Z4109,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z344 7),(R u50 (R u42 Z1729 42) 50),(R u62 (R u57 Z3106 57) 62),(R u7 Z344 7)⟩,⟨Z628,(R u42 Z2126 42),Z3564,Z628⟩,⟨Z950,Z2420,Z3830,Z950⟩,⟨Z1224,(R (R Z2748 u113 113) u125 125),Z1224,Z1224⟩⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z1839,Z3231,(R u42 (R u26 Z450 26) 42)⟩,⟨(R u7 Z725 7),(R (R Z2220 u105 105) u123 123),Z3651,(R u7 Z725 7)⟩,⟨(R Z1017 u92 92),(R u57 (R u50 Z2493 50) 57),Z3882,(R Z1017 u92 92)⟩,⟨(R (R u26 Z1312 26) u58 58),Z2819,(R (R u26 Z1312 26) u58 58),(R (R u26 Z1312 26) u58 58)⟩⟩⟩,⟨⟨⟨Z155,(R (R Z1496 u89 89) u125 125),Z2884,Z155⟩,⟨Z523,Z1905,Z3333,Z523⟩,⟨Z811,(R u124 Z2269 124),Z3718,Z811⟩,⟨Z1128,(R (R Z2646 u113 113) u123 123),Z4038,Z1128⟩⟩,⟨⟨Z290,Z1590,(R u57 Z2926 57),Z290⟩,⟨Z570,Z2031,Z3439,Z570⟩,⟨Z917,Z2359,Z3784,Z917⟩,⟨(R u71 Z1174 71),(R u124 Z2682 124),Z4146,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z367 71),Z1765,(R u57 Z3116 57),(R u71 Z367 71)⟩,⟨(R Z649 u69 69),(R (R u42 Z2141 42) u58 58),Z3570,(R Z649 u69 69)⟩,⟨Z961,Z2435,Z3861,Z961⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u62 (R u50 Z2764 50) 62),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨Z467,Z1849,Z3235,Z467⟩,⟨(R u71 Z746 71),(R u42 Z2225 42),Z3656,(R u71 Z746 71)⟩,⟨(R Z1021 u92 92),(R u50 Z2557 50),Z3939,(R Z1021 u92 92)⟩,⟨Z1363,Z2837,Z1363,Z1363⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1966552 ok1966552)
