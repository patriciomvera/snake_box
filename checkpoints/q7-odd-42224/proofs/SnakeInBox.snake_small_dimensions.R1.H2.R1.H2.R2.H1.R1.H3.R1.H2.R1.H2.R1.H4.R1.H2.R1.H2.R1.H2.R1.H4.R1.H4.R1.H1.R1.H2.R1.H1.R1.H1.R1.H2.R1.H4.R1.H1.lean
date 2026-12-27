import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16644882534) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1044931881915957384) (lf 53332555816989) (lf 115457138711704186634747998)) (node (lf 3288473613) (lf 3959873587) (lf 55531981545509) (lf 3457315)) (node (lf 1269787) (lf 106115691405495) (lf 68726792478821) (lf 3277151)) (node (lf 55528357404707) (lf 15906480325) (lf 974899) (lf 116558433779736))) (node (node (lf 4630683653) (lf 1417261) (lf 139103322218709) (lf 3162371)) (node (lf 10403111059) (lf 11363446580124630417428) (lf 1892455) (lf 3178801)) (node (lf 2214846487) (lf 1614019) (lf 132507057823949) (lf 3178857)) (node (lf 99517413531813) (lf 62128917192721) (lf 1859763) (lf 16644407340))) (node (node (lf 581639) (lf 91277957943850287122169894) (lf 122610245099679) (lf 3211529)) (node (lf 29139004465157) (lf 1107986125593821334) (lf 62129454227497) (lf 3350935)) (node (lf 14966579351) (lf 125908377247941) (lf 110621361574202983892762670) (lf 3449251)) (node (lf 56628540137507) (lf 14430134419) (lf 16577650871) (lf 1753280))) (node (node (lf 6198790635083801870468) (lf 106114751783081) (lf 1859683) (lf 3326231)) (node (lf 30238650343447) (lf 12953493661) (lf 15638241449) (lf 3178833)) (node (lf 123708011454609) (lf 12175328519692063703106) (lf 62129722499121) (lf 12080701492)) (node (lf 57727649128487) (lf 1761433) (lf 17114816747) (lf 131955623329876)))) (node (node (node (node (lf 1597573) (lf 17047683198) (lf 1597573) (lf 1597573)) (lf 32438747504683) (lf 53332555767885) (lf 115457138711701987074490430)) (node (lf 5436088337) (lf 3959840787) (lf 59930162274341) (lf 3408169)) (node (lf 50029859659795) (lf 140200686117047) (lf 62129722662989) (lf 3408225)) (node (lf 55528357437477) (lf 15906480269) (lf 811091) (lf 16644243480))) (node (node (lf 10000343173) (lf 11068532859376786243596) (lf 139103053652125) (lf 3252619)) (node (lf 15944596496403) (lf 1499191) (lf 108203214782563847118569510) (lf 3473717)) (node (lf 4228112411) (lf 1613893) (lf 9298240007368015970476) (lf 3211631)) (node (lf 125906229469349) (lf 132506252353741) (lf 8523800679) (lf 116560312827956))) (node (node (lf 1630343) (lf 16040452267) (lf 9371950412022486253726) (lf 3244301)) (node (lf 99516339626131) (lf 31339772715033) (lf 128108608659625) (lf 3227973)) (node (lf 53328528793625) (lf 1468216364241534982) (lf 132507192058031) (lf 3391869)) (node (lf 127004935774371) (lf 1531274456545771588) (lf 8389615723) (lf 1753155))) (node (node (lf 42334217805837) (lf 97318390276241) (lf 7181492323) (lf 3522841)) (node (lf 118209782161559) (lf 16980123805) (lf 16712016041) (lf 3227987)) (node (lf 87650737709102135901454371) (lf 1794243) (lf 111225898279995991998988336) (lf 1753095)) (node (lf 89464347790445215167578120) (lf 2040033) (lf 9372081034554964132026) (lf 15302574180)))) (node (node (node (lf 1597587) (lf 58827831877675) (lf 53332555702301) (lf 1148555360443547838)) (node (lf 7674638256168252833928) (lf 12550856883) (lf 13134568224772871192612) (lf 3195179)) (node (lf 120407194820755) (lf 140200551866551) (lf 68726792429645) (lf 3391845)) (node (lf 55528894341157) (lf 778319) (lf 2056439) (lf 98967321215016))) (node (node (lf 11074117765) (lf 3288719399) (lf 53332690034719) (lf 3326211)) (node (lf 46731190509587) (lf 93696104730989123407855638) (lf 8781695141208057757862) (lf 3408183)) (node (lf 6375858207) (lf 11953868503918561476612) (lf 69826572574827) (lf 3342703)) (node (lf 8412526040113556504708) (lf 8855446076609906966672) (lf 16712130791) (lf 116560447045686))) (node (node (lf 22541666230281) (lf 8781505959783715651750) (lf 70925010329633) (lf 3244303)) (node (lf 117110136283269) (lf 11585104751532957909018) (lf 16712016103) (lf 3260743)) (node (lf 53328528744465) (lf 1712327) (lf 9372026984762366017742) (lf 3506557)) (node (lf 127005875298467) (lf 990909030104334484) (lf 8523833435) (lf 2031683))) (node (node (lf 918828892453707908) (lf 132504104607913) (lf 15369789603) (lf 3277083)) (node (lf 6715326495144419672198) (lf 34638576148511) (lf 109412288176133265261609002) (lf 3391829)) (node (lf 11476983971) (lf 1679437) (lf 132507192107185) (lf 2031751)) (node (lf 92919941079177) (lf 1794139) (lf 1711438235534573660) (lf 16913186940)))) (node (node (node (lf 872488965) (lf 837765199746654370) (lf 68725718491165) (lf 70927023841393)) (node (lf 1812127763) (lf 1482805) (lf 1062977070778040484) (lf 3457325)) (node (lf 10478164982626875817996) (lf 565315) (lf 132507057873125) (lf 3539301)) (node (lf 99517145063587) (lf 1827023) (lf 2056419) (lf 16644374568))) (node (node (lf 7231862348606289805445) (lf 7449468971) (lf 123710025195679) (lf 3482023)) (node (lf 46731190542357) (lf 135801968320663) (lf 1908841) (lf 3440955)) (node (lf 12819112095) (lf 13758931077) (lf 69826438324327) (lf 3457393)) (node (lf 30239724216359) (lf 12470404363979179180050) (lf 17114783959) (lf 138550679928886))) (node (node (lf 11342520453) (lf 26941055115281) (lf 12987084341976450695200) (lf 3358995)) (node (lf 7822230220957885309060) (lf 12953542829) (lf 16175145189) (lf 3244363)) (node (lf 106113677893777) (lf 1712265) (lf 1974385) (lf 3408255)) (node (lf 8486322024707295297670) (lf 1761493) (lf 17114833147) (lf 1753295))) (node (node (lf 1433759) (lf 3691421747) (lf 1876069) (lf 3522845)) (node (lf 10330428900450345598996) (lf 69823216672815) (lf 16040943787) (lf 3359067)) (node (lf 1351717) (lf 6241755149) (lf 1085497268139327664) (lf 98966247473176)) (node (lf 128104447402121) (lf 9224371956933029675162) (lf 16980484317) (lf 138553498501216))))) (node (node (node (node (node (lf 1106053) (lf 16644964464) (lf 1106053) (lf 1106053)) (lf 1044931881915941000) (lf 68725718605909) (lf 115457138711704186634747966)) (node (lf 5435957261) (lf 3691405347) (lf 59930430971973) (lf 3522851)) (node (lf 32437673631771) (lf 140200686117051) (lf 59930565189677) (lf 3318163)) (node (lf 55528894275619) (lf 13758931085) (lf 1007715) (lf 14362542104))) (node (node (lf 4630814725) (lf 26941055131685) (lf 139103053717709) (lf 3187075)) (node (lf 12013723795) (lf 1387137825643986964) (lf 108203214782563847118798918) (lf 3375413)) (node (lf 4228128799) (lf 1630403) (lf 139104396091597) (lf 3359083)) (node (lf 95119098552453) (lf 12396644407632502292496) (lf 1728691) (lf 100067638165556))) (node (node (lf 1122439) (lf 11879702695) (lf 140202699579551) (lf 3227913)) (node (lf 46732801187861) (lf 1107989974220062870) (lf 1621357445551783976) (lf 3547567)) (node (lf 14966841503) (lf 125908377182341) (lf 132507192090855) (lf 3187075)) (node (lf 56628540203047) (lf 14698569875) (lf 16712122600) (lf 15033958496))) (node (node (lf 1155085) (lf 132503030849705) (lf 6913040483) (lf 3375385)) (node (lf 30238650327059) (lf 16980123829) (lf 16712081641) (lf 3244369)) (node (lf 8264866511433774596240) (lf 1679555) (lf 62129454063665) (lf 12214255623)) (node (lf 57728185999399) (lf 1843413) (lf 17114816731) (lf 16644735060)))) (node (node (node (node (lf 1204359) (lf 139654889193596) (lf 1204359) (lf 1204359)) (lf 58827026571307) (lf 68725987057749) (lf 115457101795695841518534718)) (node (lf 10805715081) (lf 12282405043) (lf 13134568226422340206660) (lf 3457321)) (node (lf 10404368998033204142098) (lf 140200686117039) (lf 62129722662957) (lf 3490145)) (node (lf 55528894308389) (lf 8707854109071898083468) (lf 811059) (lf 138548666662936))) (node (node (lf 11074084997) (lf 15906218155) (lf 8265136760400524181660) (lf 3260675)) (node (lf 29138736029715) (lf 34638441930791) (lf 108203214782563297027211302) (lf 3506485)) (node (lf 6375596059) (lf 55531042086981) (lf 9298226494919463764140) (lf 3244399)) (node (lf 125905424130181) (lf 15101206673) (lf 8523800631) (lf 14362771508))) (node (node (lf 1122313) (lf 12819226791) (lf 1843297) (lf 3326221)) (node (lf 117110136283283) (lf 31339638497305) (lf 136905372803303) (lf 3260741)) (node (lf 18143888220177) (lf 15503909063) (lf 140203907735727) (lf 3416479)) (node (lf 100617059377319) (lf 1531274456545771540) (lf 8389615707) (lf 1753283))) (node (node (lf 9887797112474236461060) (lf 132503030833321) (lf 6913024035) (lf 3162395)) (node (lf 100615985488019) (lf 1135009372759752860) (lf 1925227) (lf 3277139)) (node (lf 11208532131) (lf 1925315) (lf 111225898279995991730552880) (lf 1753223)) (node (lf 89464347826474012186542088) (lf 1843353) (lf 2072701) (lf 15436791910)))) (node (node (node (lf 1597603) (lf 32438747488291) (lf 68725987057693) (lf 1148555359906676926)) (node (lf 1204243) (lf 12282388643) (lf 13134568226422339960868) (lf 3244331)) (node (lf 1286173) (lf 140200551833775) (lf 68726792429613) (lf 3424613)) (node (lf 55528357404677) (lf 909391) (lf 2023651) (lf 100066832859176))) (node (node (lf 13221601413) (lf 4228259887) (lf 69825498701855) (lf 3350935)) (node (lf 46732801122323) (lf 93696104703966975552176150) (lf 9076843046387410583718) (lf 3424567)) (node (lf 86441664369572614550798358) (lf 11953940561512599404548) (lf 69826572574823) (lf 3375473)) (node (lf 1368103) (lf 1728595) (lf 16712130775) (lf 14362787894))) (node (node (lf 9739988966106397196292) (lf 1450033) (lf 70925010313249) (lf 3260687)) (node (lf 6641530511650192507012) (lf 11585104749883086422042) (lf 136904835915945) (lf 3342663)) (node (lf 106113677910173) (lf 1908935) (lf 8855513644349823500462) (lf 3539325)) (node (lf 127005875364007) (lf 14967038103) (lf 8523833403) (lf 2031811))) (node (node (lf 9961593105864873607174) (lf 132503030800529) (lf 15772475619) (lf 3326235)) (node (lf 7895918115861830975622) (lf 69823216705591) (lf 16040960235) (lf 3424597)) (node (lf 12013854883) (lf 5436448837) (lf 1085498367919587536) (lf 16912449543)) (node (lf 128104447402149) (lf 6376104027) (lf 1711436586065690716) (lf 17047404670)))) (node (node (node (lf 4630585349) (lf 1053937981860438178) (lf 139103322218715) (lf 70927023841377)) (node (lf 5570224147) (lf 11363446580124630417428) (lf 1044961022799544484) (lf 3522861)) (node (lf 10478164982626875768844) (lf 581699) (lf 139104396091627) (lf 3359079)) (node (lf 125905424130211) (lf 1958095) (lf 2056403) (lf 138549740404776))) (node (node (lf 73735) (lf 4228243495) (lf 140202833862871) (lf 3514795)) (node (lf 29138736029701) (lf 855784546461073558) (lf 62129454243941) (lf 3522875)) (node (lf 14966595743) (lf 15369674949) (lf 69826438291503) (lf 3482023)) (node (lf 56628003282983) (lf 14430150867) (lf 17114783927) (lf 14362820666))) (node (node (lf 10268844169) (lf 62125695672361) (lf 12987084341976450596896) (lf 3490067)) (node (lf 1237015) (lf 12953542813) (lf 132506789388457) (lf 3260747)) (node (lf 123708011454621) (lf 1908873) (lf 62129856913489) (lf 3441023)) (node (lf 1384489) (lf 1843415) (lf 16980599019) (lf 2031695))) (node (node (lf 927837191354318982) (lf 3959857203) (lf 57731139264581) (lf 3440927)) (node (lf 10330428896601853558792) (lf 69823216672799) (lf 9224444023324234498218) (lf 3162463)) (node (lf 24741763391523) (lf 7315496973) (lf 1007735) (lf 100065759117336)) (node (lf 792726454291169416) (lf 1810525) (lf 139105000063196) (lf 139653010145376))))) (node (node (node (node (node (lf 1204357) (lf 138554572243056) (lf 1204357) (lf 1204357)) (lf 1400875) (lf 51133398294557) (lf 115457138711704186634616894)) (node (lf 3288473609) (lf 3691405331) (lf 59930430971941) (lf 3211559)) (node (lf 32437539397651) (lf 106115691372719) (lf 68726792478765) (lf 3342687)) (node (lf 29140078370853) (lf 15906611405) (lf 1007699) (lf 125354526933016))) (node (node (lf 78582687194285503361908741) (lf 11068532859376786292772) (lf 121510330736797) (lf 3195139)) (node (lf 7748434236364146507923) (lf 1387139475112755220) (lf 108203214782563847118798886) (lf 3391797)) (node (lf 6375612447) (lf 1728707) (lf 139104127590605) (lf 3441003)) (node (lf 125905692598437) (lf 12396716465226540220432) (lf 1126035161941164210) (lf 13087703092))) (node (node (lf 1237127) (lf 16040468655) (lf 8265145767599913156766) (lf 3326217)) (node (lf 46732801122309) (lf 31339772813353) (lf 132506789404901) (lf 3178821)) (node (lf 1318945) (lf 8412670172895966150788) (lf 140203907735787) (lf 3219847)) (node (lf 88859811120685952352403462) (lf 8043744303020015894674) (lf 2056315) (lf 2031808))) (node (node (lf 24740957921293) (lf 132504104607919) (lf 7181475939) (lf 3408153)) (node (lf 10256632915856606773254) (lf 12953428125) (lf 136905372803241) (lf 3293521)) (node (lf 1335331) (lf 1794253) (lf 111225898279995991999184976) (lf 1597575)) (node (lf 57727112241161) (lf 2040021) (lf 17114816699) (lf 138552693194836)))) (node (node (node (lf 1335431) (lf 32438613270563) (lf 53332555767837) (lf 1148555360443678942)) (node (lf 14026940553) (lf 12148170915) (lf 13134568226422340206628) (lf 3522857)) (node (lf 10404369013426501156891) (lf 140200686117023) (lf 68727060930605) (lf 3514795)) (node (lf 55528088969221) (lf 663631) (lf 679987) (lf 14362574876))) (node (node (lf 13221568645) (lf 11611185293) (lf 1826911) (lf 3285391)) (node (lf 46730922074131) (lf 93694038668630720082395158) (lf 9076870068535266394310) (lf 3522869)) (node (lf 4228112407) (lf 55530505150469) (lf 1957999) (lf 3285391)) (node (lf 125906229436549) (lf 16174948497) (lf 7986798647) (lf 16644472884))) (node (node (lf 13745036271621) (lf 16040452263) (lf 53332690051153) (lf 3162383)) (node (lf 99516339626117) (lf 1531963) (lf 16175145191) (lf 3211591)) (node (lf 53328528777241) (lf 8486466157489704943750) (lf 140203773485287) (lf 3441021)) (node (lf 127005338443943) (lf 1531270608053633044) (lf 8389615675) (lf 15301640259))) (node (node (lf 9887797121270329483268) (lf 132504104607917) (lf 15504023779) (lf 3195163)) (node (lf 118209782145171) (lf 1564735) (lf 7315742763) (lf 3342675)) (node (lf 12013838499) (lf 1925339) (lf 111225898279994892218925104) (lf 16107044871)) (node (lf 89464347826477860678565896) (lf 2039961) (lf 14020102025499227553884) (lf 16107880560)))) (node (node (node (lf 873787397950718084) (lf 10994736874783114616866) (lf 68725718556749) (lf 1148553160883421374)) (node (lf 1543675923) (lf 12282388627) (lf 130307766132901) (lf 3309867)) (node (lf 15944730714125) (lf 140200551833759) (lf 59930162339885) (lf 3457381)) (node (lf 55528894275589) (lf 1712335) (lf 2023635) (lf 116559507521576))) (node (node (lf 11074183301) (lf 7449485359) (lf 12913153249393756454942) (lf 3424517)) (node (lf 15944596496389) (lf 93696104730989123407757334) (lf 9076870068535266164902) (lf 3359035)) (node (lf 10805829787) (lf 14295867589) (lf 62129856897071) (lf 3408241)) (node (lf 30239321546787) (lf 6107603027) (lf 16712130743) (lf 131953610063926))) (node (node (lf 9740061023700435124228) (lf 26941189365801) (lf 12987084341976450695248) (lf 3293455)) (node (lf 7822122132367603810436) (lf 9224227823600260169882) (lf 15638257833) (lf 3162443)) (node (lf 106113677910169) (lf 1712325) (lf 9372026984762097385646) (lf 3359103)) (node (lf 6715398561535624495238) (lf 9076798001593970114710) (lf 8255266875) (lf 16912449603))) (node (node (lf 1302673) (lf 132504104607889) (lf 15504007331) (lf 3440925)) (node (lf 1253401) (lf 69823216705583) (lf 15906726059) (lf 3490133)) (node (lf 15235080355) (lf 6241787981) (lf 1085498367919587504) (lf 85772107743256)) (node (lf 97318121824393) (lf 6241869907) (lf 1711438235534458972) (lf 131956428636256)))) (node (node (node (lf 4630618117) (lf 1053944578930204834) (lf 139103053766869) (lf 70927023743073)) (node (lf 82814444134824463330082835) (lf 1387139475112869924) (lf 1062975421309026468) (lf 3359023)) (node (lf 10537312397) (lf 680003) (lf 139104127639781) (lf 3408231)) (node (lf 125905692565667) (lf 1712209) (lf 2056371) (lf 116559775957036))) (node (node (lf 188423) (lf 7449468967) (lf 140202833862815) (lf 3547567)) (node (lf 46730922074117) (lf 1107989974220161190) (lf 57731273498665) (lf 3277119)) (node (lf 10671579287) (lf 14295801989) (lf 110620845065368920025317422) (lf 3359091)) (node (lf 56628540153895) (lf 14698586323) (lf 16577781975) (lf 16644522042))) (node (node (lf 11342585993) (lf 62125695672337) (lf 12987084341976316379168) (lf 3211543)) (node (lf 17044108140563) (lf 16980123835) (lf 16712016101) (lf 3293515)) (node (lf 106113677861009) (lf 1044949476048404616) (lf 62129856913457) (lf 3539327)) (node (lf 57727112241189) (lf 15101255833) (lf 16980599003) (lf 2031823))) (node (node (lf 1187857) (lf 3557187619) (lf 59930162520133) (lf 3522847)) (node (lf 10330428900450345582600) (lf 11732412989545260630046) (lf 1941613) (lf 3211615)) (node (lf 55528088969251) (lf 14027432133) (lf 974947) (lf 102264782405656)) (node (lf 1044931881915957412) (lf 53332555817045) (lf 2089087) (lf 16644866148))))) (node (node (node (node (node (lf 1335429) (lf 16913465468) (lf 1335429) (lf 1335429)) (lf 25841543503907) (lf 68725718605853) (lf 115457138711704186097745982)) (node (lf 5435957257) (lf 3959840803) (lf 57731139018789) (lf 3227943)) (node (lf 50031738724379) (lf 106115691372703) (lf 68727060930661) (lf 3375457)) (node (lf 24741763391493) (lf 14832738445) (lf 1007667) (lf 131951596797976))) (node (node (lf 9463472261) (lf 11068532857727317475340) (lf 139103053717661) (lf 3227907)) (node (lf 1220629) (lf 99517749035156) (lf 108203214755541699262988326) (lf 3424565)) (node (lf 2080595991) (lf 1859779) (lf 139104127590573) (lf 3457387)) (node (lf 99517145063557) (lf 16174948557) (lf 2023543) (lf 13893009460))) (node (node (lf 1368199) (lf 11745452199) (lf 9371954918371161129118) (lf 3178765)) (node (lf 99516071190675) (lf 31339772813337) (lf 15638257893) (lf 3195205)) (node (lf 18144022470681) (lf 1630279) (lf 140203907735783) (lf 3375485)) (node (lf 100616656707747) (lf 1744981) (lf 8523849851) (lf 17047224446))) (node (node (lf 24740957888517) (lf 106114751766697) (lf 6778806307) (lf 3490073)) (node (lf 100615985504407) (lf 16980123821) (lf 16175145129) (lf 3342673)) (node (lf 2617548835) (lf 1925325) (lf 111225898279995991999184944) (lf 1695879)) (node (lf 89464347826477860678582308) (lf 1745049) (lf 16846250171) (lf 15034138720)))) (node (node (node (lf 1335443) (lf 58826892337187) (lf 68725987057741) (lf 1148555360443678910)) (node (lf 14027071633) (lf 12148170899) (lf 13134550210374361710628) (lf 3162411)) (node (lf 10404369013426501148690) (lf 105015911309487) (lf 62129722466349) (lf 3375461)) (node (lf 29140078338053) (lf 647239) (lf 13651140118577370775602) (lf 16644276252))) (node (node (lf 10000375941) (lf 1433647) (lf 69825498701915) (lf 3293443)) (node (lf 29139004465171) (lf 93696104730989123407855654) (lf 9076870068535266394278) (lf 3359031)) (node (lf 6375596055) (lf 55531042021381) (lf 62129856929895) (lf 3309935)) (node (lf 6641602578041397330052) (lf 132506252353681) (lf 17114800375) (lf 102266795671606))) (node (node (lf 22541666164741) (lf 16040583343) (lf 53332689952801) (lf 3211535)) (node (lf 117110136348821) (lf 11585104751532957909034) (lf 132506789404841) (lf 3227975)) (node (lf 53328528777233) (lf 1630405) (lf 140203773452463) (lf 3473789)) (node (lf 127005875314855) (lf 1531274456545656852) (lf 8523833451) (lf 16107044931))) (node (node (lf 774704907479523460) (lf 106114751733905) (lf 15772459235) (lf 3244315)) (node (lf 118209782210711) (lf 34638576148527) (lf 7449960491) (lf 3375445)) (node (lf 15235063971) (lf 1053962173398220994) (lf 132507192107217) (lf 2031623)) (node (lf 97318121824421) (lf 1117015867253227672) (lf 1711438235534573676) (lf 2031830)))) (node (node (node (lf 1089541) (lf 10994736881380318601250) (lf 68725718556701) (lf 9408965512754617893054)) (node (lf 5570207763) (lf 6863008549520194945170) (lf 1062977070778040516) (lf 3440941)) (node (lf 10478164982626875818004) (lf 106115624206496) (lf 68726792233005) (lf 3506533)) (node (lf 95119098552483) (lf 1695943) (lf 2023603) (lf 14362673192))) (node (node (lf 13221798021) (lf 4228243499) (lf 12913288357382577569822) (lf 3449251)) (node (lf 29139004497941) (lf 100617327796375) (lf 9076870067985174806694) (lf 3391803)) (node (lf 10805829783) (lf 15369609413) (lf 69826572574767) (lf 3441009)) (node (lf 56627600613411) (lf 5704933395) (lf 17114783975) (lf 16644489270))) (node (node (lf 92918464454789) (lf 62125695688749) (lf 12986944728738600452128) (lf 3326223)) (node (lf 7822230220957885309074) (lf 12953542837) (lf 136905372803301) (lf 3195211)) (node (lf 123708011454623) (lf 1908945) (lf 9372022478413690945710) (lf 3383707)) (node (lf 8486285992611741450374) (lf 15101255893) (lf 8255135803) (lf 1753167))) (node (node (lf 1433745) (lf 1466419) (lf 8634112179769926238370) (lf 3490077)) (node (lf 10330320810210796666888) (lf 69823216705567) (lf 16846282987) (lf 3539285)) (node (lf 8338730055520019054755) (lf 5167947789) (lf 1085498367650955440) (lf 92369177608216)) (node (lf 128104984289447) (lf 104576584825608357357961242) (lf 16980599021) (lf 16644833376)))) (node (node (node (lf 2483200005) (lf 1053944579064422562) (lf 139103053766813) (lf 70926889525345)) (node (lf 10134659219) (lf 1387139475112869908) (lf 1062977070777794724) (lf 3408175)) (node (lf 1302559) (lf 811075) (lf 139104396091621) (lf 3457383)) (node (lf 125906229436579) (lf 62128917192781) (lf 1859795) (lf 14362705964))) (node (node (lf 319495) (lf 7449600047) (lf 140202699612375) (lf 3178761)) (node (lf 46732801155093) (lf 1107989974220161174) (lf 62129454243881) (lf 3326271)) (node (lf 12819095703) (lf 15369543813) (lf 110621361578709332567638062) (lf 3252619)) (node (lf 30239724199971) (lf 14698602707) (lf 16577781943) (lf 14228652116))) (node (node (lf 11342651529) (lf 11215841098488869093392) (lf 1013431976714698912) (lf 3277079)) (node (lf 30238247673875) (lf 12953493677) (lf 136904835899561) (lf 3342667)) (node (lf 123708011454617) (lf 876621) (lf 62129856716849) (lf 11274616839)) (node (lf 26940786663433) (lf 2040023) (lf 16980598971) (lf 14363033684))) (node (node (lf 1140957193) (lf 3557187603) (lf 59930162520101) (lf 3359011)) (node (lf 10268876937) (lf 11732696719070564040734) (lf 62129722712165) (lf 3244383)) (node (lf 29140078338083) (lf 15906513101) (lf 974931) (lf 12886147096)) (node (lf 1044928033423917192) (lf 68725987057755) (lf 69826438225983) (lf 138553766936676))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27632c809c8c9b196c04e40738caa01ca31ac64d00e518be3288072804b18d401240018c5e0002315c62b000118c63188000920f00f4483463f807618fa407c5ad101d2496273892491670a04459485380be214a0e2c03f03890ee618e83b88a7f0e4c29f43a5871a0e92199c319066514f61c9853c8a830e4c2a04437872210da21ac39108690cc618c833080ab00ec02a40538076014a1a4c04106910e8e1c683a281cb00f407246bd8736249a1d8c3110d7901860218060872b0e541d840f3808a03ca0ebc04703ad154e1cd855283ab011c0ea41d9808e0762223c399088d0f1619283c48aa30e6c2a84555873615520b7c32702dd11de193847688930e642244445873211121a6c3230699155e1cd855681e30114078494d88c612924a5c90b0be125261848316918716f41a584ac8ca7194c039465d8002230c32e46a7882e1a9a35ec5bb0bca185a17ec6bd05f918963128000928f015c0fd46bb8d861aea4a2c2d10d461ad63ab86b4928711c40bb49418b16123249fc0ed057d163e3ab858e927b170407782be92771674308487390e60a7a49cc1a303f524de47f85f082e705cc2d246a781861a9a49ac5c70be11af635e80728ca71cb4329493384f223521a2c321068924c626685470aed1a2e150868b03cd24be0e582bc8c13171c304492d860e0c1403d4875922218dc14e486f84f220da30ac26f10dd13de2dd86130c220e6c2ce84f7057a073c2a946138c2a164430946f58dea21d42fa492b89b2125a464c059119124a62c0857f12391a9e14f86098d4e18242f8492788da11bc2ab492584e6248e02e8200924309ec151491f8b8e186c30246218e86188400046c98e7e1b22321c73f0c85247614f891b90760f2a48cc5cd122f104c2f846df8dbe0d82477c0bf122921060c584c103d91a9605f840b01fa210435248d188c612f446888ef0919245607e8843053d244e13c82b282730b0415f824b027124462c3858b0be6243e38a848c921b102c1e5490b8b0a0f2a484c2790539241e07080df0c5124160c586f184f20a82352c6a50de2240e15088738b1a0f2a345c8730d1524062f988ff916a0f2a47ec5ef0d43212c2b6425f84be1a84039487f829a117238ac87f0e2919a628385ee8c7b18f4334464f8c9e01ca14dc27b03160b2c14d88fb908603f247cc463094523de41082a28c7318e434548f5839e0af2479c4c5093123c607682c08db31b641b048ef8e221a22476c5910b8523ae2ec88e99012239e1ef87f291cb10b422b44c989921262471c0bf07992386138857891bf139c2bc402f867200bc1c546db838e0af20c3c18703d918b61b0862d0db5087e1238171043d199e386866691bb0cfc24d46378d4e1aa431b86390e9a1c542f985830919236e13d883691b303a416048d788da16f41a584c7096523562d681bd055d234e24685830bdd234625e81bd03cd233e26b85c2877b10741de48cd817e0a92465c26f062d1af6329872d0d7923260d581fe877b0ef41e848c78a3615ca41ec83d0d691d563aa87570d45098e131807a918b09d4132807a8dab0eb403d46238c461b541b048c38e8a1892460c3a10ad922fe2e385ee917b09ec151882d0bdd18263a0874c8c0f18242bd86069177174c16748b98b02161c30248b790420a7245ac74d0de71d04379419784ce065a459c5ab05e60ac2458c5870be122be19d8496915b14cc2b248ab8b820afa36bc34b07a919de36b83608c7718ec33b48a983520a9a453c5bb057d229635682a2887710ec2dc8610832f065c0fd48a386220afa450c857113f22443c4489d908e1d1a44dc30b061a01ea44cc20102d6080a44bc61f0816117244ac301057d224e41d83cc91230f7c3c1488f90760a8a446c46d092d222e2ec85fa8da31cb436848898bca0b52443c5c70a2617ba442c5cd0be1220e2c9849891030f943c04871845221c42f7487f8e761d3a43ec33b093521ee18485bb0c1d21e6410848e8587165c1614877838e0a4c15d48758e1a1d4209cc13900f521ce31c86a88cf318f433c48718e9e1a6639d869890df098403d486d8e6a1c463a5871090d7080c100816b036121a6171880690cf104c08d48658eee0fb43cc4863882e17ca430c34b096519b63a2866c90bf1a9c3a086968d231d14348485d87da216e1f387e28e271d0438948598c6e1bcc1e7485787da21561f087ee90a713840d481fe90a3211c383484f85e6181229ac5350a5e213603983610c9e1d1436b470b8e1a1c2a3a4c4590e921d2c384484b904e1cd2424c733108f1d5c3aa40f1827a028407848458eb61ace3a086b28d5b18f435648438d4a21063a58664907f0c24308483d8eae1d1a41dc82b0d551cf620b85f08b1f1cf42c7463f80e6015432687430c7d195e369863380e618cc32b48398826116241bc185053920d60c8829c9067055c0b0807a9063062c14e482f84f617cc14f882d902a1d32415c63b0de920a613d829e904f1d2c3a4471b8eae1c6a357c7570d5d05be0b7847689cb13942e148258236045c0338105020618a600080730c4a1d143274627800218a43134823891a2086354881f8e761c5240ec5af0b85206e13c829e90331d2c378481780020d84313873f0db1205631b86a6902717342f748118e961a92350c64d0e861a821b5c36b0029203e0e18535094920361cf841108b9) (ReplayFast.packedGroup 6 0x230a498c27103f9054e0a9807a8dab11b446b81d5118515b649889e70da9021604280870ad9279e2a385b70c1a050c30749e58e721ef2135c26b0ae9212625d8848917f1c5445f49e38b66233a4f0c40b08b12146302885108b1277e07d80ad017a18924eec0a90c4d212645e8533109103362d584b3095a06cc29680cd0db9276e274895c93b3141c0c588410d122044388894192820a7249dc137027624ea26fc4df0b851a8635085f4916302fc45887530e9a1ab43798872916302fc45885f10e7e161448d49d78c3222fa4eac53713a714c442647498e9217c24e8c14d107123e625d85a90a6623e249dc93b057d273e1ef834c939b18d4323806a9397173c2e8884c93931744300473b87421cea4e3c589092109162bc8573048a155a4acc18b12b127162d889c389a6170a456c50b0acd20c613c883081b3187445640d781ae001406c49c184f206f4162868a912702fc44949bf829a03e24dec4dd092d26ee13c80bf058e26e6486883b053d23fe05c841711fe1cf24dbc24b049a183a4dac57f076e129c31286cd0691091e1d3838a8437091c10d49b3832a0a8210dc1710435098e139826291c70a2c15e489585222252449c2cb0316238c2c5858911260a82471c18b11c5195e32b83489363013c05a80fc932b140c4ca48d18312096c28588d085070a0c1428624909722fc4258566935f269c28989ad903e1d3c2f749ab8bde212c2b249a98bde20b414e48598172105c42c873c92d725ac4168884934f144c4ab41d5849a07524d2c48b0b120f22276c2cf05a213b408586730dbd23f6286825b11f9268e20588590bd9268614582a6851b0a3c1468014933f0e840a88896933b040c0a381168a6b15b42b383a1073e14d24cdc2f105de18ba4ccc10712f5216642c874c932f0edc1e6499588ca255a4c9c121025e116229ec7290a79264611e823503cd1cf62e6873c8a130a040708508931f1b64233862692e319dc20289711099263626685bf08ea0744257498b85e6180a094c2d3059e04a408548a78612229a4c4c38d072211520bec46702f9261e23684c7093125f64ad897d10991b5e2de86d6830f013c0c3498582f606d40f349838692129a35bc6c50d6e10da284c2f10561018e27f80630a1219da4c0c51f0bf5096612c81ec8ad709ec39f440585f60be4327417d82fa12320a7c14f08b90ff61fe845886eb0e341c9856a864f0dd41b983ce864b0c9419385a487e70ed4083840507e60fda21ac3f3086925fe1da858e92fb0c7418c83cc87e70ed41f983ca92f70ed41fe842f07ed25e61db865d8cba0392092c123024a18124bbc393072218024bac31d063e163a4b2c5d3086625924b9c5d305ea25c629b860280c713fc249832b0ced00e608d83cf00c60ca401c496f87be1e5a4b6c52d095d25ae13d82cb0e7d25a629985a90c0113fe27f84650919259e1da83fd0795259617b860492570cdc495496385c61f124b0c337098e125a424c8490acd257e02580fc91c7123c38c87170d5a20ac150858d11c5233608282d281bb061416588cd0d521a64355875704520894034806701b91936311864681bb02fc13d820d0412084436c86df0c4e18cc1db810501ba19324aec5b50b85256e01e803b01f51a0e34186a8908b16d4422495988c612f424647a7874a188c37043978a4a14743d3839692af0624246495589e6154a4a9c09f01e525464368566929f02e420683ca924f174c45ec5a90a66180a444c5b3108b138c2e147d389a212ba393c0090e4d1f2e38182a08f770ba43c747a585ce1e823b5c42f086621323b3c05102a203f23b2c20d08d619623b0c3b701be02723abc25900ca08a23a5c3df0fcd1d161ef878c8e870edc1e543978026004400483968e830f7c3e040cd908a180a064c0cd0192005239fc0bf053d1cee1cf884c800313bc00086950429132e26585c28e730f7c3dd472d87be1fc2393c01300220052314c2090c511c9612d856c8e4716c42d987ea8e3f16ac157470d84f21b9414f870390221ac237dc2910622222237cc27d04fe189a376c38507020f42375c05701211ba62d183d08dcb09e415846dd84f20aba258c4b10b2612d2360c5cd117900563b88014872f1d8436e438f8ed61b021b7c76706dd0c8e0248322869b0e5c1a64349871e0c6c1a4436f8eca0dba009c01306dd0026004836e802300441b740158fa6005236ec7a500291b063e5801486d30da400a432386460052192c32500290d8e1b1801486430c8400a4327864e0052318c6c10c611afe36086be8ce71b0433946618d821982325c6c10c951916360864486c31c0c1b040738e0601ca000c70300011b3e38186e48c571cb431546cb8e5a1b2a1dcc73f07711a1e39f86868d8f1cfc36746778e8a19da312c7450c491b0e3a286c68c6b1d0c31a468f8e861a3a335c7430cd51ade3a186fa82d31b0c0b441338d8604ca346c6c30d191a6e361869a804b1d04012469f8e961ada326c70d0c9919fe39d867e8cab1cec32a469d8e761ce2341c73b0e3d1a063ab868087ef1d5c1fb465b8eae196a32cc7570cb102763ab809c89e31c9427846818e4613c233fc72709e10fde37c83f687731ba41dc467d8dda0ee233dc6eb07710d8636e836084831a7c120465b8d3a09020b4c68302d1196633f81688cab1a040b441338cfa04ca328c67b0265)) (q (ReplayFast.packedGroup 6 0x24ea36ac4c70da9229616289048ecb175c4cc4761850e1d92399c2850ec109a6134873290db138448b47c389c21f0a189c5bb0625218623688f28feb17444bd47cb88da25823dec52112551c9e2da89fa8587170416142c18b820b022d7ca310f31168e26689e8898b147c26245618fba1c9a024c049139d0d36024834c8abf09e405f87cb056515562d785b30fe51546061840d12360a8a238c61f0be90d4e38a85f2861f20b42fa41978ac2157a016ca23145228c43cc88610f8a065c3fe802d0f7a0c0414883530b821b6c15f830f01da00540d5834e86a728a43f7402d945200b43f7420591920af40bbc295002900b60bb85d3145221845118a310f32065c3fe87c50c3a17043fa8801005a25a40e581c70eba1ab435d8205069f17043ee877109c20b341cd8a2b002a168446e42cd84de1cea102c5c104f605e40d58015052a03b41e082bf05da0b4408080a5014e0a8a0bbc86104f628a45118a310f32065c3fe87c50c3a27ec3f787f5100200b40e3817702f206ac00a829501da0afc17683d9124e1f8c3ae80bf114905de5148a310f32288c30e88610f8a065c3fe89fb0fde1fd401681cb085a1f743b88177145616842d1834f06a6126a0bbca2914621e6451188610f8a065c3fe826f00ba1384101402d900209ec16685590bfa00b414986db033611c41768177124e08143ae86bb117500b616187dd0ee200540d5822b125a0aec07782bd00f616842a8802c845709bc4a3402d83560984182825103f600b424e84f5045608722a8c1ab0aaa154413084f303f600b424e47f58fba1dc4226465786020a4415e41978f8a065c32b473380ba24e232bc61d0cae20042d485330e661c1c3878a270f420b94173878f13a2201a399c8470c0228242e9880705ba1ef232bc7dd0ee21fbc226c4d50b7e073c39941978fba1dc43ed876f086627ec3f78a39089a065c3d0865710021354399c34b0fea12cc137826110d9195e30e85330976289c06c870f0e260e8438d873711f228cc32b444d8c3a06cc0e788010b5214cc25d8a030e3a1c6c38888270e66289c2b287a1089a17d451dc2e7100d28e6283850b146f1e94403419784ce1f743b882c3032e00543e3c0591271065e36d87c7032d218651487ac8feb073c26a87f510c1232627088c88feb16842c981cf09aa1fd251ac4e1092d28ce28582570acd28c616587ac8f3b0b9c3ce45a38b460adc1ea486d8b4228aa06cc50b144e21b406c4a2f8972170a515c92d127a01ea187c29103960c3c15e4a29945228ac3d54a2d89a2170a515c2cb12dd28a607a824a944f06442858a10944b09bc02b8202944703d4510c79104961e8e3d682c70f6d1e4650e87a305921e4250ec2c705961e4a44ec89d124d286e108868085830f0407683d4827f0b0409f82bc940f281c3c54a098b8e186c3004a07858e1ee24fcc367140d276e01681fa878b0f142d248f78a16064447b8a10934b17cc3a686f30e26269237dc1910545011e02280470581028605086fa8627072c18982bc935b141c4d68a1693a707f401582008db70a4c36d424b9122092c4ed83df1411245e02c833f06b923fe50e89368ff709ec3fd48498652202e1ce804b06b9028605089f88ff702fc20589168feb286c15e82010f8f017449647c18b5214cc28384bb0f82159c1768733057a1c6c0d98a028f8701640d582028f83171c283884884972244274895d0496156427487c10b860fa42d787c70c3a1f0c17187f48f8f1fec3e3861f05c6202a3e0c7c110a30f7c274881d0fe51f061ef87b307be1f041f287de8f8328841ef87c107be092c1f487e70f921da43eb82e10f1a214416b873890a3053420585ab0b8e0bcc39e88ff10a21d1c3a883b50866211c38589730c06267c40689d294430f7c506c7f107be0b8c3e04a0786da10aa4fec50710951bd605c84170dea0f2a1acc0b9082e24da125c3df049e1f0427485c30b5e0fa44e2895d0495093e1ef87ec849709c44fe81990496080449283590aee15e4279855700f2093c503424b941a07641d680790496281e18b82e102c527f613884e90b86165c1f483e5138a257449889fd040601645034a1f87020d1245fc507117e285a50ec58d122f245c1514a1b8086011c10047ab87be1eaa447c88f129d286618482bd062e072c0a94a178a0e284250ac5ab080a193c509c4330c09284623184bb0919283e27e8578940b141c2e38a0487370a541cd4a058bda28062d48a04873724b4500807a87330e6c1cc860c913701ec44d831702761842506c5790aee0934505c4f30aad28263d982c70f55281e15382e101aa003c0ec80790496058c18b4a058a661d1c38d8a0388c612ec2524a0181d60afa4ffc05f040527f6274873b80ba080a2afc73b0abe1a024fdc5c10fdd27e609e80f2922f1aac40a882b0e9a252a3fcc29306451fd63fd87f90c321fd23c0c0c3016e1e02478c5c7122d0b0e14a88f085770b0c15d494584f617344a2829c93ef1f7428e85250e4d27d63ee85230a361c9a25ac5bd09aa0d2c25a429780260044004836f052e0c924f9c90b0bd927c60c5827f01560a824f7c3cd0b12122a4c7c465131d27b648788868a9f16dc2a746218c421b14198454f8a9e0c2c30746878d0e18ba11ac235046212924f5c1830c4d1316262888c82b3062c249415382b2054a4f4c54308e6) (ReplayFast.packedGroup 6 0x24e629985d68e8706242858742833306643cc48f58b7e23d2425c6af108e1c7c4258602819303243c74369807a0da205ec0bd1461006600c89cc8f9b0c7c18c84910f9922d630d87dc8d4b02fc20586310e12054445a86a485fb213417e893912cd0dbe31983910dce0dba11dc23b0949191626e849888bb117407e8087064e0e9402a86450dcd28fe37c83b90b1d28c602780fc938f0edc2c749398dee1ab4378470586560f3a318c811127102ce13f80b28ba318c4382430f8ba210bc30242a7906a144c18740c7851e031c15349b3906a20b444343c98e261bcc4e383c8818b031419789b3143320ec1e740b3816628624d9c0c51365265e059899692a314cc4a84a2b867e127a50cc3b7123927a60de894c921f06f438f48cb833e06b400a48b5810e11722d8c0c310350ab601e803f0559132e2d884ca911f12cc256816b03a921ce0c882a49047161c2c188229067118c25e89a6842b059410a43fd885e0ff23f9c53907211a1e20b868680b7204440c88728087010c02d4447888e0f52343c0c30b8e1a9c2c689368c9b20ec15241998332069c00a420588ea0812015c02b006e0d722d3c03f0d0d143e16d89e487a7143c0348228802f005c1e9858190aa1e222bdc2750af1146648785ee82bb05dc4f4801482ab05740aa807a8877187c4d643d387be005c1f6878284d7133c13543138a4214642b0419b8356066c00a420583a212ca02dc05b00f5011e3f985ab0f65005e14c804707a622d43d185af10121dc43e283090fde005c21d859d0626270c41988ca802f169c1e988b505321e8c2d7804710121f1418486db0fde287400b87d10fb603d42bf857b0fee08143fe8a190fc602fc2c088070816243448086f7136a144428085130cf209c44a487a1028a20c417282d90f1e058c4f28867022e01f403681070c9916061e98a190fc602fc10287fd0fee1f142bf858105ce0ba43d0878f0322223a102c3d3116a169c14c87a3008e20243e283090b5e1fbc36d8a1d035608140e5834e943b05dc49f80148853102c20689b8883f107c214856094330f4c52047f98b42073c25989d30ff10f061e085a48ff30a543fc48b5916a0f4c50c49f1801206ba1b7c3a508a90d061a1834106de24a60088013064122d61e987f713e224a445a49b98f76201a494c0bf07a615fc2c089291372201a494c929081a1eea4f8c9f107a60f643f149f187a61fba451c291114526de4f8829c82ef0a4c0bb48e78a460e9c2b948b587a61f12274c40b0c3e22d21e9c7e701ea0f4c1658a2c87a70f4c1f283df0fbe1fc405f840b12510f4e2d385c309d2239c02388eb1456169c3a08a31059628743cb83090c220f4c15f82bb052626dc0eb4a3187be0f943a087df017e24a420682e90f19239e02388e6945b092c4b74a2b8b4e28b23f3c3df07d21f9a3ecc547095d11363ec844c8c2b1f6430a42978fb20a5a1cdc7d90735270e3ec8a2a91371f6444d456d8fb215b20a9c7d902a5098e3ec826280131f6400440118fb20042009c7d9002524b63ec892c82731f6409c48c58fb22312419c7d9106501ee3ec807a9047208c14e40478fb2270c3f785ab0f6e16a44008a310f32073c16187c5008e0a4c00a80030899011e3ec85ab13861edc2d4880114621e643f785a7008e113251dc41d084615824e1c5a91476169c4e18a3112dd22d645a890c946328c451f8a4187b21fba304c609053928fe1f28a309473176c2ee8560946316a42d58a3914610a8641d82a0947328e451dc3df0fd528e626883df12ba1eca518c2cb0afe16043e287e3017e28c44038a190fee28ec3d0818505421aac415894f0f7515f62be8a3894771f143f18a31147528f6260848c9473142c2608956946315fc05f858105961cfc355882b121a28a63fb8a1987b61fba46bc8010fde235c3fe4a098a6219fa0a7c3a1029d22c605580bb0c611f7620588b08fb31f643ee4a058a1a17ba343c6870389280e16b89e4916b22d42f647d987be1f624fec2dd13c924ce0c282a48e3f0a0438f41eb83160b140f5486f858a24ca07fc2c510dd018607f802900c10ace14280df056525660c588b712b125462858a27097625424f9c4d11185266609680f88e87266450842b5837a1a2a0c6c4c1031a0cbc3a142ad856a160415649f18d52205440f874d11a50f161a583c493d3074415e49d9858a1eda3e9c5b10fa5240e05f840b0bda1d4c3a686ad0de6240a421c84301f127562da8656939f02fc3c449b58ffa200c28388068e87141c249471f85e61c7a056c0ad0e85266629989508f23092c3c8497b881625aa4bcc57706fe15d24a2c191128925de20583ce92e309ec37d496d8a26062443849618c0a08fc300494780e61cba49dc819104e27ca49cc819120517a628c849886d71734490882d0be50da6329865f01c90c96192836b06d217a2452c4bd08c616b40de88a50d06129a425c1b312d9179e2f384f505a90e362d5838c863b0c74425492b8982276248bc6191409232618e8916906316ec4644733858a20c229ac0ad0e650e364bb8970832f0e340cb437586ea14d244dc5bb1431212e2c489b487330e6444d476b872627522ebc61910950fce2eb83f287230e443b5455f858e157a48dc61913f90e6e005839a8c430c643104917807a25e209cc0470271241616589f091e7186445f48c9862a))) (q (q (ReplayFast.packedGroup 6 0xd4e0e78271124a23141a94a59847e14fa504c46d0b4918de31b82a28e471c8c2e149db8e46218626885c28fef147c430474b8e961fda27dc5db08e6150c27d49c390de276a4deca5b0129079e12d81e691a30b14468455f866e26f20f5c1bd08c60b1413c8017017e157c37888a50d16038435186a906921c6c31c86d3046a07ac0288632937f200c1f68786866b296436e400380060cd2437c00310dd1cee001873a84c7000c131415580060552226c003089918560018614864b000c192492d8006270a1ccc0030731226e001889a8adb000c2b641538006054a190c00306410d8e0018362918b000c496465d8006231203dc00300f5111e01e865c824b10cc092845887bb02dc4df40e98b8203a41ee84468fd7139c1d68a688ee302dc40d438f882e030c00582a30d562054415874d001b242c2f9400b8b0e16344804003800600340058771071d12862508a088493128412444c989921faa1a9c3530fd50f161e287ea8fb31f643f5495589422552425c84b0fd5290e2508a4291eb23d43f5488f911e1faa265c4cb0fd509ae13587ea82bb05743f54205840a1faa4f9c9f30fd51f4e3e987ea889b11343f546d78dae1faa25ac4b50fd5153e2a787ea848b1284122404989420122066c0cd0fd515b62b687ea9187230c3f5488d911a1faa36ac6d50fd5168e2d187ea90c321843f544c5898a1faa4e2c9c50fd5279e4f387ea8f971f2c3f54987930e1faa4c6c98d0fd5074e0e987ea839b07343f541c983921faa0e8c1d10fd50d2e1a587ea8a9315243f5454d8a9a1faa2a1c5430fd511d623a87ea839f073c3f545b78b6e1faa2dec5bd0fd5133e26787ea89a7134c3f544d589aa1faa268c4d10fd5131e26387ea899b13343f541d78942075a2a9c4a10aa5076625081d8896f12dc3f544b189621faa257c4af0fd512ce25987ea895b12b43f545478a8e1faa0b7c4a102dd11de250847688e711cc3f5446d88da1faa1a6c4a10699155e25085568ee30f7c3b84821906a20845134a758806298a535c42d123d29460c88a50906f144c31b8911106d28162e68a04907f16ec2ec883e8e2f1d4438b8a6a949720ac4854a3f88162212515c62f109a065427f498f8b96263a505c27b053928261d6807709ce15dc50588de9253005c51f47258a1a1c92469c25b030d213e2e9884e900303840a380f88fd71fac1ef88008297052c08d48b9881a21fa42fc18914e920f617b88b88bdf0b4441e85ee8e23209c388818911a518a60a68a4a84ff02ac13f44c988da13221c1c4e114550d162e98211141100ce01983830689165e00b827b0ba6163a1a9c4cf0b2e23d219ec18504b60a8c42f822882cf104c30f8a80803f007c41940958ba60b4445d8103020a18a200fc51306a5000653c801f05e622cc38f88bb0c0602540b38000866b0cf419a8928951706cc36e49b78a2a08a41bb84928a3326dc411858b0a31262e2e9898a83cf06140f34a89882e17b43a880b910560f3a543c5cd0b1d27e630d89b287d30f941f489f890f321e41514a858e2a20ca541c5550b852a0628685f494ff1d043e24a7d8d921b8a4a5c819104e252a4c4c3ad0aed181617b82d102561812297c52f131129ee13d883491530a2c4544a518a26221c3a9874d0d5a1c4c528829c878b003c23a83c494f30bd416782390c051f662db87d894ef0a8c389858b147929d60a684130a2617342f987530cf21a6c3ab882514e7082412a822494e30d941b6852a94c3096c5304a6f84f21a9a536c6010c0e08cc4e540ed851603b2469c51311a527ae09b80f2928f06a426d820282db05ac0b682bc8dcb04bc37243938726251c29f493f852a24fa421c843103520a6442882d10510e161c28528832b06544f54a6b8bda160c51e48df875a237a1bdc11b06f617ca204c4090e091ebe13c827b0f5d196e104865a94d301741ae4a6789c62072532c52109b215ca27cc27b1239092627c82490aa5298e1da83ca94c313040c481e682f705ec52fc1b70ec1297620681169333048c4cc48ab8fa21dbc3ed856106e22132076c0ed1155086e27c821a94b70a1c10688ba94b308f43014a57831e0a9252ac6270df205fc14e449f866e127a529c2af0562070c0e0890694a3162c2484a4f8ff202dc5224a4d8b8e19a245cc5d3020610cc45c82d0823b0d041c5811d07a1292e05b88fb91f60a92078c3d501e20fe224fc521093d27b606880cb002927a628b85050dbd263e20183b5126d17a60c885e8931311a4251484b8b56212a2f4c51313d911be23785e890df00dc19045b58e661c0c437429f8b6a0a7a253c041007e129a09cc0a50b2a04e21b4c12701320da2090c121024a161c15848f1908e1abc095812711720ac22dfc25b0b7d006601d80188f8316b4478436f93120dba3a1c6190f8116fe25e8742803301fc00c431f863e263a0aec5bf02b9036625d80d88e1b005c38648f1897a27a23fcc61b11e1165e2cb87f88abf005c2af46e5802e1b9236ec0170db9228e2dd88a2840b16fc102429f8b7e200213fc27f053d011602280ef00f5292614182b091b3170446c47558eaa15aa39fc2790e7d291e18c831f0915291641682a4948715dc2bc851b0aad287601481fa84c7139c131873b039607f239dc4e704c61cec03d46db8b821b6c50e431b86360c7c251491b8a6612ec48d4a318a1a) (ReplayFast.packedGroup 6 0x138428e81ff027e01642c98883002a126c4a1833709ea14a243ec803100e143449c84f710111cee0a084f68dd327b44d0444d8f8a11343cc403582ee1ba401a8a1c889b11343f74715860e231430a89228c2f1eb413d82a3016e1eea22cc7fd0f5a279413d8017101215643b787d1100e115430b89d708b2119c3a380bb01561ad44238627108618140f346eb8d561aa4415881f13dd185e3fe8559100e26d422a848d0e2a204a28ec5a1035605da09cc5250a3a004209ac075026a04e201bc7eb006e1cea1d8c107020618ca124c2490b76185c1d885e1043d00c601886ea8a33171c47f438784f623da0a1c071070e050a22fc417129511663d689e5100e26d436044559012186440344499006187440443a98cda043a1b1c47503921f020a1c3650752117c0a18448835706ac5404089811211620afc11d13010226044845481a3057c18b40cb819603441b143c18a26146218ec1cf06390e260488579071201c20abc157062d0a3e14783c085070a0c52482af01be06d4312485f8c3e217a2c3c40b017e240c2c382a11215217e165840b017e062c28387171496240a426c2cb0fb914660c88518905f005c4894187830e277c1ab482589c221f240bc5c1118a24bc496446f835211ba011c02300420a9235ec4210bf518fe40b87e08adb187c40c454f8c9a1f8a1bec49706fa15ca24cc30701d60aea126c4990aea093435e44a18a9e15b2203c2730941025642386b50b8e1864285818904b6130447e89af12da15f44ca817d136e124c2eb858b0b12020c4b9801d0c0a1dac31f8095020a101c2ff83f6820b04140838652902f18bc3f1435582ae058403d407980f22602122c3550489157e30d855e8aaf15dc2bc84f30aad19361ef87de8c5f138c2e185b30fbd16462e6882e8abf104c30444df8b9a007a054c1050152045a1dec1490c5d0cee19d8999077a0042116c3310d920d020cec49709320ca40bc864d079d04762c8807909be04740ce819f0459067608e8817033a08b603c822d023a17742ed859909ba157c24b801110dd205e08e85dd0bb627c42afc079045a16642af407980f21f123ebc7d7137907ae3eb81ea8f971f5c51545a78fae169a3d3c7d710bd1b7e3eb8a6c812b1f5c04a46d98fae1e9a33bc7d713d1194e3eb8816884b1f5c21243698fae0da217ec7d705f900663eb80188c9f1f5c4e5431f8fae0c7a12fc7d704bd19163eb8a148c7f1f5c4e644ed8fae13b231ac7d7133510163eb840481bb1f5c06e46338fae2132031c7d700c518be3eb897c86c31f5c1b046238fae188a316c7d70c59177e3eb86768a4f1f5c36f44a98fae18ca1cbc7d70ca50d5e3eb864e80e71f5c03943478fae18d21a0c7d70db1079e3eb862e830f1f5c483416b8fae18fa074c7d71049034e4e787e280f30d040ed80d305c608b408e817911d617742ed85df05d20b9c4f889e50fc61eb43c7827b01860a8c35186af00f227643db890f0f9501e6171811d05ce176c2ee834103b627c411687cb01a60b8c3d685df13ca09ec08e817905d21e3c3f180c305461a8c38d85db0bba0d040ed82e713e208b447585d9030e005c2cd8599066e1ef424b8803097214cc0f381b302d612a403c834701d21fba0f3c59d11b21fba0c3c0d305c61eb42ef89e504f604740bc82e90f1e1f8c06182a30d5218e435186b505ce1e842ed85dd0682076c4f8822d11d616442ce85990f121f5c165827b0ede1f4419b87bd092e200c25c825b03ce061c0f681b3036e014415e82ed012905ae0b581d686830d043cc41af800a003c0d74341947208b42cc8337146908b62ed85dd023a12542928011045a0e5c47688ca845b04742c885dd0bb6149400480130a4e0a640d784df13ed04762ee85db0b32047411685250022004c004832109ba126a116c11d0b32191208ec5dd0b3227dc51c83370939034e2ed85dd068216645268a650bb617741a08599093a294c2cd822d001e067c009842307a20f9c1ab811d01a5294e2ee85db0b3600d4004842307a108b62ee859b0bb613742cc8341093a294c51c842306c60f441ab80cb071608b40d74a658bba13744fb4a5389c2176c2ee83410b32293624b83e50bba27da4f8c01313e114be21b87d70dfe1bf43638677069214ba509c15700f5031e0d480c683d712f40f544258b5a294a08ec425023920de0c288368e2f141c38b45ef8b9a17ba421c5d314f118162e9860482470b1c421412182460482478c5ab11e1262e2d5898a909f16ac42749a5874e299239fc2c70e7d1d2e30c8a4c889716a440443ef88960fba0b1c44b02c510ae225842a872b112c1ca44458896111222fc45f0e9505860b0874a82af055c3a5441b88361d2a0afc15f0e950f5e1eb874a87b70f6c3a543eb87d61d2a1d7c3af0e950eae1d5874a887b10f43a5443988721d2a1d4c3a90e951086210874a82b7056c3a543e387c61d2a463c543118d266628e88ae8fb714943e547c18b7a0d2c25944d389a6170a341c7330d061f023ebc7d707be1f6a425c2f3109524064cc8a129033141c260818b0a3118de4888636800309ec2e68017110a20a430487470d5e1ad44238000863b0a7c32b416988c6144c2e684171032269448085f300161c741978753063a08340c081689033209c40c8417001912de29684b69503138446e4a6985022a1a2b6c65d0ad9)) (q (ReplayFast.packedGroup 6 0x28440189490116251c53888de81d71f1400787990612029400281cb0516229c03d8137062d01763f787c50612017403a8799001e03b40cc826280bb01d43e2800f089a1e6418482e3014a00140e580350bfa071c42b87891006092405080ed0db601740cc8a250972035e40386e90fc6200c30f80d7147e280a06bc40b0c3e1f443a387530e9a1d4438d86790de61c2c01c80a701922434531814d13a215fc52e880d025614ba01cc74d0de61d4c33c82e10f1e02e40a6803881431f14007844d0f320c241718807014a00140e580350c3e0a2c453885712a602844f285cd01ae22a43fe40d7935a05e44d040a18142228a007c79910ae113405287c5000a003c047ca410fc500c6033803080e328043a5400f8f5a071c0e581b30f12003c40380711006023c404845501ae02fc3b787d1131e03ac3c782e50f42143c28685c7017e04a41c38a0505ee1b043a3874d0e9e063c0bf88470de625a4077841501e60d0432986c90666265a079c469068903be05685d1086903ae05f8417122e14643fe81790571035e40184551012201c3d6809f805a1f72047c071001e201c3c487ad017e072c184880309ee0c5c216814502a60d543c7840b0c3e252c384883880e3003c40387ad039601c44a4883102a601ec3c7808f04c605e40f98a0f071d01c6404800f100e1e243d680bf078e072c04f840b0c3601c418b814502a624d44a585190f1e035c3f787530e9a1c240bc86db0cf21bcc45c8039073a07e42ab409f86aa01c418b400f878e1eb43c4800f05d2035c27381cb013e16ec4a4883f0bb20e64047857913ea10fc3f7409f817e0b744f282e70f42139c0e5880900e2290c18b808f00f604dc09d809f0ffa147c126819b052a04d204fc4630322248435187ef0b2e17041d9835107a901c620388c4801f27f41e381cb001e0c242ec887b006a0ba44aa855306ce0db4215888a801f1eb44018789001e0bb403886db0fdd01c605f87c301d61ff2007c7890396003a01ac14314260c5a007c7ad1012200c00788c500f603cc0ab400f8f5a02fc07787fd09c21f0c40485d304f6200c03e805d059a05e40d287a101e60a8c0b083ab0d460ba404886b50f1e01c416888bb06ca0d9c08381030412084445540058f8a029422688570f121e6408887ad000a034c00780350602279404f815b01de1ff4270871481e711240168755124d03be40187ad01d70e1c3d2409f8602231403e83090e2a249402e84b909c2200c0fd89b502f2116201ac9fb057900c60348104801f044400287ad10ae034c3cc80a5001e1132014c19110f1003e0bb89d30522279428e805909ce1ff40fd880303460e1c3d0400582221e643e280a5089a215c3c48029100e00c415d80f3000a0a541498177001e03bc4e18035062e109c0b18420801f0a5409f82ba800b0aec40b831713d603ac15d809f001e001415e859303de0b9c0d888af0a4a0cea0f7c4e103e903ce3c480310576201c03a805d03f6080427081ef057a17040798005001e07d617381b083df0a541ec80f28287058418b4031900e1eb44628031124a1eb418089e5061220244038803089200b40b6875d0d5a1aec3d2830113ca0c2440488c500fa0bb4403876f0fa21eec13d80b714ae1f5a018c30113ca0c24462816105d20b9c3c787a1016e01740fd82010062200c1c387fd023a125435e4031875e024401883d7028500a608887ad0f321f14052844d10ae00a40fa82ed118a0c2418083e30f4207dc20981ee83ef1e84134807d13ca09ec40485c702ee17ac00b876f0c3622143a386b5108e181416788430c0613bc3f780730e4e0b0c34a8215064907d601487a113f60af43e3817683df0b943c7413f93d60c5a094c89d140900a609487fd0fde08842f585c105860eec32b819b13ca07f40fd84db1006143409f88130e8e211c0b682bb0db60af40778029068608ac2d0807b093a0f441c284f509e609420b6c2ed0612249c404413f8bd6187c22a8309027d04a63d683c7002e1e243b787d108c6144c3f785c10cae279413d85cd02da1c3c38c87130d6a163c356874d12e217cc05b80bb01560fd4494867d0cde22c4106812882db1eb40c8846308f2088424684b903fa274c38a816d0361056e49288c4827f0c5c0ad82ea822304440cc82c30fdd0446052879901d707ec1ad81fc814b1f1422688570f121e6413882670c2a098413788030f4207fc09f81c703ea07bc0fb82e30f5a0adc3fe851d057e00541cd80eb0b261654441882513ee044405282e901ad0afe183834f0a3a047419f838303560d341ae852513ee164c2cf839508720afc20d813d827a0fe209fc79910ae11340ff8615060e099c3d0827110061e2424c82bb028204f417187ad056e1ff4270851d023a066c09f8595110627dc2fc83f8856f0a6451381910e320b74356861713c907fe0ff88090c2a0c1c130880704ce1e84138880304a60adc3fe84bb066e229c451828b13ca1eb42e6887d032210ec21e4337860e1cea15bc3070b76147439d82be83ff1854183827104c2094c0ff8877057607bc15b87fd05730d3c3f742b7900e246c40141ff900e09c440186190a66099c3d0850d0c2a0c1c12980eb01de04f41a681ff038e07bc15b82b9002a1d0c3fe886d07060e742b48735104e0dfc29485e7140a27920ffc0eb100e200c48d87fd0336) (ReplayFast.packedGroup 6 0xa4e2c4847b079908ce1198566832f088c219819685230b6c0b442858a1e05a2137c1850c1105b60b68168810b054404280fc84db02dc0b4415b84f617340ad426b882e030c31b426984b606141e9426785c205a2118c9e50316282a0fdc1fb0ace08c411986dc84c7139c4c442618c3216fa122c04104b225ea11bc279136506fe0df8654825f04bc21b422f8c3621320eec0bf082e0f3c41d873e808f12a433b404189c62a0c02085590e820f940ee87e711120fb430d804704c608bc39c82370d0e092c1658796846f0b6c3c6422f817e186c20583ed12d620a41258796808f15641f281dd0fce2224271804107da299c3d5822112ba132c02382370f0608bc3c6423785c21d02117c61b0b8e102c0a680b90ff21d2449b845f131e1da43e487470ea61d3421985890e121d6433c86f301ae046c1e7837301060e9436c86e10a7214143408347046e180a020c7e7008208bc12288890fd109163a084cb14ce135c467811d1302147c2c982e9092e0fa4122422f80821ffc4f187f0808301041f2862e80831cb413380410e8209843a081610532132c3a083ed09c622244ae8791045e1d041748744845f064405f814d081a21cc47d805b0d56012c332863b07ba297408d812700ce01943cb816b04e208bc0d8426780820fb43bb84e50b661e0a020c04104c70fb4444878284c30b8c3d54041911228343d585590996138c4ae83e503ba01043d9420185c61cb20f5c2210f5506c60d88200808302fc4528041031607aa01bc07511be1fac01b8a1e84b3187c0ff4097812e19ea127c24b000902c61db80b1079508860ec8740835f08840d7408b84d6022a126c22114e1086e110821a84930884435423d844214a211dc2210a5501be110806e8433088410c421d84420872115c22105d506ee028825882871c6c4c882550376050c32d421f87ca077210ac3ed100507fe127880283fb1f9c40141fb847a08fc36e41f982621b920fbc6af108e1c7c30181b3096d07963c481e503eb13444ae41e58f1221143c485c303ca1e243c383e50efe0b7417182e705d21df43bc808b0eea1e041c341ef84b622b20f2c4dd0f0900a613d802883c714841be41ad835a131c46e413385de06fc36e4121908e1abc21982fb132623c4090813283bb18bc3f041cf89721c8a008c1bd09721c8c00881dd03c620240e7808b03ca1eb43e282e705ca201c3c781f1145107963e281cf03b30b7c04541cf839e00440f281e103ba078c01f81d90f5a1ff440487c50fa207d43c782e305ae201c4f2851303ee1e241f5861b082607ba0fbc7ef07b21f8c1ed80b90816186c0a6894b0cca03f20fac7ad05c21f120f9c5c70a2617ca0ecc1cf0ffa1304401801110121f143e881e103ba078c25c81bd036600fc13c81f3100e1fbc3e0834b0b461664258852d07b21f8c1ed81d907f6107c3c7883501861a8c35586b5108e18ec4fe85ab05e6174c01a898b0c16114408d41d98f8a1f442fd82e905ba13f4399878f13ca1a8c35482f30d6a1a640ec41f38ffa09e44d9861b145107c613c855e83df0bcc2fa87470ea61ad434d81d9806a08a20e7c479037a06cc46b41cb87d61e220adc50d135100460ad81ca8013004c00480110645072e0de81b3039611e446b405d8a1a017448441cb82b606f40e581b30972130440187d90b32279c25087c48397056c3fe41c784b628c20d8c89903b1069e3d587ac834b0a0417988ba81132584044835683470394223865f08d606dc36889828343102c2f6419b84da022a0c7c2d9011505fe50c82a282db0b9404541698e8a1e3a0b0c2e70115056e25c881c82af02dc4394153885e27220a2c3b50ca5050e11f823a827f174c1688a5b020904ee12e88c0826f166c2ed85dd00060f4209ac2990b5e1e22095c29902531e8c3c44111800a1eda079c191092503be2e9884a81db259c32940eb82d60be421240c982920bec06440d7882621fa064c0e111e210cc09940218662008400d80fc814b0a144e340a1823a282204dc1cf09aa1c5204ac1b3129a073a049c4d506c5022e3cf83df0f4101c60de882e80bb20b423840578e961d1c3a9874d0d361c4c04a403981360ee201ac06700ca003e14087d6800b1e6422680a50f8a00140e5800f006a202401c835500ae05e40d081f103e606a40d387fd10d223cc18b8803118a0b841d7838880af1f143cc8005039600d400781c703661134171880705161fbc40b80751012015c1a787fc80af01c402b40398fde003c3e28869006a202402e89e50ba6003c14587990f8a205c03e844d089600140e381b310ae1e243b787d10c3600e40bc81a1035206643d087fd012603b444384630a260bb43a3874d108e1d843898965123e180c248842f0a7614e40f38633065a189a01cc61b0516205c03a86e90fc6102c49a8747108e00e436d816d00af098c40140398c36102c49a87510e161d343798747108e1c6c35a85d300fa1dbc3e88057144a00e425c80a7019224dc4e888b90b1a162419388430fe6129202ec00f05ae1f1201ac00f0f3200140e381cb03661f14052844d10ae1e2418480eb00ba03b436d819900ae289425c830905c6201c37487e3006a0a2c2fe876f05be226c3d082d70f1e279405c80d702d2251c3fe405d81d6017403a87c5001e1e64052800503960c2401a82e3088a0b5c16f836d043e)))) (q (q (q (ReplayFast.packedGroup 6 0x192436486f9066205620e9c7e71451073618a893c81170f5c04541c189de14fa0b8c4cd095d0276057809c82830ab4139805f0622050416a405f84e6017a073c4cd087e25e409b40d181a208ac073889482bf07043b041558606109a0a1c035070103de0a187fc8097012c07b409b81360e620a1c3df0fd1050610d82bc827b0c241568426826f0f4c1eb8033001203c2074c2ef0c6a277407440f187ae109a007c2f3001e0cb416c406f902a01ba048c7530e9a1ab4037c713128101860c8887480bf0ab421c40458b22063a021c3e30fc500de1f5812880670c34185807a805f076c002402b855a0c24214400987a616641e883cd001212b2013c3d1079a1582001c00307a623ac1eb8427061a1974185843f00f5000e26681710006239c0138041072a15842ed85fa804f000c0b8815f05c6058416e84cd00820db4013865d087e15dc03d802b06a212c40d981cd066d00ae0e9898d060a0872013c5dd02e201040158027077e1fba015c02b077e1142015c45108821b5a013c1410279000e0b8854300060e9c2b7802700821582001c00307b21142001c041068600cc1a980030ae217dc29185490a8605c40af82e302c20b7426682df008200dc01789ff00be00ac124402f87de00bc2de82968067010400185710bee148c27e85490a8614b40b8815f099a0b7c2b083f1008a01f4030803305c60df40b082dd05be01042ac87d10ede1ff43f189e5034e1e6417483550186050c13d8017026a03740a686a30d56204447781df10561024120403380ea05540218033012101860208342808b0d0c42a802f80f60fbc2de83bf0882011407840038a8605c402080030ac2009e2ee85fa800713340b0837d02e2150c1b1844900061524161815f05c60b74020855906861fbc496802700de091c19483e10ffa1f8c4f281a70f321edc17482f51125009e19c838b004e0d72001c5fb0bba04dc001806106ba00241c5802f00dd05c626680410bf20e2410c8171118e28ea10cc26504a105c61c4816105ba01040b88219075228ea0b8c389083a108c26680130a860ea40b8835109610e26171837d05ba01041c487f7098a05e419483fb0fc627940d380c3143224821c4c2e300820fec1be816105ba133416f855908a20d2c1f082e90ffa1f8c4f281a7029a0c8c127856b04f6064427c89150c621aac1d9804b0cca1c2441580f9079e036c19486d706ba10b41c4445592be0d72228c0410fdd011602286d682e711d40b943378ffa1e644f287b7066e069a226c2f30d6a211c42181a514b6262c10886250a79112e13c82a28893133c4704443881a0df221fc4cd131110f621680db0dad05660c588b702b110ee296853304e610e61888426886b09643ee442f8a16064437586f082c70fa421341138226058a115c1130455035608980d480df044c037442b8c1a23a2214c61111d1109e30788e88843184c474441f8a9a23a2186c30d11d10c2e18588e8862b0c544744407887e23a21fcc44311d10c0e18188e886130c2447443e98a9623a21edc54511d10f5e2a388e886230c4447443d38b6e23a21e8c5e311d10f362f088e8879716e447442ad8b7623a2139c5e511d102260928088824316ac090403784e600da141c2ad0505071e25f81c6877709ec41042c7858e1dc21c0c40d07010ee6020842886ff17541bf422d863208b20f7c4c103dd0ec63ce87be87070b2c1c14071858a01c2131c27304c506b623681ac875f136c23743ad84e6237a1d5c4d9093d093e14c824e8627010418943a98a3613ea1cdc5c1127d0e6614588f4872b01044fa434584420d1212cc04104b1032e06586ec856b12fc3db87e3034e030c15a437b88320dea1c7c76f00821db21c4c39d08ad0ba63c480410f0d0b963e880410f9d05a63f180d3081616420a1c5890b16058417481910aa205a203cc1170712046a018c27b002e010416f81db0fa21dbc3c48135016e05341c186a30d561aa435a8a5f0c7618e440f803100f21ff425e8463132a256428a81bb028613f4074888b0bf6100447485c505ca18ca018c7d10ede0fec51d8117023613ac018438980ce04120f9c191121220b40f942b584f227640c2825b05690e0605c814d023508f61c0823c807b00f401f882f0ec50e1600b85cd04f625d21c1c0b712650a1e0d387b70f46206a0a5c281006a052c3eb41e18312119c106828702fa19640f082248513079c319862704220a24466403380660d7217ac011066d0b9e0a680b9151224ec19486650e1203f440580d68483211c2e9837f048218cc1c882e68483095410482f504810dfe2818a1a86cf14341b3437d85d205a21b3ca4513ad0d961d4840486c70eb42bd435b8f1204d41ee4355834e16bc0ab434f83b2069a1a2c1d90f890d0e1a587ee86770f9c3c44337858a1ccc381871e831f063c4f24325932a194a0fbc5950b3e174c0fb42e185c2282a13fc27f054a02ec52a42518a9215d210ec21d04a10c8e05c80b70f510c1e16e8a7e849f010409a82cb049d0bae10682110ca50b9e17b860a85cb0bdc16c42e18d461ad40d242df808228a2127c24f0f450b6e232850309190b6616782d104120ec2161c59d0bf509b6174826d10350afe3cc82bb808207fa067c0cf02d10ae61f2879481a3197406840478b9a1ae43a682cf05a217cc10481070206011a15bc96f0f31) (ReplayFast.packedGroup 6 0x74c00188030a16130442b8789026a053405b835500de1aac35486750d2e20ac31c881f04d2234c0be8a3d01e626542c48307129e2794116840100f102ee285819101fe1aa440f8a3d0b1218e453081b90982265412d89850d4609e403786970452019c13487570d72208c10e810505da0bc42148289085a10041fb401994fe03dc0e9800d034e0164010885700320f4c43040b180820ba440282cb086a0f943f0401983b60f4c3e8876f100e1e2409a801913ca09cc18180f11006217c0ef40198a26076c09a87890ede1f440c881690b9a29ec1e386a30d5220540ef8699103e1d3440181e1102617cc1eb83ff081e114c07382530cba08a4112811f0412084400c852711620a6a02cc0f7034e06440e98059017602c43cc82bf0f360fb4285841302ce1ddc3a9814d016e1ab433c836b058e0a8c08b89e50f2609dc0808140816300344e281a700b202ec42b80f703a6201c00281110252104c13c80b1054d02ee02c80f7034e064453f81d301761e643cd8259052227941f687770ff60ae205dc00d138a016407b81a7032229fc403851310ae02ac40a874d0162204c14240b1900e003453f81d30c3e200c04ac3d704e2039a02cc00d07a621840d38111004203dc42b878903a6001409487d10ede023c0ab86ab0e1620ac31d86670d461abc13c80b7029a10341c08a5d11de02cc062880112ce0194043816b0cda1894099810e801b03dc0e98a7f10ae003404a8059016207fc05d80e902771cb440340ed87ca153a074ca8502cd02ee53f8267001902c60ff8a03056e099c0588851029a12ec28584630fa21dbc40381110c3e059c20985cd05021d1c3a9874f135a1c6c33c869d0302064c40780a9027603a431285ef02060d5a058c8510f11016604a800d14fe074c07b8041100e016413382ad1405016653f800d14060254020880703a629fc00682b704e2099c20988570ab20ba40a681110b5a03dc289838f05ca118c2e685f30e8e1d4c5348679076604f43f1805907a20f342b0837109ce0e9c4bc80bb0af10166006804101ee074c53f846310ae15641748095100e044413384130a2617342f985ad0e8e29a41d987510e16074c53f82b704e2099c0a68041000a139c07683e907b606c40588059051a16941e587ee827b104c0a685130b9a17cc3a9867901521d44385874d0de61d1c2ac838f05ca02e453a8977070210244ce832f00ca03b417582470a5a1a04177863281db09c427382630aee00cc1ce88e50841037e1408635084902ee06586ed0a5a0594053837f00f102c60b7847702ea24c204aca7f05c60032038c40d017202c4076400d90ae29fc0e980f7034e003425e8071012a02ec06f8a270e321c4c356874d0706059c3c540bb83b6201c09a8413106d025625e80bb0aaa037c2858a2711a21c64389868d0e9a1cdc04a82cb077629844f281b304e605544ea852d0f7209640f74095812a1e2a06fc0410f0e20141658259078102ee0ed8807026a144c4ac827b050901c600681a710ae29fc0e980f711d6008403880bb144e234438c86ad0706094205dc041034e12f4231878705ca0e3c1c1814d016e1a8c35586a90c76207c4ca895709fa145416e85fb13ca0fec0bd807880e323ac25e81db0322005c231876f0f1204d41c186a30d521abc38d8639103e06ec4ca8957144e14544018071049204f429684a5036e27f43c483830d5618ec05b814d0ede1f44018807908861f8a038c5b50d0601c411f812d072500861be8a7e801b03dc0d38a7f03a600343cc82bf0a16289c389874d00421e6c0b3809581760a12010c1a701ee003415f8a7f10ae1ddc1be82dd04d5003607b81a70322005c42b8a7f03a6058c010800d0aaa0aec25d8a270e1e1c64389871b0d5a1d340b3878b016e0e1c15289e5140e275421d8094801b069c0c88463100e1e2405585130826053405b86ab0d52205431d882b103e1d3408d800d092217cc0338069078e090205dc259102500860d38191004207fc51387190d5a2144055c1a70222001409489088043069c0c884630ab201041c782e90222201c00281290a26242435186ab0d522054333882b103e1d34248800d078e008405580bb050a17342f9840f02be1882010c285002e204c534836b07ea103c22981230042037c365867a801b034c3f1840b0019058e42b8a7f03a6058c07b426b816e0e1c4f24163834e058c0ff8851022209e400281291041070e0d381110252034c3784163834e010408880050252290413c855905d20e3c172804111d6064400b846301a61f8c22586a30d561abc41587ef0812259c1e5816304d610ac214852d05da0c0c01982af0562279403e81c301c20dfc319416391d60c2c0b142bd85c629fa156c41309bd036e1338a7e8097036c0254115844e045416940878c821bf402a8437010e115a14bc3f90851061e0b5818684d7101c1fc8395075a01ea128c2510ef509961e983bf080e0d2c1ea4251855a0792124c7b700821ed210dc16114fd011e2e686b10d661a7c02382cf0832086a123c5130502173405c8417008e17cc37987470d6a0b3c108870505b109062e585c904590876285818900de208c35c8697059e09a410dc21105b1017e1eb805f0455066e0cd83d701cd08664df818b0982141c13541df8a260644260825b00c201bc495869700a2013c114837900d6)) (q (ReplayFast.packedGroup 6 0x279417980a9061e00d452d811b016a00c43158463012e29a2005c0090b5603dc014861b0042221c3a8870b0e9a1bcc3a986790e8e211c3a7841310ae0ba40a685c70a260e3c17280b90dea0e0445c83fd015a049400584090b12019c03283a50db21b8c3708627068e060410781be806316ac1c782e513ca0a04226402994fe01d400e400f8012003c07b402181b6007200fc4ef027d007615d80090042171c07b8513034e007401481db0062007c1748355102a1d344318042803f002453f8803034e007401080290062007c2e385eb01ee00e412482790046010a01cc29f01a20c04115403180121fe43a986ad0706160200fc0090b8e03dc419801f0e32104c3568383039500a600480210b8e03dc00e81a703220444002827900461f8c01481290abe0f8a014c1a7003a00840888279001203dc2e3885b0047144c0618863105a1bea010c2bb004201640d3801d01ee064453f88030fc6000c16e89e5004621740184023834e01640048a7f00420b744f2827b0ba603dc401800308c61f8c16f801d071e0b94088800505e60f9c1748129016e09b40a6870d0d461aac35a85970c76069401a82d10422046c083841100720d02010c0590576069c00e838f05ca29fc40182df000600844fe80f7097a118c06181910012248401486a30d520cac197817b0b2e1d9440f83b70649008607b880305be069c00e800914fe000c20680c303220b94088800504f2112c35186ab0d5e199c31d885705d228844008381018a18a403280ea803b011410f8045034e008400e87e307c603dc28981db03220e3c17280090c36221c3a986ad0d3621741748135120a09fc4fc8a5114f61a4c13e80230c420d7c1bb8229044e095410b4045808a069c00e80210fce002411783ed05d101160d38021003a28a401bc009045e1602010ca7f06fa016200ec2bb003a010c00e81a70042016415d8111000a00dc0048a7f01ee0b940f98403082a0a1407b819104f20a7435186af00120bcc45982e1128a084404c8127021619cc293401d834e008402c80090576044413c800501ee27e400cc857025100361e583d1080e10a2004c009068a069c4508019001229fc0e980f7001a0114165856d1142003405b801903a6053407b8a7f00120114165818f071e0b940e9801901ee062c15286ab0c76219c2098117102a1d34354881f0d4617ac0048a7f0b9a24642c8837b04b226d4280805f0336118c247801d00c1011605b841301ea015428384710ea61ab416381110aaa01145118079031e104c28384710ea61ab41638111016e053433c8867022e1d1c00b8385133a041c517807080f3092c3af40718826141c238874f0d3a1d1c38d861f03ea118c1ba82350102097a02ac0f5057607fc002824f00a9018638d801704f6041c08285df036e196410987290382129202ac0b705760b9440182bf04920a1c35186ab102a18ec3a6818f016e05344338413022e09e400b85cd01521644083837b09fa140404585df0c5a118c3208a690cf623bc062807f00a9017e0048a7f01ee12f40cd403f87d215d200cc13b0012086a006ca7f02da0026004803f04b603dc260850b031200340e980190c3e017c20981670e22244435087170e8e1d4c3a686890e6a0e841cf882b0d6a1a6c38981ef044a08a45238a3d09fe124c0be823900ce160c2c485410e561ca439886c90c861a442ef86bf0662085c083894f05a20fdc029843103da07a415582fe803329fc00c800d07a62184434403f83fe03dc03c851300c20ba41c782e50012062400c800d07a629fc0e9804107ae00fc4f285cd00e21f8c046805f082605342f989110e8e1d4c3a686b50cf21a6c38980a90eae07844ab87a70b1202d408a86270412079c08182d1023204c403483f7063d023600c800d07ae29fc00483d303a603dc25c80e70cba09d4186813701e20e9c2cd85730dda032c05380cf02ca1e9a038c3d307ae00fc4f285cd0a2606241dc85f301ce1d1c3a9874d04a61a6c3798713079208940f0832f06560844038826680f3006453f807585c60162030c2150082215202cc80700822012004c059001a074c07b800903fe017c42b82b700c2142c4e288070f12059c3a9874d0ea218f4379870b09aa023c025c14d082602e437a889713c20f3c1d9839d0fde10b4194834b0dae012c1ae40618c3e2714403405f81b60062004c01914fe0adc02c800d07a6074c02083d7099e09c42ba89790aee0934004823b026e0234215847300ea080c222828f0331016615e8018807f09cc0aa401983a603dc0d380590032017c020803f07da02c403082cb0f16086444040618982096c2858191012201bc0b386970ee61f543c582690452055c03386ab0d520f94415881f0fca05f44ca8070807f01640d38061007e0b2c1628250807f017c47581a70032016407b8191002e00341e981d30576142c12d84c100de208c34b82690eae08a41128067060e2794118827b041a084410486a30d5225d431c881f14c228f401f85890176087408285a7038a04b4342809d0c4901861f6805f803201640ed81a700f2201c0308135034e016400c8079100e01844ec80f7001a03d402f8219011d01860e9841301ee144c00683d314fe0184260880307ae039c32e830d01e2171413985f3105a08c203cc76f0fa2069c00c805903b603dc0c8800d14fe) (ReplayFast.packedGroup 6 0x18c4280847d0d621d6401882f9066900c620580f704f2031400485ab0c36171c1958031030612240d087470b1e02940a240318816186c2e386a50c621994384875912020dba012c025134625dc24282a0804b121c241858680470094011872c804b201c011ca7f00160582010ca7f001f05b4005c00f07ca003c01880f70016142c00480210b8e186433487470ea61d343a78751108e1a6c34687130d3a1c2c01180250312096c26087570afa269c0be899503de08943e689b708c214b429b87d3036607a401d8057042e1f9c348841307220222012c00f0fce003c0048a7f0042008c1f685c7001603dc01886190cd21d4438587530cf218f43a3850b0826018415b809b07be092c3d981210fbe1f242098619029e211c2e388910dea1da40a680b9070216241da880d01fa019c3b5838d02d6082c34040238012171c00580f70c3219a43a7869d0e9a1c4c3a388470e36003c285853308c612ec2d489ad123625a425389ab063628cc245825d04460dcc33f83910fcd008600787e7001e276c0078a7f004208040d34021801216a407b800b0976118c299861d144e00e406c400f9482003c00485c7001603dc01886190cd21d3c34e874d0e261d4c34d87470ede1f4428587e30042062412d84c100ae23f43ab818d02fa07bc11289b705b614dc10b86930d2a189c367807306c204243fa83a2804300c400787e30012171c07b876f0fa204440108023034e0fac3c4802513ca0b5c53f40258172105c00485c7001603dc30c86690ea619e43a386b50e9a0bcc0a58247006a064c197804d0049008e13c8022804304443cc87e3001e00242e3800b01ee00c430c86690ea21c2c3a686f30ea618f43b787d10a16010c26a804b0b01003e53f880705c600dc1f18021006e201c53f89fd0016096c07b81a7001218744a880310fa21dbc1e3800f002e13040c481db0a1609ec1f38789026a02dc1aa868b00de0cf435486b90eb6019440f883d12e605f42d3400f81ee002c260825b0312142c16280ff04f2003c03781590d52030405786970c7209a44c28620806f069c010880714fe1f8c4fe80310fa21dbc06180f70016142c0c4825b006e1a5c1148067044a1d5c13486b9001209ec490820904221f5c35186ab05ee20ac1f98632801f03dc005850b0312096c01b86970452019c112875704d21ae42608009058a03fc13c868b1046056435186a9037206d43578639103e21044ca800f042e1a4c34a86910c86189c0398361080a014c0718109028e07e43284037902a29da010ca41100e29fc17180208053053420680b90cc61bbc38380fd079e212445c402194521e6400580f7034e00c4088827903221f8c06182a30d52207c51380090fde00a401681a70fc600840224031806e1f9c0048a7f001600c407b87d10ede017c031803114fe0444002833b01ea099c00580090c3203dc0d38129046d018e53f87e304ce1dbc3e88009006e002c01886190b8e03dc28581a7032219a43a9874d0e9e1ab434d87130d3a018c12d84c1031a05f44ca872503de015c4388225136e14dc041806b042e1a3c3234063834e06441f580aa806f00dc1f280370062018c1f6807101b6069a038c00b01ee130412d800904c2186428588190bd2175c16584610a5a27cc3c14063806e00c453f826700c3002c00486190b8e03dc0d381910cd226b43a986ad00c21e5404f886480c329fc1f686190496056c484836713ca0c743d880bf0ef500de0058009006203dc53f87d10ede00dc02fc057050900de01b803114fe044419d82670016002407b81a7005a09e44fc403794fe099c01b405593162792021c0090b561d3c34e874d0e261d1c423871b001618642e380f70a1614cc23184bb142e25a440785670aca054c0cb403781ee002c2858009006218642e387e303421d4c35681a7006e03dc0d3819110ae02aa018c0310fce0152018c03107ca0152018ca7f04ce00c402a804313b5011605f80f703220024005861d0a160aa4378842f0d461aac35483190d5e211c333882b103e1a7401e804480ab26e453f404592ce123404281fb00c6160c3224031806203dc00584bb039e008607b800b0976130425c8009005a03d40d38191002e187428587d10ede1f8c0698111000a070c3cc86a30d561aa440a87ef0d5e211c333882b0e16207c34e834b08120a4c010849106520cbc022805500be15a41ce844f08a9011600b861d008a01842ad83a10c02181c2e782f905f60bf2030c9670c3a15a422d85370a6205441de405f8a5a17fc54584b480ab10cc12b825d0aba0e440c3864f041e13c2022c61d04ba158c2ae845b02921b7a018c031113d010e07b81a70322005c004800b0c3a142c06c853308c6284401cc95107420e7c38782570e36211c47c84a70636054c1a4861d0d9a1b4c2ef84a90b9e10cc4b4403194fe0fb44dc40298b7a215c2698788801700a400581fc8053002c16f401f85020bcc0d2801f1315008642386af05e6213c45981f70879007631686530ce2043429a400b83fe215c174838f05ca29fc00e80290042002c50180f70012186c44387530d36144c0c487570e9a1c4c33c8747108e1ad4209814d03c220f405487a7016a18945398356801703dc00480290c36008444387530cf21d1c42386b510ae0ba4209814d00820e3c1728a7f003a04442d5800b05ae))) (q (q (ReplayFast.packedGroup 6 0xa4400582a902da1dbc3e888070f12069c4f28005081602fc16588db09f202cc02d85910d460ed433285050a2e19dc0bd86530cc2013c05e80fb02920392005c0010522023c1e3812902da1f444038789034e27943db840b017e005c3d787dd0b9a05a42b588b51376016c059861f0a0a145c3518589076a1ac438e862306c2177c35a85090e421cbc36684ed0692296425184ab002200c2001c59900a500064ed800312c628a440387c50006025c000800b061205741cd87ee8017000c0008267012e026c3f187f90e8e1d343f7800b108e1bcc1f0834b03a21e2400a894f0afe00b2001c7c5009a012c0008005008a000c16f880304b6069c04d87e30fa21dbc16e89e5003213f402b83f101ba072a00cc001000a076c025804500320194001808b053e026c037806b0bf600d420d803b10de05dc1e28204809b015402240038f8a215c0258001000a0114001880304b6069c0c2809b03b61f8c154806f0f12034c09a804d070610340a6862900ca1aac354807900a2013c333863b10561a6427e835b14ba253c11281271192081c1b4404d86fa0112025c7c502c2011642b88071452069c3e287890002001404d87e3109a08bc30f804c80330a7c14a81af011a01ac1e1809080270e9453e8038800328a4000896300320f4c000808b00de019403980450fde230c0318061083e004a022c1a700ba026c3f180c3081a1edc13c80190002012c02b87ef00de01d413280450126028c00a406180ca0d2c1df809c80bb000402ac37d0f8900663e2800105c60062025c4d500e201b40bc832902fd01162de83bf011900663db81a700021f1400188030c3a01bc032801913ca0bcc2e987ef0b7a0d2c06683e1025100663e282dd00031f1400c800100aa0d1403087ef00ca01bc03188c3013e011420f823d0095015600088070fde026c3f1840b0c361edc49a8747108e01bc03288c305ae14b402a400180321e6404d87e3100e102c3db806f034e0b1400083d3012a061407f805d0d46200c35783d7099a02040d986dd05da03c40448026812b201c00c80010f321edc0d382c501361f8c205819b1006187c0b680c31052063a026c0611005000600c87990f6e069c162827901361f8c403840b0c3609bc3db88070c3600643cc82c501361f8c20587d10ede000200cc09b0fc6201c205806f09aa006416b80210142099c02589e5009a13f419485cd0f1217cc05c874d0de625da00cc807014a006404a88030c3e069c04d87e30fba1602052c019100e171c30d81a709aa026c3f1840b0f6e01bc53789350fde1d1c2de80ef050902061e9806f07ae05c2030c06507ae039c0308275026d0136037804d010200840e4804b012e0c82050c02100e1027e2de806f00ca0d2c447806a813b01bc259817300de12cc0ea84ac80b3096430e8058800300040c7409b93b62902004c3ab001102661898008812f06b4004409182720022046c0a10011022e08e80088113078c0044085875e0022040c0c7001101e60ce800880eb06ac00440738fb60022038c4c9001101be236800880db2234004406b930e0022032c4c70011018e36a800880c32694004405f91960022005c00b11ad015e4fb800880a71ef4004404d90a60022025c49b001101160cf800880871364004403b867e002201cc00b066500d624b80088063002c26140238a3e0022010c1a9001100762708008801f1374004400b88f20026007800b004200d401180f70016003c01087e304421eac0e9801d0316002431f861d117d008e011800f004207d43f1402187ca00843c4800f10b9008601180f70016002453f81d9034e00c40c5802103a60b2c5278a3680630f940024023801e008c010800900161f8c11087ab0f62074c00e82c501ee062c0f880348047008c1f287b680470f940058a7f0062069c51b80090042074c3fc87530d5a0b1c1f2833a801f003c0114037933a068a007c1d3001600dc01c874104421eac0078245031d003e07b8037001600e411087ab0082086401c800f0e8100e653f885703a6102c004861b0b8e03dc0058789001e02e401c803b0ab217c422f87530e9a1c2433c86f311720e041e78083074a1b9c325832f00d900ee42b878903a603dc01b800b1006217c1a7403983a6002430d85c701ee144419589a2806f0f1c00e81d2806b0ec43f2403194fe002c0ec402d87360b041768a6a804b0b3440b401d803a0aec005822110ae008c0d3864d002e03dc283800b0442002430d85c71122068401680bf0e8e1d4c3a6874f0b0e268c27488470c7a1c4c34e848706320cac1da83b712b62404042876b0f9608cc301401d801229fc00580230c36171c42b80f70fc60444002840b0b56007428381a10e8e1d44423870b024a0d3c3f187890a0e06843a8870b133e102c3a686f3015a1d3c34e87130e8e1abc3b787d101a609e4095840912ce00940fd87ca803b29fc005834f03fe215c3c481110fc61dbc3e8802301a6093c01880230fc6102c07b88570f12044413c80c50012186c005876f0fa200042e386a701a60a642d58005134625dc28085110dde1bdc35680c90386060c23f897f003900c620580f704f2031400485ab0c36171c0188183091212040d0893b0e8e1d4c3a686b10cca1c243ac80a501921bcc22e81950c4a05440f38405066900c600485ab0816186c2e380f70b0e) (ReplayFast.packedGroup 5 0x2440180070552001416584bf030a0e0c059805b11f61aac16e871d0cca013c31d89e5006e0f72003c0010fc610343c481a7029a0c8c09487b7050e0ad402d827902461aac384891d11de038431d882b000d00261e580030116008c021800880171fbc520800300160aa42e081e5034e00143f180d3001a0004206814d0596076c3e8800302c20b74499818513ca016c05988fb0d461aac332804f02f618ec1ad899d088d0046000840d029a09e430e85330b62016c059891d02461aac38487590b0a0ed4070863b029e262c00c88bc801b0df4001400b82522904001816105ba0df43b787d10f12069c3db87e313ca09b417986a30d561ad431d81428007000c3f38a290007000c1f6800b0e5a000a005c0010006003c020800b04b2104c00881eb07be012454183e50b8e07fc28687df0f060b9c0068a2c8023000c1f2801107be1f7c3c182cb0869004600183e507be1f7c3c18797049610d2001c7ef07c2000a004c36300660a5c00840038fde000c4034007876a0e041e7806700d2021c36180388007002c00a800307b200243c48001051607642e082a902221f8c0068309039a238c1cd805f1342035400381d700ee090c0898316801b000405c84130c36071c3fc845f0ea61d3438486790de6035c1c083cf064e019c041801280130a2c00e80210049000e00a800b07b200243b787d10f121edc3cc82c90036187c30d81ff0796010c0ec82d713ca007c006809906c600441fc80030851007e000828105da00cc46a807d008d006e000800b0fc602e40de82c90b5a05343e8876f0036117c4c786b10e3a199438482b30ece26c407c880113a204bc37f86fd0e021b1c3138283072e0d24235823f0955006e000800b01720b240a684130b8e117c2f88359131e1d2435886650ea616341db8433121e1d9c33c88d500330d9452e400987b20054005801d00420b5c166876f0fa21e243db87e313ca006430f861b03fe00cc00680850012158200cc5cd01720534209873d10b21d244c7845f0e8e1d4c38487590d6a19e40ec88b9070226741b98067003e1adc01c4015802a0f6400c81a7026a1e243f187dd116a187c184800d10060264021836300220fe401580038006009a00cc02f002b0004005841302520f640d387810ede1f443c487b70fc605344dd828704f2077402d88ef0b0a0edc1da86ab102a048c358801b0c761d34070838106f6045c01c807f0d8a1b2433580df021d002e00583ed00161f9c133800b001e2a0c005872d02da002c3d583df07ca000402c8015038e1e5c12587830fba1f7a00ac0410fd9002e514885704ce002a008c65d007e01ea005c001011e)) (q (ReplayFast.packedGroup 2 0xf7c00783ed07ca001c0b0895d00121e5c0c2825b097e00343c087b313820002004c001000a0f7c1a6800f07da0f94003861d00122574125800d0f061e0401486af007a00443d9400981da0012003c2bb000b1fbc1f08a2900060b8c3f780010006002c1be8a410fc610343c48161034e005c0a683230fa2) (ReplayFast.packedGroup 0 0x29fc00182e3000a1f9c002800f1506000400287ab0006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h43 h58 h60 h92 h94 h100 h108 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4159 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1021 u92 92),Z2333,Z3232⟩,⟨(R u7 Z337 7),(R u57 Z1248 57),Z2551,Z3483⟩,⟨Z599,Z1580,Z2758,Z3754⟩,⟨Z871,(R u101 Z1937 101),(R u57 Z2922 57),Z3951⟩⟩,⟨⟨(R u1 Z44 1),Z1076,Z2367,Z3317⟩,⟨(R u65 Z424 65),(R Z1312 u58 58),Z2594,Z3545⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1692 65) 101),Z2791,Z3793⟩,⟨Z901,Z2031,(R u121 Z2943 121),(R Z4014 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1151,Z2421,Z3352⟩,⟨Z457,(R Z1391 u92 92),Z2660,Z3613⟩,⟨(R u71 Z749 71),Z1755,Z2832,Z3861⟩,⟨Z932,(R u121 Z2106 121),(R u121 Z3041 121),(R (R Z4071 u32 32) u43 43)⟩⟩,⟨⟨Z188,Z1213,Z2488,Z3430⟩,⟨Z499,(R u94 Z1538 94),(R u100 Z2689 100),Z3689⟩,⟨Z804,(R u37 (R Z1888 u5 5) 37),Z2875,Z3904⟩,⟨Z977,(R u108 (R u100 Z2258 100) 108),(R u121 Z3142 121),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4166 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1025,Z2340,Z3236⟩,⟨(R u7 Z343 7),(R u57 Z1254 57),Z2560,Z3509⟩,⟨Z612,Z1586,Z2765,Z3759⟩,⟨Z877,(R u101 Z1941 101),(R u57 Z2926 57),(R Z3957 u60 60)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1102 u30 30),Z2375,Z3322⟩,⟨Z441,Z1341,Z2619,Z3568⟩,⟨(R u7 Z719 7),Z1712,Z2803,Z3820⟩,⟨Z905,Z2051,(R u57 Z3010 57),Z4025⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1171 71),Z2434,Z3375⟩,⟨Z472,Z1402,Z2677,Z3635⟩,⟨Z765,(R (R Z1787 u36 36) u43 43),Z2839,Z3874⟩,⟨Z947,(R (R Z2138 u44 44) u58 58),(R u57 Z3110 57),(R Z4087 u43 43)⟩⟩,⟨⟨Z267,Z1220,(R u57 Z2499 57),Z3439⟩,⟨Z529,(R u94 Z1542 94),(R u100 Z2693 100),Z3701⟩,⟨Z833,(R u101 Z1898 101),Z2883,(R Z3923 u43 43)⟩,⟨Z993,(R u108 (R u100 Z2266 100) 108),Z3155,(R Z4141 u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1032,Z2344,(R Z3260 u128 128)⟩,⟨Z386,(R u121 Z1274 121),(R Z2566 u58 58),Z3519⟩,⟨Z638,Z1592,Z2770,Z3776⟩,⟨Z882,(R u37 (R u7 Z1973 7) 37),(R u121 Z2935 121),Z3981⟩⟩,⟨⟨(R u65 Z67 65),(R u7 Z1135 7),Z2386,Z3327⟩,⟨Z447,Z1364,Z2643,Z3574⟩,⟨(R u7 Z725 7),(R Z1734 u36 36),Z2808,Z3825⟩,⟨Z915,Z2061,(R u121 Z3027 121),Z4041⟩⟩,⟨⟨Z158,Z1177,Z2445,Z3385⟩,⟨Z486,(R Z1470 u30 30),(R u100 Z2681 100),Z3647⟩,⟨Z776,(R u108 (R u100 Z1849 100) 108),Z2853,Z3878⟩,⟨Z958,(R Z2168 u122 122),(R u57 Z3117 57),(R Z4097 u60 60)⟩⟩,⟨⟨(R Z298 u69 69),Z1226,(R u121 Z2523 121),Z3446⟩,⟨Z540,Z1565,Z2722,Z3708⟩,⟨(R u65 Z849 65),Z1905,Z2889,(R Z3934 u60 60)⟩,⟨Z999,Z2276,(R (R Z3181 u30 30) u58 58),(R Z4145 u43 43)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1070 u69 69),Z2349,Z3266⟩,⟨(R u1 Z398 1),Z1288,(R Z2589 u122 122),Z3531⟩,⟨(R Z676 u30 30),(R u37 (R u1 Z1666 1) 37),Z2780,Z3783⟩,⟨Z892,(R u101 (R u71 Z1999 71) 101),(R u121 Z2939 121),(R Z3996 u60 60)⟩⟩,⟨⟨Z87,(R u7 Z1145 7),Z2412,Z3335⟩,⟨Z453,Z1387,Z2647,Z3593⟩,⟨(R u71 Z739 71),(R u100 Z1751 100),Z2817,Z3829⟩,⟨Z922,(R Z2086 u43 43),(R u121 Z3037 121),Z4048⟩⟩,⟨⟨(R u100 Z183 100),Z1194,(R Z2458 u44 44),Z3401⟩,⟨Z492,(R u94 Z1528 94),(R u100 Z2685 100),Z3665⟩,⟨Z798,(R u108 (R u100 Z1862 100) 108),Z2859,Z3882⟩,⟨Z969,(R u108 (R u100 Z2251 100) 108),(R u121 Z3132 121),(R Z4117 u43 43)⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1239 57),Z2541,Z3458⟩,⟨(R Z569 u44 44),Z1571,(R u101 Z2742 101),Z3733⟩,⟨Z864,(R u37 Z1914 37),(R Z2911 u128 128),Z3942⟩,⟨Z1006,Z2325,(R u94 Z3204 94),Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4162 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1022 u92 92),Z2335,Z3233⟩,⟨(R u7 Z338 7),(R u57 Z1250 57),Z2553,Z3486⟩,⟨Z602,Z1583,Z2760,Z3756⟩,⟨Z873,(R u101 Z1938 101),(R u57 Z2923 57),(R Z3952 u43 43)⟩⟩,⟨⟨(R u1 Z45 1),Z1077,Z2372,Z3318⟩,⟨(R u65 Z427 65),(R (R Z1313 u30 30) u58 58),Z2615,Z3563⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1698 65) 101),Z2793,Z3801⟩,⟨Z902,(R Z2033 u36 36),(R u121 Z2944 121),Z4017⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1161 71),Z2427,Z3353⟩,⟨Z459,(R Z1392 u92 92),(R (R Z2673 u36 36) u60 60),Z3620⟩,⟨(R u71 Z751 71),Z1758,Z2833,Z3866⟩,⟨Z935,(R u121 Z2109 121),(R (R (R Z3100 u92 92) u122 122) u128 128),(R Z4072 u32 32)⟩⟩,⟨⟨Z247,Z1215,(R u57 Z2490 57),Z3432⟩,⟨Z505,(R u94 Z1539 94),(R u100 Z2690 100),Z3691⟩,⟨Z806,(R u101 Z1890 101),Z2878,Z3905⟩,⟨Z979,(R u108 (R u100 Z2260 100) 108),(R u121 Z3143 121),(R Z4137 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4167,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,Z2341,Z3237⟩,⟨(R u71 Z365 71),(R u121 Z1265 121),(R Z2562 u58 58),Z3512⟩,⟨(R Z621 u5 5),Z1588,Z2766,Z3762⟩,⟨Z879,Z1957,(R u57 Z2927 57),Z3958⟩⟩,⟨⟨(R u65 Z64 65),(R u94 Z1111 94),Z2377,Z3323⟩,⟨Z443,Z1346,Z2620,Z3569⟩,⟨(R u7 Z720 7),Z1729,Z2804,Z3821⟩,⟨Z906,(R u100 Z2055 100),(R u57 Z3012 57),(R Z4026 u43 43)⟩⟩,⟨⟨Z141,(R u71 Z1172 71),Z2435,Z3380⟩,⟨Z476,Z1408,Z2678,Z3637⟩,⟨Z769,(R u100 Z1799 100),Z2841,Z3875⟩,⟨Z948,(R (R Z2140 u44 44) u58 58),(R u57 Z3111 57),(R Z4088 u43 43)⟩⟩,⟨⟨(R Z269 u5 5),Z1221,(R u57 Z2503 57),Z3441⟩,⟨Z531,(R u94 Z1551 94),Z2700,Z3703⟩,⟨(R u65 Z840 65),(R u101 Z1899 101),Z2884,(R Z3924 u43 43)⟩,⟨Z994,(R u108 (R u100 Z2267 100) 108),Z3158,(R Z4142 u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1034,Z2345,(R Z3261 u128 128)⟩,⟨Z387,(R u121 Z1276 121),(R Z2567 u58 58),Z3521⟩,⟨Z652,Z1597,Z2771,Z3778⟩,⟨Z883,(R u37 (R u7 Z1974 7) 37),(R u121 Z2936 121),Z3982⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1137 7),Z2392,Z3328⟩,⟨Z450,Z1365,Z2644,Z3575⟩,⟨Z728,(R Z1735 u36 36),Z2811,Z3826⟩,⟨Z917,Z2064,(R u121 Z3028 121),(R Z4042 u43 43)⟩⟩,⟨⟨(R Z163 u36 36),Z1182,Z2451,Z3386⟩,⟨Z487,(R Z1472 u30 30),Z2682,Z3651⟩,⟨Z787,(R u108 (R u100 Z1852 100) 108),Z2855,Z3879⟩,⟨Z961,(R u108 Z2203 108),(R u57 Z3118 57),(R Z4098 u60 60)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1227,(R u121 Z2525 121),Z3449⟩,⟨Z541,Z1566,(R u101 Z2729 101),Z3710⟩,⟨(R u65 Z851 65),(R u37 Z1906 37),(R Z2906 u128 128),Z3935⟩,⟨Z1000,(R u37 Z2278 37),(R (R Z3183 u30 30) u58 58),(R Z4146 u43 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1072 u69 69),Z2358,Z3267⟩,⟨(R u1 Z402 1),(R Z1309 u30 30),(R Z2591 u122 122),Z3534⟩,⟨(R Z678 u30 30),(R u37 (R u1 Z1672 1) 37),Z2781,Z3784⟩,⟨Z894,(R u101 (R u71 Z2000 71) 101),(R u121 Z2940 121),Z3997⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1146 7),Z2414,Z3337⟩,⟨Z454,(R Z1388 u92 92),Z2648,Z3596⟩,⟨(R u71 Z740 71),(R u100 Z1752 100),Z2824,Z3830⟩,⟨Z924,(R u121 Z2093 121),(R u121 Z3038 121),(R Z4057 u43 43)⟩⟩,⟨⟨(R u100 Z185 100),Z1195,(R Z2460 u44 44),Z3408⟩,⟨Z493,(R u94 Z1529 94),Z2686,Z3666⟩,⟨Z800,(R u108 (R u100 Z1864 100) 108),Z2865,Z3883⟩,⟨Z970,(R u108 (R u100 Z2254 100) 108),(R u121 Z3136 121),(R Z4126 u60 60)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1242 57),Z2544,Z3463⟩,⟨(R Z570 u44 44),Z1572,Z2748,Z3750⟩,⟨Z865,(R u37 Z1915 37),(R u57 Z2919 57),Z3943⟩,⟨(R Z1017 u92 92),Z2329,(R (R Z3205 u122 122) u128 128),Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4163,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1023,Z2336,Z3234⟩,⟨(R u7 Z340 7),(R u57 Z1251 57),Z2554,Z3500⟩,⟨Z605,Z1584,Z2762,Z3757⟩,⟨Z875,(R u101 Z1939 101),(R u57 Z2924 57),Z3954⟩⟩,⟨⟨Z61,(R Z1098 u30 30),Z2373,Z3319⟩,⟨Z436,(R (R Z1314 u30 30) u58 58),Z2616,Z3564⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1703 65) 101),Z2796,Z3805⟩,⟨Z903,(R Z2034 u36 36),(R (R u121 Z2945 121) u122 122),Z4021⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1165 71),Z2430,Z3359⟩,⟨Z460,Z1396,Z2674,Z3632⟩,⟨Z758,Z1763,Z2834,Z3868⟩,⟨Z943,Z2112,Z3105,(R (R Z4076 u32 32) u60 60)⟩⟩,⟨⟨Z261,Z1217,(R u57 Z2493 57),Z3433⟩,⟨(R Z519 u43 43),(R u94 Z1540 94),Z2691,Z3694⟩,⟨Z811,(R u101 Z1891 101),Z2880,Z3914⟩,⟨Z980,(R u108 (R u100 Z2263 100) 108),(R u121 Z3144 121),Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1028,Z2342,(R Z3258 u128 128)⟩,⟨(R u71 Z367 71),(R u121 Z1270 121),(R Z2563 u58 58),Z3515⟩,⟨(R Z623 u5 5),Z1589,Z2768,Z3763⟩,⟨Z880,(R u37 (R u7 Z1962 7) 37),(R u57 Z2928 57),(R Z3972 u43 43)⟩⟩,⟨⟨(R u65 Z65 65),(R u94 Z1119 94),Z2382,Z3324⟩,⟨Z444,Z1362,Z2641,Z3570⟩,⟨(R u7 Z722 7),Z1731,Z2806,Z3823⟩,⟨Z910,(R u100 Z2056 100),(R u57 Z3014 57),(R Z4031 u60 60)⟩⟩,⟨⟨Z152,(R u71 Z1174 71),Z2437,Z3382⟩,⟨Z483,Z1447,(R u100 Z2679 100),Z3644⟩,⟨Z771,Z1817,Z2843,Z3876⟩,⟨Z950,(R (R Z2141 u44 44) u58 58),(R u57 Z3112 57),Z4091⟩⟩,⟨⟨(R Z270 u5 5),Z1223,(R u121 Z2516 121),Z3443⟩,⟨Z535,Z1553,(R u37 Z2710 37),Z3706⟩,⟨(R u65 Z845 65),(R u101 Z1901 101),Z2885,Z3931⟩,⟨Z996,(R u108 (R u100 Z2269 100) 108),(R Z3179 u58 58),(R Z4143 u43 43)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1046 u5 5),Z2346,(R Z3262 u128 128)⟩,⟨(R u1 Z389 1),(R u121 Z1277 121),Z2580,Z3524⟩,⟨Z657,Z1598,Z2772,Z3780⟩,⟨Z884,(R u101 (R u71 Z1988 71) 101),(R u121 Z2937 121),Z3990⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1139 7),(R Z2404 u43 43),Z3332⟩,⟨Z451,Z1366,Z2645,Z3589⟩,⟨(R u71 Z733 71),(R u100 Z1749 100),Z2813,Z3827⟩,⟨Z919,(R u57 Z2070 57),(R u121 Z3029 121),Z4046⟩⟩,⟨⟨(R Z164 u36 36),Z1183,(R Z2456 u44 44),Z3388⟩,⟨Z488,Z1499,(R u100 Z2683 100),Z3661⟩,⟨Z790,(R u108 (R u100 Z1855 100) 108),Z2857,Z3880⟩,⟨Z964,Z2222,(R u57 Z3123 57),Z4099⟩⟩,⟨⟨(R u71 Z320 71),Z1228,(R u121 Z2529 121),Z3454⟩,⟨Z546,Z1568,(R u101 Z2736 101),Z3713⟩,⟨(R u65 Z853 65),(R u37 Z1907 37),(R Z2907 u128 128),Z3939⟩,⟨Z1002,(R u37 Z2281 37),(R (R Z3184 u30 30) u58 58),Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1074 u69 69),Z2361,Z3272⟩,⟨Z410,(R (R Z1310 u30 30) u58 58),(R Z2592 u122 122),Z3536⟩,⟨(R u94 Z695 94),(R u37 (R u1 Z1677 1) 37),Z2784,Z3786⟩,⟨Z897,Z2011,(R u121 Z2941 121),Z4008⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1148 7),Z2418,Z3339⟩,⟨Z455,(R Z1389 u92 92),Z2651,Z3610⟩,⟨(R u71 Z742 71),(R u100 Z1753 100),Z2829,Z3833⟩,⟨Z926,(R u121 Z2096 121),(R u121 Z3039 121),(R Z4062 u60 60)⟩⟩,⟨⟨(R u100 Z186 100),Z1198,(R Z2461 u44 44),Z3424⟩,⟨Z494,(R u94 Z1530 94),(R u100 Z2687 100),Z3668⟩,⟨Z801,(R u100 Z1867 100),Z2866,Z3886⟩,⟨Z974,(R u108 Z2256 108),(R u121 Z3137 121),(R Z4127 u60 60)⟩⟩,⟨⟨Z334,(R u57 Z1244 57),Z2547,Z3467⟩,⟨(R Z572 u44 44),(R Z1574 u32 32),Z2753,Z3752⟩,⟨Z868,(R u101 Z1932 101),(R u57 Z2920 57),Z3944⟩,⟨(R Z1018 u92 92),Z2330,Z3211,(R Z4155 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4165 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1024,Z2339,Z3235⟩,⟨(R u7 Z341 7),(R u57 Z1253 57),Z2557,Z3501⟩,⟨Z609,Z1585,Z2764,Z3758⟩,⟨Z876,(R u101 Z1940 101),(R u57 Z2925 57),Z3956⟩⟩,⟨⟨(R u65 Z62 65),(R Z1101 u30 30),Z2374,Z3321⟩,⟨Z440,(R (R Z1338 u92 92) u122 122),Z2618,Z3566⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1704 65) 101),Z2797,Z3806⟩,⟨Z904,(R u100 Z2049 100),Z2999,Z4024⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1167 71),Z2432,Z3372⟩,⟨Z469,Z1397,(R u100 Z2676 100),Z3633⟩,⟨Z759,Z1765,Z2837,Z3873⟩,⟨Z945,Z2117,(R u57 Z3106 57),(R Z4078 u32 32)⟩⟩,⟨⟨Z264,Z1219,(R u57 Z2497 57),Z3437⟩,⟨Z525,(R u94 Z1541 94),(R u100 Z2692 100),Z3696⟩,⟨(R u1 Z814 1),(R u101 Z1892 101),Z2881,Z3920⟩,⟨Z992,(R u108 (R u100 Z2264 100) 108),(R u121 Z3149 121),(R Z4140 u43 43)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1030,Z2343,(R Z3259 u128 128)⟩,⟨(R u71 Z369 71),(R u121 Z1271 121),(R Z2565 u58 58),Z3517⟩,⟨(R Z625 u5 5),Z1590,Z2769,Z3775⟩,⟨Z881,(R u37 (R u7 Z1971 7) 37),(R (R u57 Z2929 57) u58 58),(R Z3977 u60 60)⟩⟩,⟨⟨(R u65 Z66 65),Z1129,Z2385,Z3325⟩,⟨Z446,Z1363,Z2642,Z3572⟩,⟨(R u7 Z723 7),Z1732,Z2807,Z3824⟩,⟨Z911,Z2057,(R u121 Z3026 121),Z4034⟩⟩,⟨⟨Z155,(R u71 Z1175 71),Z2444,Z3384⟩,⟨Z485,(R Z1469 u30 30),Z2680,Z3645⟩,⟨Z773,(R u108 (R u100 Z1846 100) 108),Z2850,Z3877⟩,⟨Z952,(R (R Z2143 u44 44) u58 58),(R u57 Z3116 57),Z4095⟩⟩,⟨⟨(R Z294 u69 69),Z1225,(R u121 Z2519 121),Z3445⟩,⟨Z538,Z1564,(R u37 Z2716 37),Z3707⟩,⟨(R u65 Z847 65),(R u101 (R Z1904 u69 69) 101),Z2888,(R Z3933 u60 60)⟩,⟨Z997,(R u108 Z2272 108),(R (R Z3180 u30 30) u58 58),(R (R Z4144 u43 43) u60 60)⟩⟩⟩,⟨⟨⟨Z35,(R Z1049 u5 5),Z2348,Z3263⟩,⟨(R u1 Z396 1),Z1282,(R Z2588 u122 122),Z3530⟩,⟨(R Z675 u30 30),(R (R Z1657 u92 92) u128 128),Z2773,Z3782⟩,⟨Z891,(R u101 (R u71 Z1997 71) 101),(R u121 Z2938 121),(R Z3991 u43 43)⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1143 7),(R Z2408 u43 43),Z3333⟩,⟨Z452,Z1381,Z2646,Z3591⟩,⟨(R u71 Z736 71),(R u100 Z1750 100),Z2815,Z3828⟩,⟨Z921,(R u57 Z2074 57),(R u121 Z3036 121),(R Z4047 u60 60)⟩⟩,⟨⟨Z179,Z1186,(R Z2457 u44 44),Z3390⟩,⟨Z489,(R u94 Z1527 94),Z2684,Z3663⟩,⟨Z794,(R u108 (R u100 Z1861 100) 108),Z2858,Z3881⟩,⟨Z966,(R u108 Z2250 108),(R u57 Z3124 57),(R Z4116 u43 43)⟩⟩,⟨⟨(R u71 Z321 71),Z1235,Z2537,Z3456⟩,⟨(R Z568 u44 44),Z1569,(R u101 Z2740 101),Z3715⟩,⟨Z859,(R u37 Z1912 37),(R Z2910 u128 128),Z3940⟩,⟨Z1003,Z2299,(R u94 Z3193 94),(R Z4150 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1075 u69 69),Z2365,Z3278⟩,⟨(R u65 Z415 65),(R (R Z1311 u30 30) u58 58),(R Z2593 u122 122),Z3538⟩,⟨Z705,(R u37 (R u1 Z1678 1) 37),Z2790,Z3789⟩,⟨Z899,Z2025,(R u121 Z2942 121),(R Z4009 u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1149 7),Z2420,Z3351⟩,⟨Z456,(R Z1390 u92 92),Z2654,Z3612⟩,⟨(R u71 Z748 71),(R u100 Z1754 100),Z2830,Z3854⟩,⟨Z928,(R u121 Z2102 121),(R u121 Z3040 121),(R Z4070 u32 32)⟩⟩,⟨⟨(R u100 Z187 100),(R Z1203 u32 32),(R Z2485 u128 128),Z3427⟩,⟨Z496,(R u94 Z1537 94),Z2688,Z3670⟩,⟨Z803,(R u37 Z1876 37),Z2869,Z3899⟩,⟨Z976,(R u108 (R u100 Z2257 100) 108),(R u121 Z3138 121),(R Z4132 u43 43)⟩⟩,⟨⟨(R u7 Z335 7),(R u57 Z1245 57),Z2548,Z3477⟩,⟨(R u108 Z587 108),(R Z1578 u32 32),Z2754,Z3753⟩,⟨Z869,(R u101 Z1934 101),(R u57 Z2921 57),(R Z3945 u32 32)⟩,⟨(R Z1020 u92 92),Z2332,Z3231,Z4156⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
