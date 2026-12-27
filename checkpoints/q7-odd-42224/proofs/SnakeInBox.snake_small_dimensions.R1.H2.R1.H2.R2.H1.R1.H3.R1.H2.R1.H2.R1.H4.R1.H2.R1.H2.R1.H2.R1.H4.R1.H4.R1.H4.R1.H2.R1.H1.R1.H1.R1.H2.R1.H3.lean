import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2471845 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (lf 11208532131) (lf 1630403) (lf 9076870068535266394310)) (node (node (lf 647199) (lf 12886007872) (lf 647199) (lf 647199)) (lf 8560118009301034107016) (lf 15906513101) (lf 62129856929839)) (node (node (lf 47830433718291) (lf 131952670539816) (lf 47830433718291) (lf 47830433718291)) (lf 62126769446953) (lf 1540279456911376406) (lf 141304358953199)) (node (node (lf 85837127663781805736230924) (lf 16107044931) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12752216218) (lf 53332690001951) (lf 3424537))) (node (node (node (lf 78582687194285503361908741) (lf 3359079) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1351843) (lf 98531217785703672605851654) (lf 7047028777)) (node (node (lf 2214731785) (lf 2064519) (lf 2214731785) (lf 2214731785)) (lf 1053944579064422562) (lf 1712209) (lf 8855513644349823500462)) (node (node (lf 7895918115861830975622) (lf 139649520484396) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1507476) (lf 53332287234073) (lf 8657838145)) (node (node (lf 14966595743) (lf 15033172047) (lf 14966595743) (lf 14966595743)) (lf 69823350956079) (lf 53332690051153) (lf 3457321))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (lf 56628540153895) (lf 128107668906121) (lf 1630363545496281130)) (node (node (lf 1204243) (lf 126454038577176) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 132505178546321) (lf 141303419363565)) (node (node (lf 119309428072601) (lf 13087752250) (lf 119309428072601) (lf 119309428072601)) (lf 1107989974287311014) (lf 1558297154291458074) (lf 3162371)) (node (node (lf 53328528777241) (lf 131956428636256) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117047) (lf 9445746397716005191840) (lf 3506491))) (node (node (node (lf 7379382255801213173892) (lf 3473791) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 26940786663433) (lf 1925325) (lf 16980484331)) (node (node (lf 10268876947) (lf 126454307012636) (lf 10268876947) (lf 10268876947)) (lf 16040452263) (lf 14832787605) (lf 16577781975)) (node (node (lf 120407060603027) (lf 123158187999296) (lf 120407060603027) (lf 120407060603027)) (lf 12416639145) (lf 139103053766813) (lf 3227913)) (node (lf 123705863938193) (lf 96718788228421268288176160) (lf 15906414757) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3539287) (lf 1335429) (lf 1335429)) (lf 15235080355) (lf 1459208065542299714) (lf 9076870068535266164902)) (node (node (lf 1302673) (lf 13422878792) (lf 1302673) (lf 1302673)) (lf 10994520702001000833058) (lf 15906611405) (lf 69826438324327)) (node (node (lf 47832446984211) (lf 102266124582956) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783081) (lf 9076798002144061571222) (lf 1153061708849987774)) (node (node (lf 990878240020267148) (lf 17046683715) (lf 990878240020267148) (lf 990878240020267148)) (lf 35738222026781) (lf 105784551419033653416149022) (lf 3244315))) (node (node (node (lf 11074117765) (lf 3178857) (lf 11074117765) (lf 11074117765)) (lf 11342749829) (lf 8486430125394151096454) (lf 15638257833)) (node (node (lf 5436088337) (lf 92369177608216) (lf 5436088337) (lf 5436088337)) (lf 90671650296583557193433100) (lf 53331750395921) (lf 70926084202605)) (node (node (lf 18143619768341) (lf 13087719478) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 15101272279) (lf 141304359002305)) (node (node (lf 12819095703) (lf 16107044943) (lf 12819095703) (lf 12819095703)) (lf 69823216705591) (lf 106390194929471084095537184) (lf 3309867))) (node (node (node (lf 40133852209157) (lf 3424633) (lf 40133852209157) (lf 40133852209157)) (lf 88859811120685952352403462) (lf 8560262138234951729288) (lf 16040943843)) (node (node (lf 10134659219) (lf 92369446043676) (lf 10134659219) (lf 10134659219)) (lf 7449468971) (lf 8855378520966094717072) (lf 9445818464107210014896)) (node (node (lf 7969822186296669536392) (lf 117660227125306) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1515577) (lf 14967070931) (lf 3252619)) (node (node (lf 35736342700049) (lf 16913317990) (lf 35736342700049) (lf 35736342700049)) (lf 140200551866543) (lf 1892579) (lf 3350935))) (node (node (node (lf 15944059559941) (lf 10201653272) (lf 15944059559941) (lf 15944059559941)) (lf 26940786647049) (lf 1925315) (lf 16175177933)) (node (node (lf 1220755) (lf 94569274638376) (lf 1220755) (lf 1220755)) (lf 35737416622125) (lf 14564237461) (lf 1693423835615526968)) (node (node (lf 120409073868947) (lf 139650862661696) (lf 120409073868947) (lf 120409073868947)) (lf 101717107875993) (lf 139103322218701) (lf 3162383)) (node (lf 123708011454617) (lf 106115288670369) (lf 129757540286628) (lf 3408201)))) (node (node (node (node (lf 1335443) (lf 3195229) (lf 1335443) (lf 1335443)) (lf 24741763391523) (lf 1646789) (lf 62129454243913)) (node (node (lf 1433735) (lf 14362001415) (lf 1433735) (lf 1433735)) (lf 102815948431523) (lf 663631) (lf 110621361574202983892762670)) (node (node (lf 100615582834835) (lf 109962706092076) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607917) (lf 1777753) (lf 8658083953)) (node (node (lf 6375612447) (lf 117661166649416) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 140202833862871) (lf 3490079))) (node (node (node (lf 7231862348606289805445) (lf 3195245) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417381) (lf 44535120453641) (lf 16175145129)) (node (node (lf 14026940557) (lf 105563317338136) (lf 14026940557) (lf 14026940557)) (lf 90673421238059478307602444) (lf 62128917192721) (lf 62129722499121)) (node (node (lf 48930482233353) (lf 117659958689846) (lf 48930482233353) (lf 48930482233353)) (lf 1396146674501730326) (lf 123709622509721) (lf 141304224686305)) (node (node (lf 18144022470681) (lf 17046683727) (lf 18144022470681) (lf 18144022470681)) (lf 69823216672799) (lf 123710025212113) (lf 3359031))) (node (node (node (lf 40134926016521) (lf 3539321) (lf 40134926016521) (lf 40134926016521)) (lf 127005875298467) (lf 876621) (lf 1941613)) (node (node (lf 14161240211) (lf 105563585773596) (lf 14161240211) (lf 14161240211)) (lf 11879702699) (lf 1728659) (lf 9445818463007429755056)) (node (node (lf 32437673631771) (lf 16912957498) (lf 32437673631771) (lf 32437673631771)) (lf 31339772715033) (lf 1810525) (lf 3375365)) (node (node (lf 87045020344130017658339344) (lf 17047715966) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 9371810785588483047582) (lf 15504007331) (lf 3473729))) (node (node (node (lf 9887797112474236461060) (lf 11275395112) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 89464347826477860678565896) (lf 6241787981) (lf 16980484301)) (node (node (lf 10268876933) (lf 11274838056) (lf 10268876933) (lf 10268876933)) (lf 62126769446959) (lf 118761350267028) (lf 17181941980)) (node (node (lf 18143888236565) (lf 1597519) (lf 18143888236565) (lf 18143888236565)) (lf 864792845495894168) (lf 14832738461) (lf 3293455)) (node (lf 8265006124671624773784) (lf 1153027620231119024) (lf 57731273252903) (lf 3539273)))) (node (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (lf 11342749859) (lf 1613957) (lf 57731273269289)) (node (node (lf 927837191354318982) (lf 15435874311) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167055019) (lf 1712335) (lf 132507192058031)) (node (node (lf 100615985488019) (lf 123156845821996) (lf 100615985488019) (lf 100615985488019)) (lf 7084346957107568115856) (lf 5973401673) (lf 70927023743041)) (node (node (lf 86441664369572614550798358) (lf 16913072200) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 69823350956091) (lf 8265145767599913156766) (lf 3195173))) (node (node (node (lf 319495) (lf 3342703) (lf 319495) (lf 319495)) (lf 30239321546787) (lf 99135754527523827993837576) (lf 1925227)) (node (node (lf 11879587985) (lf 10201194520) (lf 11879587985) (lf 11879587985)) (lf 792728653582860428) (lf 123709085556937) (lf 111225898279995991998988336)) (node (node (lf 84628054252200188107194376) (lf 16912924726) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 135802505339063) (lf 1008925627905540248) (lf 1157564759124345024)) (node (node (lf 53328528793625) (lf 131955757547606) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405471) (lf 123710025179297) (lf 3506487))) (node (node (node (lf 110512261111941) (lf 3359103) (lf 110512261111941) (lf 110512261111941)) (lf 8486322024707362447494) (lf 12175328519692063703106) (lf 1639371844329504812)) (node (node (lf 15944596496389) (lf 10469629980) (lf 15944596496389) (lf 15944596496389)) (lf 11745452199) (lf 14832836819) (lf 16510632146)) (node (node (lf 10404369013426501148690) (lf 109964048269376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4362543145) (lf 15101305051) (lf 3482023)) (node (lf 123705863954585) (lf 70922862583841) (lf 15235326117) (lf 3195205))) (node (node (node (lf 918828891648401540) (lf 12214919222) (lf 918828891648401540) (lf 918828891648401540)) (lf 6789194545579406164104) (lf 7315628109) (lf 9298240007368015970476)) (node (node (lf 1286293) (lf 13892911144) (lf 1286293) (lf 1286293)) (lf 35737416605713) (lf 52232775720983) (lf 1720445434923434078)) (node (node (lf 51131384569877) (lf 15033172035) (lf 51131384569877) (lf 51131384569877)) (lf 1414164371881811994) (lf 1826911) (lf 3195157)) (node (lf 2617548835) (lf 1153027619828400288) (lf 13208364209916567142438) (lf 3260747))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424599) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11476967587) (lf 1728707) (lf 9076870068535266394278)) (node (node (lf 647215) (lf 1597447) (lf 647215) (lf 647215)) (lf 1400875) (lf 14027432077) (lf 69826572574823)) (node (node (lf 30238650343447) (lf 16912810024) (lf 30238650343447) (lf 30238650343447)) (lf 62125695639569) (lf 12617996333166656798742) (lf 141304358953151)) (node (node (lf 121506572230805) (lf 16107724912) (lf 121506572230805) (lf 121506572230805)) (lf 12550750362) (lf 69825498701855) (lf 3490073))) (node (node (node (lf 10000343173) (lf 3457383) (lf 10000343173) (lf 10000343173)) (lf 11611218085) (lf 98531217821735768159698950) (lf 13282160193960348811304)) (node (node (lf 3288473609) (lf 17046683655) (lf 3288473609) (lf 3288473609)) (lf 1417261) (lf 53331750395977) (lf 9372026984762365821102)) (node (node (lf 7896026205551489900678) (lf 102266795671606) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12349374612) (lf 6510288921) (lf 70926084087873)) (node (node (lf 10671579287) (lf 15034081376) (lf 10671579287) (lf 10671579287)) (lf 69823350956063) (lf 53332689952801) (lf 3506473))) (node (node (node (lf 1630343) (lf 3506545) (lf 1630343) (lf 1630343)) (lf 56628540137507) (lf 8560262142083443769540) (lf 16040960235)) (node (node (lf 1543675923) (lf 131951596797976) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 132506252353681) (lf 132507192107185)) (node (node (lf 6789122479188201341064) (lf 109963645616186) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1107989974287310998) (lf 14967087323) (lf 3187075)) (node (node (lf 35736342732817) (lf 16913268832) (lf 35736342732817) (lf 35736342732817)) (lf 140200686117039) (lf 9445746397716005126304) (lf 3522875))) (node (node (node (lf 7379454313395251101828) (lf 3506559) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 57727649128487) (lf 1794255) (lf 15906726061)) (node (node (lf 10268876947) (lf 131951865233436) (lf 10268876947) (lf 10268876947)) (lf 16040583343) (lf 14161584277) (lf 16577781943)) (node (node (lf 120409073885339) (lf 126456722931776) (lf 120409073885339) (lf 120409073885339)) (lf 12416639129) (lf 15101305037) (lf 3326217)) (node (lf 123708011454621) (lf 96718788228421268019740704) (lf 129757943185604) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 1597573) (lf 1597573)) (lf 15235113123) (lf 1459208065340948484) (lf 9076870067985174806694)) (node (node (lf 1433745) (lf 1695751) (lf 1433745) (lf 1433745)) (lf 10994736874783114616866) (lf 14832738445) (lf 69826438291503)) (node (node (lf 47832447049751) (lf 105564659515436) (lf 47832447049751) (lf 47832447049751)) (lf 132504104607919) (lf 9076770979996205891734) (lf 1153061708313116862)) (node (node (lf 990879889489035404) (lf 17047249022) (lf 990879889489035404) (lf 990879889489035404)) (lf 33539064438813) (lf 105785658223678075989245982) (lf 3277083))) (node (node (node (lf 11074183301) (lf 3359083) (lf 11074183301) (lf 11074183301)) (lf 1384613) (lf 8486466157489704943750) (lf 132506789404873)) (node (node (lf 5436219409) (lf 94568200896536) (lf 5436219409) (lf 5436219409)) (lf 90673421238059478307651620) (lf 62128917192777) (lf 62129856946257)) (node (node (lf 18143619768329) (lf 109963377180726) (lf 18143619768329) (lf 18143619768329)) (lf 34638307581975) (lf 14564384969) (lf 141304358904033)) (node (node (lf 14966579351) (lf 16107823216) (lf 14966579351) (lf 14966579351)) (lf 69823216705583) (lf 106390194929471084095471648) (lf 3522861))) (node (node (node (lf 40134925950981) (lf 3449251) (lf 40134925950981) (lf 40134925950981)) (lf 100616656707747) (lf 8560262142083443753096) (lf 16040943787)) (node (node (lf 10403094675) (lf 94568469331996) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 8855446076609906966672) (lf 8892402629997261095088)) (node (node (lf 7969822190145161576584) (lf 123157785346106) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953558569) (lf 14967070875) (lf 3285391)) (node (node (lf 53328528744465) (lf 139653412798566) (lf 53328528744465) (lf 53328528744465)) (lf 140200551833775) (lf 1925347) (lf 3375425))) (node (node (node (lf 42332338626565) (lf 10469212167) (lf 42332338626565) (lf 42332338626565)) (lf 89464347826477860678582308) (lf 1925339) (lf 16175177901)) (node (node (lf 10537345173) (lf 100066832859176) (lf 10537345173) (lf 10537345173)) (lf 62125695688749) (lf 14832672917) (lf 141304224653533)) (node (node (lf 981871590655615122) (lf 13422362691) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953526441) (lf 123709890863261) (lf 3211535)) (node (lf 123708011454609) (lf 141300197695665) (lf 129757942939812) (lf 3424585)))) (node (node (node (node (lf 1597587) (lf 3277151) (lf 1597587) (lf 1597587)) (lf 24741763391493) (lf 13490495621) (lf 62129454243881)) (node (node (lf 1433759) (lf 14362402902) (lf 1433759) (lf 1433759)) (lf 129204227498147) (lf 647239) (lf 132507192090855)) (node (node (lf 118207768879251) (lf 11543371820) (lf 118207768879251) (lf 118207768879251)) (lf 106114751733905) (lf 53332287348809) (lf 8658083937)) (node (node (lf 4228112407) (lf 123158724870216) (lf 4228112407) (lf 4228112407)) (lf 35738356244535) (lf 123710025162911) (lf 3178785))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (lf 11611185285) (lf 48933166964745) (lf 15638012073)) (node (node (lf 10805715081) (lf 10201096216) (lf 10805715081) (lf 10805715081)) (lf 130304007577771) (lf 101553310987325458780586000) (lf 70926083956785)) (node (node (lf 84628054252200188107210772) (lf 123157516910646) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11437260579666835849238) (lf 15101272265) (lf 141304224686273)) (node (node (lf 35736342749213) (lf 17047347326) (lf 35736342749213) (lf 35736342749213)) (lf 96114251527134608856825886) (lf 141302345490653) (lf 3408183))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (lf 127005875364007) (lf 745551) (lf 62129722712109)) (node (node (lf 945840594210685075) (lf 10469531676) (lf 945840594210685075) (lf 945840594210685075)) (lf 11879702695) (lf 14698602707) (lf 2023651)) (node (node (lf 32437539397651) (lf 139650460008506) (lf 32437539397651) (lf 32437539397651)) (lf 3825655849) (lf 53332555816989) (lf 3391749)) (node (lf 87046200935750735069642768) (lf 9371806279240076607646) (lf 15772442787) (lf 3506497))) (node (node (node (lf 9887797121270329483268) (lf 11543085063) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 92919941079177) (lf 7315529805) (lf 16980484269)) (node (node (lf 1253525) (lf 13087604776) (lf 1253525) (lf 1253525)) (lf 35737416605737) (lf 120960373522580) (lf 16980476124)) (node (node (lf 51129237069845) (lf 1695939) (lf 51129237069845) (lf 51129237069845)) (lf 1531963) (lf 16980353181) (lf 3326223)) (node (lf 8265006124671624773776) (lf 1153027620231119008) (lf 1612349146718330950) (lf 3162443)))) (node (node (node (node (lf 2483101701) (lf 3490145) (lf 2483101701) (lf 2483101701)) (lf 11342749859) (lf 1630279) (lf 7584161865)) (node (node (lf 1187857) (lf 15436144742) (lf 1187857) (lf 1187857)) (lf 129205167022243) (lf 1695943) (lf 140203907735727)) (node (node (lf 118209782145171) (lf 126455380754476) (lf 118209782145171) (lf 118209782145171)) (lf 8855234388183685070992) (lf 48934106505241) (lf 70927023611969)) (node (node (lf 10805829787) (lf 139651399532616) (lf 10805829787) (lf 10805829787)) (lf 35738356211759) (lf 9371954918371161129118) (lf 3227943))) (node (node (node (lf 581639) (lf 3375473) (lf 581639) (lf 581639)) (lf 56627600613411) (lf 99135754527527676485877768) (lf 7449976939)) (node (node (lf 14027071633) (lf 13892780056) (lf 14027071633) (lf 14027071633)) (lf 1062946280693907620) (lf 132506252353741) (lf 111225898279995991730552880)) (node (node (lf 88520954929301) (lf 139650191573046) (lf 88520954929301) (lf 88520954929301)) (lf 135802102669479) (lf 1794139) (lf 1157564759124213952)) (node (node (lf 53330676293663) (lf 16913186902) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117051) (lf 141302345474257) (lf 3522871))) (node (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (lf 8486322024707295297670) (lf 1695949) (lf 16175177963)) (node (node (lf 1243008891927830546) (lf 13892812828) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 12819226795) (lf 14564352197) (lf 17114783975)) (node (node (lf 87421711769747) (lf 12885549120) (lf 87421711769747) (lf 87421711769747)) (lf 4362543129) (lf 139103322218715) (lf 3514795)) (node (lf 123708011454623) (lf 96716463925156082222497824) (lf 15906709701) (lf 3227973))) (node (node (node (lf 918828892453732493) (lf 12482723847) (lf 918828892453732493) (lf 918828892453732493)) (lf 8560118009301034123428) (lf 6241755149) (lf 1957999)) (node (node (lf 1220741) (lf 117659019165736) (lf 1220741) (lf 1220741)) (lf 62126769446957) (lf 52232641372183) (lf 1720445434923434046)) (node (node (lf 85835946946058649289785356) (lf 15033983072) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1414163272302936090) (lf 53332690034775) (lf 3211543)) (node (lf 2885984291) (lf 565315) (lf 135805324288167) (lf 3178833))))) (node (node (node (node (node (lf 1106053) (lf 3473751) (lf 1106053) (lf 1106053)) (lf 15235063971) (lf 1859779) (lf 8781695141208057757862)) (node (node (lf 9961593105864873607174) (lf 1105987) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32438613270563) (lf 14832738501) (lf 62129856897071)) (node (node (lf 47830836387863) (lf 139649252048936) (lf 47830836387863) (lf 47830836387863)) (lf 91882494649641645491191824) (lf 9076798002144061571270) (lf 1153061708850118878)) (node (node (lf 121506572230797) (lf 2064451) (lf 121506572230797) (lf 121506572230797)) (lf 104466155389082) (lf 69825364451415) (lf 3522841))) (node (node (node (lf 11074084997) (lf 3506535) (lf 11074084997) (lf 11074084997)) (lf 95119098552453) (lf 127008023060679) (lf 16175145191)) (node (node (lf 5435957257) (lf 17046757502) (lf 5435957257) (lf 5435957257)) (lf 26941055131685) (lf 62127843418185) (lf 9372022478413690945710)) (node (node (lf 7896026205551422750854) (lf 105565330604086) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1343636) (lf 5973286937) (lf 141304359002353)) (node (node (lf 12819095707) (lf 15435874383) (lf 12819095707) (lf 12819095707)) (lf 34638576148527) (lf 53332555735073) (lf 3522857))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (lf 56628540203047) (lf 7969930299079227113608) (lf 15906726115)) (node (node (lf 1812111379) (lf 16912678936) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 8855446076609906966728) (lf 132507192074417)) (node (node (lf 7969714099905612644488) (lf 12482895930) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1107986675685179542) (lf 14832853203) (lf 3195139)) (node (node (lf 53328528777233) (lf 139653010145376) (lf 53328528777233) (lf 53328528777233)) (lf 140200686117023) (lf 9445746397715736690848) (lf 3195197))) (node (node (node (lf 7379454317793297612932) (lf 3539327) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 57727112241161) (lf 1925327) (lf 139104127639725)) (node (node (lf 10537312403) (lf 16912711708) (lf 10537312403) (lf 10537312403)) (lf 1450033) (lf 14832836805) (lf 16577650871)) (node (node (lf 102815008776339) (lf 131954281152576) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719529) (lf 16980386013) (lf 3178765)) (node (lf 106113677861009) (lf 96718788228420168508112928) (lf 129757943185572) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (lf 1017906985415508131) (lf 13758963909) (lf 1908841)) (node (node (lf 1695889) (lf 1105999) (lf 1695889) (lf 1695889)) (lf 10994736881380318601250) (lf 15906480269) (lf 110620845065368920025317422)) (node (node (lf 84023517438318590189256710) (lf 11543273516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 132503030833321) (lf 9076798002144061472918) (lf 1148553160883421374)) (node (node (lf 2214846487) (lf 13422420040) (lf 2214846487) (lf 2214846487)) (lf 35738221912093) (lf 123710025195735) (lf 3391773))) (node (node (node (lf 13221666949) (lf 3441003) (lf 13221666949) (lf 13221666949)) (lf 11342749829) (lf 1646665) (lf 132506789404841)) (node (node (lf 82209907429036952849055752) (lf 100065759117336) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 90673421238059478307651596) (lf 53331750363153) (lf 62129856716849)) (node (node (lf 48929945346057) (lf 12214460470) (lf 48929945346057) (lf 48929945346057)) (lf 1396149973103861798) (lf 14564384921) (lf 141304358904001)) (node (node (lf 14966841503) (lf 2064463) (lf 14966841503) (lf 14966841503)) (lf 69823216705567) (lf 106390194929471083827036192) (lf 3457327))) (node (node (node (lf 22541666230281) (lf 3473785) (lf 22541666230281) (lf 22541666230281)) (lf 127004935774371) (lf 647245) (lf 15772442795)) (node (node (lf 14161191059) (lf 100066027552796) (lf 14161191059) (lf 14161191059)) (lf 7449600047) (lf 1761491) (lf 9445818464107209818288)) (node (node (lf 7969822190145161560200) (lf 126456320278586) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558553) (lf 14698569883) (lf 3293443)) (node (node (lf 53330676293657) (lf 16913399920) (lf 53330676293657) (lf 53330676293657)) (lf 140200551833759) (lf 1859747) (lf 3408193))) (node (node (node (lf 24740957921293) (lf 10470088732) (lf 24740957921293) (lf 24740957921293)) (lf 89464347826474012186542088) (lf 1053962173398220994) (lf 139104396091597)) (node (node (lf 10537345173) (lf 102265856147496) (lf 10537345173) (lf 10537345173)) (lf 35737416622121) (lf 120960776290500) (lf 140754468831452)) (node (node (lf 981886983952621714) (lf 13423370312) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953526425) (lf 139103322218653) (lf 3244303)) (node (lf 7084274890716363292816) (lf 141300197695649) (lf 1892455) (lf 3457353)))) (node (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (lf 1315075282931302404) (lf 13490495621) (lf 7047274569)) (node (node (lf 1695903) (lf 15033171975) (lf 1695903) (lf 1695903)) (lf 129205167038635) (lf 778319) (lf 140203907735787)) (node (node (lf 100615985504407) (lf 13892943916) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607913) (lf 6510288983) (lf 8658083905)) (node (node (lf 6375596055) (lf 126457259802696) (lf 6375596055) (lf 6375596055)) (lf 35738356244527) (lf 140202833862815) (lf 3326241))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (lf 1351813) (lf 48933703852041) (lf 132506789159081)) (node (node (lf 11879456905) (lf 13087473688) (lf 11879456905) (lf 11879456905)) (lf 130303739125925) (lf 101553901283135817486237712) (lf 111225898279995991999184976)) (node (node (lf 84628054252196339615170568) (lf 126456051843126) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105015777091751) (lf 15101272217) (lf 141304224555201)) (node (node (lf 53328528793629) (lf 123159664394326) (lf 53328528793629) (lf 53328528793629)) (lf 106115691405495) (lf 123710025212065) (lf 3424567))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 6715398561535624495238) (lf 876623) (lf 62129722466349)) (node (node (lf 1220629) (lf 13087506460) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 14430134419) (lf 2023635)) (node (node (lf 50031738724379) (lf 12885450816) (lf 50031738724379) (lf 50031738724379)) (lf 3825655833) (lf 53332555702301) (lf 3449251)) (node (lf 123705863954589) (lf 1581121) (lf 15906660549) (lf 3522881))) (node (node (node (lf 95118293049477) (lf 11543830572) (lf 95118293049477) (lf 95118293049477)) (lf 128105521160359) (lf 6241755205) (lf 15906480301)) (node (node (lf 10537312389) (lf 109962437656616) (lf 10537312389) (lf 10537312389)) (lf 26941055115281) (lf 120960776175764) (lf 140754468831452)) (node (node (lf 51129237069837) (lf 14362001475) (lf 51129237069837) (lf 51129237069837)) (lf 11584834534455803985946) (lf 139103053652125) (lf 3490065)) (node (lf 8265006124671490523280) (lf 1153027620231053472) (lf 1612349146718330918) (lf 3195211)))) (node (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (lf 11611185315) (lf 56630687899719) (lf 7584161833)) (node (node (lf 2214731789) (lf 16107233392) (lf 2214731789) (lf 2214731789)) (lf 1053937981860438178) (lf 1827023) (lf 140203773485287)) (node (node (lf 118209782210711) (lf 131952938975276) (lf 118209782210711) (lf 118209782210711)) (lf 12416491669) (lf 5973401625) (lf 8657969249)) (node (node (lf 10805829783) (lf 14362001487) (lf 10805829783) (lf 10805829783)) (lf 35738356211743) (lf 9371950412022486253726) (lf 3375401))) (node (node (node (lf 1122439) (lf 3441009) (lf 1122439) (lf 1122439)) (lf 30239724216359) (lf 99135754527527676485861384) (lf 7315742763)) (node (node (lf 14027202705) (lf 117657945423896) (lf 14027202705) (lf 14027202705)) (lf 1062946280693907596) (lf 132506252353737) (lf 111225898279994892218925104)) (node (node (lf 88520954912905) (lf 105565599039546) (lf 88520954912905) (lf 88520954912905)) (lf 135802102669463) (lf 6376104027) (lf 1157564758318907584)) (node (node (lf 18143888220177) (lf 139652339056726) (lf 18143888220177) (lf 18143888220177)) (lf 106115691372719) (lf 9445746397716005191888) (lf 3359035))) (node (node (node (lf 110512261243017) (lf 3408255) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 1679555) (lf 139104396091627)) (node (node (lf 1243006692703223812) (lf 117658213859356) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 16040452267) (lf 14564352149) (lf 17114783959)) (node (node (lf 102815008792731) (lf 13893107776) (lf 102815008792731) (lf 102815008792731)) (lf 3825541145) (lf 16980353243) (lf 3547567)) (node (lf 106113677893785) (lf 96718788228421268288241712) (lf 15906709669) (lf 3293509))) (node (node (node (lf 918828892453707908) (lf 12483354682) (lf 918828892453707908) (lf 918828892453707908)) (lf 8560118005452542083208) (lf 14027432133) (lf 62129856929895)) (node (node (lf 1237015) (lf 123156577386536) (lf 1237015) (lf 1237015)) (lf 62125695672337) (lf 1540282755513507910) (lf 1720445434923302974)) (node (node (lf 85837127663781805736280084) (lf 15435874371) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1414164371814563866) (lf 69825498701915) (lf 3326231)) (node (lf 2886000675) (lf 581699) (lf 131407143526567) (lf 3244369))))) (node (node (node (node (node (lf 1204357) (lf 3490135) (lf 1204357) (lf 1204357)) (lf 11476983971) (lf 1613893) (lf 9076843046387410583718)) (node (node (lf 1187975) (lf 1597575) (lf 1187975) (lf 1187975)) (lf 58827831877675) (lf 15906480325) (lf 69826572574767)) (node (node (lf 47832447000599) (lf 100067101294636) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783085) (lf 8191327264458147414166) (lf 1153061708850118846)) (node (node (lf 990879889489084564) (lf 2064579) (lf 990879889489084564) (lf 990879889489084564)) (lf 35738222026797) (lf 69825364418591) (lf 3195163))) (node (node (node (lf 13221568645) (lf 3539303) (lf 13221568645) (lf 13221568645)) (lf 11611218085) (lf 7896134315035445444742) (lf 15638257865)) (node (node (lf 3288604689) (lf 85772107743256) (lf 3288604689) (lf 3288604689)) (lf 33538393350181) (lf 62128917192781) (lf 1974385)) (node (node (lf 1253401) (lf 12214362166) (lf 1253401) (lf 1253401)) (lf 12349374612) (lf 12691792317210438467608) (lf 141304359002337)) (node (node (lf 14966579355) (lf 15436734566) (lf 14966579355) (lf 14966579355)) (lf 34638576148511) (lf 106390194929471084095537232) (lf 3195179))) (node (node (node (lf 22541666164741) (lf 3375481) (lf 22541666164741) (lf 22541666164741)) (lf 88859811084653856798556166) (lf 8560226109437932765320) (lf 15906726059)) (node (node (lf 1812127763) (lf 139648178307096) (lf 1812127763) (lf 1812127763)) (lf 3154468903) (lf 8265082710607389065360) (lf 9445818464107210014928)) (node (node (lf 7969822190145161576596) (lf 13893058618) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1107989974220062870) (lf 14832853147) (lf 3227907)) (node (node (lf 53330676293661) (lf 131956831289446) (lf 53330676293661) (lf 53330676293661)) (lf 140200551866551) (lf 9445746396616225063072) (lf 3277119))) (node (node (node (lf 1155085) (lf 10200743943) (lf 1155085) (lf 1155085)) (lf 31339370061861) (lf 1794243) (lf 16980517101)) (node (node (lf 10537312403) (lf 139648446742556) (lf 10537312403) (lf 10537312403)) (lf 26941189365801) (lf 14832836757) (lf 1144050110474928310)) (node (node (lf 120409073901723) (lf 16913006656) (lf 120409073901723) (lf 120409073901723)) (lf 106115288719513) (lf 15101304989) (lf 3195149)) (node (lf 123705863905425) (lf 141300197744825) (lf 127558517031076) (lf 3375433)))) (node (node (node (node (lf 1335431) (lf 3178845) (lf 1335431) (lf 1335431)) (lf 1351717) (lf 13758963909) (lf 7584161895)) (node (node (lf 1302663) (lf 1695879) (lf 1302663) (lf 1302663)) (lf 102816082665643) (lf 1695823) (lf 110621361578709332567638062)) (node (node (lf 87421443301523) (lf 13087637548) (lf 87421443301523) (lf 87421443301523)) (lf 106114751766673) (lf 9076798001593970114710) (lf 2105473)) (node (node (lf 4228128799) (lf 13893173320) (lf 4228128799) (lf 4228128799)) (lf 1423172670715281436) (lf 140202833862875) (lf 3522845))) (node (node (node (lf 13221798021) (lf 3457387) (lf 13221798021) (lf 13221798021)) (lf 11611185285) (lf 57729796874311) (lf 16175145161)) (node (node (lf 10805715085) (lf 102264782405656) (lf 10805715085) (lf 10805715085)) (lf 90673421238057828838834188) (lf 62127843385361) (lf 62129722695761)) (node (node (lf 18143619751945) (lf 13893025846) (lf 18143619751945) (lf 18143619751945)) (lf 1396149973103861782) (lf 123709622509769) (lf 141304358772929)) (node (node (lf 1318945) (lf 2064591) (lf 1318945) (lf 1318945)) (lf 69823216672815) (lf 106390194929469984315408416) (lf 3309873))) (node (node (node (lf 40133852274697) (lf 3506553) (lf 40133852274697) (lf 40133852274697)) (lf 127005875314855) (lf 745549) (lf 1071986469458690218)) (node (node (lf 10403111059) (lf 102265050841116) (lf 10403111059) (lf 10403111059)) (lf 91277957943850287122169894) (lf 1794259) (lf 9445818464106941382832)) (node (node (lf 1269787) (lf 131953878499386) (lf 1269787) (lf 1269787)) (lf 4362543159) (lf 999920078253867162) (lf 3350935)) (node (node (lf 53330676293649) (lf 139654083887216) (lf 53330676293649) (lf 53330676293649)) (lf 9371810785588751483038) (lf 15772475619) (lf 3440961))) (node (node (node (lf 24740957888517) (lf 11274616839) (lf 24740957888517) (lf 24740957888517)) (lf 89464347826477860678582280) (lf 5436448837) (lf 139104396091565)) (node (node (lf 10268876933) (lf 105564391079976) (lf 10268876933) (lf 10268876933)) (lf 62125695688745) (lf 120960776290452) (lf 17181941996)) (node (node (lf 1286173) (lf 1695811) (lf 1286173) (lf 1286173)) (lf 12416524441) (lf 16980353229) (lf 3260687)) (node (lf 8264866511433774596240) (lf 869299194036617376) (lf 61029942616103) (lf 3490121)))) (node (node (node (node (lf 873787397950718084) (lf 3375457) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552483) (lf 1679557) (lf 7047274537)) (node (node (lf 1695919) (lf 15033491552) (lf 1695919) (lf 1695919)) (lf 102816082649251) (lf 909391) (lf 140203907735783)) (node (node (lf 118209782161559) (lf 117659287601196) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607889) (lf 53332287348761) (lf 70927023743073)) (node (node (lf 6375858207) (lf 131954818023496) (lf 6375858207) (lf 6375858207)) (lf 35738356244511) (lf 140202699612375) (lf 3359011))) (node (node (node (lf 188423) (lf 3309935) (lf 188423) (lf 188423)) (lf 1368103) (lf 99135754527527676485877828) (lf 1080992019110232232)) (node (node (lf 14026940553) (lf 109961363914776) (lf 14026940553) (lf 14026940553)) (lf 130303739076749) (lf 101553901350691461298487312) (lf 111225898279995991999184944)) (node (node (lf 84628054252200188107210760) (lf 131953610063926) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015777091735) (lf 14564270233) (lf 141303419248833)) (node (node (lf 35736342749209) (lf 126458199326806) (lf 35736342749209) (lf 35736342749209)) (lf 106115691405487) (lf 141302345490649) (lf 3473719))) (node (node (node (lf 110511187370117) (lf 3416479) (lf 110511187370117) (lf 110511187370117)) (lf 8486285992611741450374) (lf 876635) (lf 1639371844329750572)) (node (node (lf 15944596496403) (lf 109961632350236) (lf 15944596496403) (lf 15944596496403)) (lf 16040468655) (lf 14698569875) (lf 1859795)) (node (node (lf 10404368998033204142098) (lf 13087801408) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737953443865) (lf 1567303803656044572) (lf 3457285)) (node (lf 106113677910169) (lf 70922862583857) (lf 15906660517) (lf 3547567))) (node (node (node (lf 918820095555379332) (lf 12214255623) (lf 918820095555379332) (lf 918820095555379332)) (lf 128105521225897) (lf 7315497029) (lf 139104127393965)) (node (node (lf 10537312389) (lf 11274936360) (lf 10537312389) (lf 10537312389)) (lf 62125695672361) (lf 1761367) (lf 2089087)) (node (node (lf 33537319477269) (lf 14362894422) (lf 33537319477269) (lf 33537319477269)) (lf 1414164371881812010) (lf 9298167940976811278492) (lf 3178773)) (node (lf 1335331) (lf 9445602264933327044768) (lf 1612345848116068390) (lf 3244363)))) (node (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (lf 11611185315) (lf 98530627489893313900199942) (lf 62129453998121)) (node (node (lf 5435957261) (lf 2064391) (lf 5435957261) (lf 5435957261)) (lf 1053944579064430763) (lf 1958095) (lf 140203773452463)) (node (node (lf 6715326495144419672198) (lf 16912842796) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1507492) (lf 6510288969) (lf 8657969217)) (node (node (lf 12819112095) (lf 14362992726) (lf 12819112095) (lf 12819112095)) (lf 69823350956087) (lf 1843297) (lf 3424553))) (node (node (node (lf 1237127) (lf 3457393) (lf 1237127) (lf 1237127)) (lf 56628003282983) (lf 114912455614661) (lf 7449960491)) (node (node (lf 7674638256168252833928) (lf 123155503644696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1062946280693858444) (lf 123709085524113) (lf 132507192107241)) (node (node (lf 119307280490633) (lf 12482797626) (lf 119307280490633) (lf 119307280490633)) (lf 855785096552431766) (lf 6376087579) (lf 1157563658807279808)) (node (node (lf 35736342732825) (lf 126458870415456) (lf 35736342732825) (lf 35736342732825)) (lf 106115691372703) (lf 8302034753247350751392) (lf 3391803))) (node (node (node (lf 6198790635083801870468) (lf 3441023) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 57727112241189) (lf 1794253) (lf 132507057873069)) (node (node (lf 1243008891726479364) (lf 123155772080156) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12819226791) (lf 14832787653) (lf 17114783927)) (node (node (lf 102814874558611) (lf 117660629778496) (lf 102814874558611) (lf 102814874558611)) (lf 12953526455) (lf 14832853149) (lf 3383707)) (node (lf 123705863938201) (lf 96718788228421268288241696) (lf 15637979301) (lf 3162439))) (node (node (node (lf 647185) (lf 12885426183) (lf 647185) (lf 647185)) (lf 8560118009301034123400) (lf 14832771277) (lf 69826572574827)) (node (node (lf 30238247673875) (lf 126455112319016) (lf 30238247673875) (lf 30238247673875)) (lf 35737416572945) (lf 1540282755513507862) (lf 14093889002892771967038)) (node (node (lf 85837127663781805736280076) (lf 15436636262) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12752216234) (lf 69825498701911) (lf 3375385)) (node (lf 1306066984232058915) (lf 1614019) (lf 135805726941351) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p2471845 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x235c30d88e296031c3c2e488e50e62238c57e86e90c1a186c2f38aff8822235a57ec86d11aa144457e88dd0a3a1464545c8a711ae189c5454afd8b922bee3708af9899a1b6257bc22d0832179a57ac6930b9e1802579c4cf09d92bc632d8aef8b96178a576c0f109e12bae18b830b01311fce260809885af02e416b80988e871d0c3f9845895d30e042a5870c95cf190c35182e305ba0dfa0fac6830c2627920f8c1f1011207d2572c499093e1b2a571c1a70a96166a570c3a9065d2b7e3988a8295370d3c54d4add8822178a56dc6830d692b66372834295af1ca43774ad58b9a1792569c7f508b12b461158324959f0e1c4a84acd84560c8a565c66712c92b261d48968958f0a441c14ac587220e02561c0ed156b15cc26684ee87730edc1dc463d8afe1bf2158c3810706067c55a42a985520ac431e828c95831b5c2774abf87220f8255ec7210e3e270255dc3c3078a026255cc27f04020a0255bc29105752ad616d80989567086c13e4ab1899a1b742854aaf8b92178a556c21d06492aae1188aa98ce61792553c21d063d1e3642b878c954b199c2f24aa3890e12143764aa1849e09f254fc6970e0d2a763ac884c95370e4c1ed4a99884a1b842854a9789a213c254ac4110bcd2a4e125834487730ee404c4a9184960cfa547c2d5151b067c04c478f8eba1e3a545c41114e2179a184c30901312a2610c831e950f0eec1c04a8587162542541c66f0ddd2a0626784ee94ff16bc3aac755103129c636b85cd14e213c253ec6dd0a1127ce4f983e28ef71dec3c3c8550f0d29ee0748a6e94f303841904a778ce61bba53ac53701c605223d3c8550f4d29ce28a860f0dd129c6071801694df13440694941928221f400b4a6d8e4e2582535c0f30a6e0522534c36d06de23ba533c6dd0e09283e50783dc94cb21641f049f9872627e2531c6f914c3288c40b4a5f93ea1e7252ec1a702d5296e079832094b30ea437e4a5782661ec63d8885b0efd295604284590ed621543fa4a5386820d140d4812094a31b5c26d85e6949f159c2774a4d8ae61bc2525c56509dd175e2eb8998949316a43e9881b903a206a523c4cd0a15291635b86f91487288c41d45d78bae22244b68a430bae0c7a521ca13148303a41904a0f8df6216650788588f771d743dd4a3f838e16a2511c85b10b11ed61ab83e28baf1ed451186d30bae08ac2f486f3145b13ac192475f8ebe0f922ebc7b50bae1bca410c3dd0ebf27cc374475b909621222ebc8f51446175c49583490e1e15442b285731326235c3af895906e203cc192820f04621d6c488475f91ea288c2eb892b06921c3c399872906da265c4cd88b7145a187429189910dd21b8442389950ebe090434188210be91d6e4c981c705e60e341f287cf0fa61d543ad879f103628fc4ca82410c2e09aa51fc9930dc21b6c4c889db144a266a511c96d131e1ed45114a3d8f961f3c3af87550f622164424832d0df617bc3744a3193de172c2f484df0db11ed64c7896d0ce2198423686eb099e1ed407484f30bc20c923dac96d11121bac4c786710cc211b426786731222199c4cb85d712560d243878a13064a03ec0798017116e28c42e687b50db21ca439a836b0dc2266c4c988f5132a148c30e8a3b84821a0c3748a398bea28de4fd88468f6b22dc267892b069222244c7896d0f6a266c36e85970a9e28cc2878429146b172436c4a338346033c08f47b5932e256417d84cf0e1e22244c7896d0dee1ed407e873d0a52163428485070dc210a2518c8b71256264408384cf06921c3c28e8a2d06d6256417d87b513361c9c4c98539039a13bc06a80f90266235c3c0838d0eaa1f3c1f247b5873e0cbc3d887b50ebe1d543e5885f07c60f7437e81bf070e15e446b8943145f058c2a74a2d916e1474495810706921c3c47a83710c3a1ca439a86e91336264c423857f144f1d7c40084fe8baf0d24387836306be0d8445b895911ea175c36f86e30dca266c4ca89910c2e147437488490eaa20f451386510cce265c515c30114531a0c35b4a278e1e0d8c45b835f12b2175c36f899b0dca264428e834906c223d437189950c2e1ba4424875510321bcc2a8856513260734512c57f0b51175e4c7896d0bae288e51185cb13de1bca511c88912da1b642688a130bd2137c3794a13844208d400b45d7911225b43308a130b9a175c1928a2181d203ec00b4a1f899a142250ec5730de5286e42f8a1990961ed250bc85f142b212c4014a13931e25b44cc867108da284626786d8941f216c3e54a0d8a3a2642505c4cd0a091b1607184d109dd1b0e17286c50d8609ac10785e4941306bc0228136940f03e419247738fca1d3e042874f0ee528160ed81eb0131280e33582310bc9280615f82bd04060a824ffc9f5108d27f626b86d893f7216c41049f986960bcc12083db065a27de3e589f590b61ec24f9c8490303212c3e74153830205f4037815302a227c600180850e8a21543b5474980061d1e3a487468fab1d743ea49ef8aba15bc23649ed8ab615a423649eb800611643a388450fed27a633386ee83ab07840ea809893cf080c14e846988d2005a4f2c2410be9278e12286850be92786085858109fd277e25385550b5d27762a9857b0b51276e4ed85150a3e26424edc9b50a32264a4ecc5150a4622f24ebc41109d9275649885151265274e43c834f1101) (q (ReplayFast.packedGroup 6 0x20342a042cf8f5a0b3a0ffc79703fd06663c88198815b1dd405640858ee202123abc76901091d4e3b6808480431d5c01047518ea600823a6c7510041000e3a6800282a70e2c0a94b6b96d62dd25a1c0371685116624b8458965f0d2c5974a7f8c3629fa59ec38d16792b9e24f8ae6962b0d7458a4a71880a29c24fcc38713f127b620289ec969b133c5a6424980720922123c039048d1a3e24b868e896b124425a440987f61022346c4970d191a4624b86908b1712542c54589892a1622205c3fb0815015601a8054884700ec21144218076108220fc03b083d12ce24884b2896f124425b410d806e043223fc49908fd2d861e38bae85af127c16b4063807a018a02fc03d00bd018601e80608993126426444c78932131a265c4990995131624c84c4824300fc0904125807e049208fc03f023d048e01f812284b3010412c42578082095a350c49f0d410956020825484b7010412d459b893a166a351c49f0d45167624e859c8b3312742cc442b880210aa213c401084d1a9624f86a4885310042144065807a01925acc2dd16c128b601e8b58827b00f409e4183830628b2571c49d15c528ce01f8a3297171cbc5c54bb5929a18544a14bb38dc210943004bb1820e13fa3b7c76f01092ebe36f870c975b1b4c2f447458e8a000a5d5c24104d92ea635a86bd0cfe0c0c52a429385260aea3e1c7d70f851ef642d87bc951f02e45474ba78b9a08325d2c11b06852e8e11b83308feb0a441bf4789852608323a3c15700061d1c3c4445988b21a343fa885510652e865118846973f150c3844b9d807e010445286df068d2e6e08b850696cf251c5b34b998dae193a5cbc29506fd2e5633585ea9727191c1bf420984121b625c8c16b07011e4e3c98084971f1b7438648358b921b8430547c7810a07443c9c76910a61e4a286c66b044e17aa283c5070daa14323ccc8550f310ece1d987c701091dbe41a876e88ff11fc2654b8d8a8e0e025bfc94b12a615fc4a44b7596ea2dfa5c5c3bb07e92e2631586970d9d2e1e07e8330970b044c2844b838c6217aa5c0c11102852dfe36786d10912190c2364b7d8c1e186c4ca4b7b8cf61bea1dec3bf077a02625bcc49f093a24bc47c89a70e162dde1c88b0296e72dcc310861511fd2dd61ff840108852dce47a861713292dc6438862111110c26189830896df0f2c1e6809896db1404400884696d7127c24c86ce96d312ac35e4a318b9228c25b3c87d01312d9607e85790a112d8e37286d896c3192c14e4b5f852208325aec15f030d1d06429874100051f6e42287da96b7041c09a48499092212c41e4761908a1d82518c6db0d2e1802401c6db0ba21b623aac7551005151620186f10dde1514518413d8166008c09e805e96b302cc011813d00c1122e245807696af13cc27a84cd0a712d561b5832696a72cfc4fb83de96a31b542764b4f8ae613ba5a6c55d0a9d2d2e2b3853309e92d26256843a951b0d141a182df15192d1e36b860a968b0bcc3af4a7f8e3a12ac3748a7f10912d0e08180ff13e12d062bc850e94a7092c5294b3f820e0cba595c30f060e0262590c52116551e162908b208f03212c3c0475d8eba1e1259dc2fb06b62cea3b5c76b01092cf6291835b05f62ce254ec0f906411e8654e87a08eb31d643d04b3b8e3e1d7a59cc721038e1d7a59bc18104e11e7e425879e966b08ac1b5831e966708c41924b318c4a1792597c39304822c0c596ca5f04dd06060c0879e965712ac2d74b2982360d12593c38916491fde3fb8458964b06fc1ef4b23822e0d0a590c1c1163f014c09c4b1d822e0da41a14b1b8c52179258cc24b06812c5e10982708ff30e1c1ee474b88b21d2c3fc43a5847a0e941964b1580a614945848b1102692c4e37481331623213c3c1c81d0f0527b62e589ed0dd9105620a85e6961f0d141a080fd072204cc1ed81810f012c3628f86e89617187c255843a961314943744b078b921b8421286270c0d2c0e120832c95ff00dc01c833095fb090430c826c95171574581480190b62002518c4890c8e11b2516c0cb1443151c0b547c78ede20d43e34a13882e13b24f7c8db11aa21b44728a8b11c228841158a13119213440748617145a15944f788df0cc22bf437485110a3e2bfc2784a2d90da23545108a1301d2134427985e11611288654588e111ca236c46a8a210822105c46b8615145a2c24330846d099e28c45834a2d945a2882584c8e51516238420888d70c2a1bb438786e90a3228c426688dc9463144429284ef01e6229a510c8e511b623544368b090bd21b4c36b85cd146228842794b099516238447288db11aa199c330867111c611b44f7860f099e13b42888b078dd22c1638786f09517239446d88d50b922a2c20c823501f617a4330867108da27bc581c4cf09e52a2e2e488e511b623544368a8b142613440748b0309e213cc288856513de237c33086d90bc61b6c30688e70e261ba2581c86d11aa284c07484d10456232447284110bc2235c3108b030dd2144428f84ef0aca237a581c8e515fb1c3c3774a8b8b92239446d88d516062a2c57e86e9160e2c2458285e49613239431285db11c61c7c38888d115ae239a583c5c911ca236c46a85e9160b19844f786f09603172420886270bcd2a2e2e48b0311aa21b43878b0111be1ba4288851f0a462a2a581c8e50c1a179c2f284110cce) (ReplayFast.packedGroup 6 0x324e2e48a02861f0fcc1fc830f157506360c681950b5120ce3d388330d190b1616582c504d531b60818c6c99231a543824c8f90d6234c52a4c8d865609ba60ec7ef189e307452a4c8b8f4e1daa644c62b190f1b8c2e882510c053216118831e99070ea437d437d87520df2640c7af060931fe24884950b4d2bfe57f887698fb124424b86b498f7134c36c4c79837e2cea609c35f07f2304c1f94c7798ea1d2458bc047162d31d6108823904d52f161968bc5065d31ce0e4875298e317342f441f984e207e41374c6f849209ba155c2ab055a084c0384c6d874e0cba635c9af002a002c009884498d3199c3794c67839a0f7a632c6670dd9318e17a827098c32f5c336896498bf01340de813898bb19bc33b8c5898b7199c3388c59935600540058013002d315e333891c98ab199c4714c538c3a0d7418081cd0ebd314617b83011215313e1d883af0ed531361af831e989701340e4813897cf1af45f384b10ed531261c481c707bd006e135801b04dd1a063a287490ed61a043fb4c4787321fe2622c05304d9310e01b8035026d31061af8320987f1ca439a89c494db29b44b44c3d987a273c39889c4987b1c9c39289c09877124424b86ba93e7187418089f30dd130e620184050db130de24884950b5930d6023801f04e130ce4d8872912b530c639a8733138130be17b8c2d84622462583c6e10c4e2c1a615c2e504d530a60db839707bd26864d087311351309e176839507b9309661289690e4a2592612c7290e66273a611c6730de502b60e580ac9843125c24a86f8815b013418184b101590eb62c183ac97cf1af435b84a717cd307e1d58c1d8d0e1bea60bc8f9182d306e33d8602983308bc1934c1780160054009881c982b0e645f14c13877e2baa608c3910df5303e34186f8981b03f409943ad875a1bf2605c40f0c4e178a522c6130d062912604c68317c6301e52186b6980b19843794c0387322c9a600c23701fa0d1a5ebc95d17ad2f260058bc897ff0e841d1875297fb12d43a187fa97f31e943ae8bf897f70e6431e4bf984e209bc107823706460d1406a80fd02692fde32186a097eb03240904bf3839a06fc46f4bf1925e00540058013107d2fbe16f825697db180430382e10d452c1e21285c9160e180417086a304aa190c10085e4942f1be450b84fc97d70e641ee885917c52fa625684a317b92f9e33f87ee97cb17243b887910d7a1aec328867b0bc61804203841b086d2f8e34186fa97c31d4c3f1842097bf1fac41e4bcb846e09b23d4c00b17951e2e042876f0f521e2c145815706f92f762be858314a92f6e02681cb02712d1e029861f04e10a165a3850e83ff0a140ff4bd9922a24743368bd180162f425ebc0150026002c4184bd581ca0c825e9c4a714a92f46009801510291dee06381570ef604325e7c6510d791fe617987f8979b0ea41a88ae1178a0cb25e5c015002625025e4c015002620aa5e3c0530a422c2a5e2c23d178916264098588978b08e45a14bc3826a1ec45704bc18f722efe3d68500977b2d0c11e82e704dd2eee11c821104d92ee6249877308452ede5ba88cb070e233a5bac389071a242218dc08906352c5603684ad015925e60d180cf024922564bc89a1112a27c2569c4c30e56171a08ec6e502d604740d3850894ff0cfc1a186e306fe0a4412b4a73972e004a506c9a30a4622ea4bbc9771345262e4c7851f1345261e26884ec9307210428e882e92ff212c291884092f727644da851d117d25de28a899e92e724ac29288ac92e3231c292899a92db25b450688b692db146429288bc92af24a445f8525132524a6291851f116d243e28385090dc210a2479c5cb0db12356244848709e522d610686d3068d221e44183808c130f1c1bf410f89a2043c0b280d28c0b18143698608910705a4233486d87fe13ca42dc28f0522203404c48578a3e29fa42ac6211629214e38e8a72802f227400b484b912e212a422c8a1108921064348840907f21e441f4831910220c2417c893105d20b644d882c905721b44154823914a208a40ec8711039205643a881490232224408446d911e11b2403c88d100d1f2601987c88803010c200442b893610aa213c49b084d10a624d8428901b223c40644238926108a210c4930841107e249841e88470ff4211442187fa108220fc3fd083d11b6443846c802b0054236400b801611b2009c01308d9005e4c18016909725ec00b4845930e005a420c8b5002d20fe49480169063255c00b482f92ee005a416c97f002d20ae46a80169047262c00b481d91e6005a40ac90f002d20464b68016901b25cc00b480792e2005a3e4c883002d119e23380168803100400b44038806005a22ec45d002d0ffe1ff8016880b101400b47958f921e523bec7c90ef91d8e3e48762810b20540424003902a000a3eec8150fb91e6e422879a8fc721143f147ef90aa2b4a3a2c8550e891fb642a88308fbf215440847d990aa1f623e2c8550f891de642a87788ecf21543b3475790a61d5a3ebc8530fbd1e963eb87a48f571f5c3d547eb90961faa2a0c8570a811d4642b87508f7f215c3df4199903a0662056c81d01591eb640e88068f2f20743f7476990821da2167c841059d008642080208f23210441f47759082208a3b8c8410fd91db642d876c83ff216c0ff4641905a19023b6c82b0c811da641786408a83))) (q (q (ReplayFast.packedGroup 6 0x292a0d6c1ad0db62a7c57583c30fe52a861b48aa09a3306ac2cc4d178f361d4a68ac7250db62a7a689c625155d324e3128c929a230c541b5827a97131a4c2e7860284e709cc22347f3971206b43f94a318c4a28c20d6c6970db61c140d687068143029405085ac93e308f411c89f0823f06ac08f4d0f93ea27ec19885f701fa106c2854ca1820e146c6504a618dfa29842d44a4f81f2293a686c0d50271301e60386fa991b0d443ae87a5191a04da685c5c90b9a096a2c0c6d509e115ee2c0857b14a93426343867f14a9341e011802b04f90ae62558611124508961128075057e0ae432382a09a0b08dc2fc4d03899a275a5b2c55101aa2d923aac75509f934060798231064533fe117894099fb1b8c128834699f7083c1924cf9895616b267bc50b0a0a06ac3b2c0c9023d01c63ab876500e133d607984ee99e70e8417883e299e313342764cef839e0f8a670c0eb0641336602282e504f132fe2e786d898f315742774bd388262bb25dac4b117a52ec6255861f0d752dfe2ae86f08f6b07343da4adb8be6251641287ad09f9248e38b8ada86270c4c1fc47b186621ec409a48ed85c61a821d9c3b316fe03a407d894087672dfc4a885cd04420ecc4a786670bd221f627586f2876731e45bf80f9119e0ecc4768bb5115e0d7411085cd12a221f430680d51246250c20885e90cc219cc66c890913ae14442958533128a25244a5893d0e3a07045898c4d1761248e35385cd18f21b645da88af10fa0ecc4768b7f01aa10b431b880312a61b8c370871112462524083885498f308842e6895116fe133c2718ce10bd121f643e88af176b03cc5bf487d876623b45bf80d510fa0d7443d8951128617341108aab01f218842f385e51212233c2758667129e251449e86f10e1e1cd4374894b10a21d743c24945976e31e249fc61304821a0c1988cbf0be921f6292894310f717341108a9487672dfc4a8822b01f203cc07480fb119e22bc4a085cd19a2253c59a893d037e0d6c38f83b31556179c4848bb708220bec4a18bb50a4a1d7a1d9c22b12a22dfc07480fb12821734668894f166a24f438f80f3115e0d6c07c88cf037e07dc06a893f128a183431986291286253429283b316261ba407e884710a227ec511875d0272013c024887b12460d8454886df07222f8c4a9487b93c62d0a1d9cb7f01d203ec4a085cd15f22dfc07988af0c66250c2928629129a1834115895101d203ec4a085cd19a2253c07c88cf01aa21f443d8945129210746768923020e0d542808809100a1d743dd877502662cfc2f989e3037e06f40d88683076533b61b08a5299b3251c2ae8cd899d707040994ce9944618f2242c4850bd5339e58189f707c533963d6882499c70d5c1808b4699c3251c33086710f51337e1208ca1883a328266ec5c90c0d333607e8579121d2cde59b83e49763041c4914b7f92a22dfc2b98325046a08844a084d119a52dfe6668951119e2dfc5d84bb59286186c5da894f0b923342629c51f16712ec649e88cf06420d24192822b046a08c411088ed12122edc4a08bb105e6134462984f10bb3176436c4c538a2214dc29a89431296188459c4bb1915e0c841a4893d119e2ccc1928909176e08d411082f3128213445d8894b0aca334a5d8c7210a462ce4629860d0c42185c4a78943129a199c2088aae96ff254462089231762335466b88ed06420db44578b7f129e336e39989e899b315bc3d44cd784562d5266ac735183b15943784bb1928e2b5c39486610ce21bc42ae87a896ff18744a5871d06aa148c374884f10361e5c4238a231002070443d893f128a254c5bf84cd1762307442b8943199f104429584f0983b13342a885a109de13cc29584071286014c21e4bb193be16b437c86fd0b5212c433f83b10aa630725bfc94916fe2ec2666c951128e1b54192832104560d244768cd30aa215742b785730aca1ea4467894b0cc21bbc666870f127a0db43998729115e253c29181c10c3a215c3748943109e104440d84f10b5214ac5bf4ccd92a2251c36a832519a615bc2ae87a90cc21bbc2b2894b0ae6233c2a88231121208ac476832106920bcc5db8ccf0e42071c4a783e50e4a1f4c666881b12461b941b1897b16fe16a2669c4f30bc21bca667c71f064a08ac476861d04622424179832106921b544a88cd3115e0d8c4918ccd0dba333a669c1bf167a2cec4a58511149533463188aa4999f33442888535199d334627884ef082215944ed8ccf9672252a666c9530daa0e7c1ee87cb13ea288c581832f0dfa2534370894916fe041c2b288af0a6a13ba665c1bb07bd331e16c8cc69993057c1c04cc7840e0a72633c71b18cd3316111831e8ee717d42f9823f0ee52d963c1881b02662d942d447738ee6107a661c19d023d33061208b030bf232fe3ba87b6808f011c06c8138997b0d8c1a24cbb8536083265cc105020227c2199c1070a3a0ccc65bc7b90f5a13fa65ac0f3064932ce2088caf0bcd32c62c88a0a995f1b5c2784afd86a22bf2656c6f91957290c35a4ca9848209ba653c57f0df12bf6029861904822bf45dd833104de084c17a8b42994b0b8412a4ca384622e52501c5cd140532865e0833094c7298c2d34c9f846a205264ac8e101ea325264ec11b09aa2a6264dc0e506492f7e248849318762f7c21d4c998752325e5818a1b17c5325647080e51059) (ReplayFast.packedGroup 6 0x126424e8dc1108e21444fd87d50f4a07d41f189a7035e15942df853506e20c7c1ac831906021874107826b046e31f42ee86f29b830e7c1ac83190e3e0c0430e8499093a1ba428885650b7e06bc1f187cb13ea288c1978dd50dfa13e44cf485386b20c6438f89af0c3a126424e885313ea211c374851116f21c9c6e74b7992ee1b746f24853935e0ca41ac831906021874231809508ca116c5bc89a31bea37041c986db0dba1ea44d3899f0482214c562833110a2041c3d288bb04d6083c19280eb01c205aa6fac3590936127c581832d134e08dc36d85c90c152de61ac825d0e4e34cc5bc4a6594ca2f8a6f9c221046a37c626884029bdf03bc1934deb81d60c9a62dc20704a92b966ea8b3f133d0c666f5895d06320d241ad8359117623e44d5c0f315990c666f5895d135e316c4d58463012e0234232845b0dde1bcc398857313462f246f788f91be208c448a831905e60e34572860d0c5e314c4c74df1864a03ec07484eb18e220326f7c63104560c9427585ea9bdb08ac6684deb935e316c4d587330ddd37a65208d27063e08d44064de786c60c8a6f2c49b093a144450589769b83127424f8dc09bc70d8c1904de1847e09ba591c6e51645377e1c98c489bbb025c04a846506fe0e0414e818304060c926e6cdcd1419376e24d849d0a52371a6ecc1cf0e9d375e24d849d0dc214b45054dd58936127424f8b03065a0cbc4d3823701fa0a126e9c0f91881374610e822f1019372624d849d0a2214746e44dcd893612742888dcc9b07159424c849d0b7a170c29485350a2206bc4cf8d831175373e2b285bc9b9b2e6c4bb4dcb805620326e4c99f1b8f1b945054dc581860cc26e1c0f3064537061c8870c9a2318c41158d109b7f1c2c4d94dbd8822110a6ddc361063d316e231846518b626ba6dcc32501d203ec4064db781fe0cc2699c6db1a650a1637082849b6b0eec6d9c7290e1536c63948d329b5f0dac5444dad91de36ae1a788ea9b53064c0994da79a46265a10bc24d042d36863318da09b07041c6c14da58cee199400a4da3843a281a6d0c6750029367e37784890de12d260288b489b3b1864120841d0a321ba442389fb0bed01e60c38189015e01e26cdc3a906592fc62ae856f17e12d1e35586870b5e169c0e58bdc8f43187458487a1168d36661dd837e9b2f2e8431e44818d9e12043644d958462281a6c9c2210649364602681369b1f021441b43b7876e0a641bf4d8d86ba23aa6c5c65b0bc936260b183809b0f19743774b8589aa2e126c2c0f909e5360e0298136961b0d6458646418c820d0410682db079d1e4e334865b18d5074e3c981d296bf08741178844842f174410b8b5e983708dc60d4d8182c6062232fc2950cbe1a4c3274d7f8c8e0e126becadd082214dc6574d7b8aba1bb2199c355066533b60078cec93e71c7c4f94169801a05a2525c4cd149532ee2e98cba9af30104021860498fb126c24f8604975331f45d444c9892213225f3c71717cd35de38b8be298ef0d4463b4681892e1a025e2c35117892fa624a8be89a13125c6844bb589222ed22bdc4950af527c601c89f0997300dc65c4ce78696339a5eec49517b904660068118844b002411241ad8e4a06b2676c01119d927ce1ac89f2991f23646474b15838a2c52546cd49151934ae3148d2a94a7003c5294d418c663502679c71919e5312e1ab8c4a8527198c14940598c660162598c5c91661302e2e48c0a97f71c6c5fd4c158e3230525dcc03b17712f6662e8bd896531b945944d518dca3542689c6671a2531763328c5c987f198462d4a6d987e29b262bc67318ad2f4648a8bd08f53251c3d4410f81c6043a215c043085510a602184288527087c14946b19366002c3584d75840e095a6b9c613060209aa6b8c0ef04520c8a6b7c0b300c535b614a83829ad702dc02f4d39882213c2675c6650ddd1db6083851719d51ac64d980150026208a264c6b10ed911f623e84c8910f0edc1c18203053905a60b48011000e11ac4438d39070535a620e8d67900214026b2c6d30bc9358e1c08a210de535861da83409abf15442d34cab99561bfa6aec6e50345356e2088aef8c662bba66ec6e3049e33726acc6510de533763148cdc9aaf198437744278086109a05ac0b500c209f256dc6110d062b6a6aac5d1049a180a529c01114a5354e40084fc9aa3135408d850e895b12b40e785ae9a9f12b42d64641868a06a41a042878cfa0a1c3204d4d89a20c8c6a5c2190452100a6a4c03f00820d126a3c20f0645339667285008c93192436c4d4589a2032427941a3819e068a6a1c3a10d161bea02cc059045a0a02265c481099535061158a949a7f08641148822954b08ac5524d3d92c60bec48d4d3b89de13b407483fe869b25a41a6893a9a730b6c14e4d378c8e0a7269acc4f0ed6160c37e4a1b943618f208cc3bd02320262699c49f093a1c1208cc11906851db65da86ad0ed934c638d863c9a5f07341ab85208347068c0904a4b8a52292a696c58f0e1102d613d80b504f934ae2e4822d043610043034bc991b62f2256dc41d0a2615fc56d4beb8e322faa694c2550dc6095a290c0530a4204e263dc6dd18f5349e110831e9a4b0db453c4d21802a3482691c35d04823282690c013001611b461c4d1f8aa615f42d44d1d8956169a68dc1170dca14b45234a9f8aa615f42d347f38a6a)) (q (ReplayFast.packedGroup 6 0x2c241ad835512ba223c4974095824e144418c89a30e3a018409e84f70a7209cc04a86e882db30744d740978632186c030813d161202561ad8b3512b902362bf8cb680c321443ea884713ea04f418c8499093a222c4ae871f011a0f84497834f050a251c1c9832d046e110448a8223012a0b9404b88db07122c9c62483df1176268c0d7836f0b7e01841934097827a088c04b8c9b044a368c4064095827a0c6442887d51116257404683e1125e0a144a38441122a088c1c9834f0e3e118c04a818307c60e240d788db193605b407c818688831c7c17d838703050a161f089af0de61bc4611813d1bd20dbc45d8651135e2574497834f06321c7c426879110a21d743ea891505f608ac19280d5050a26cc3938b79134607341f181330722041c4b7899e850b0c644ae891505f61c7c04b809508ca1bdc1e8837f198e0a144d3860f14510a16142813c87c304f41b082a184560c7a046c88b10a21f540464183869e0e4c1ee408d935e0c644ae871f0ae6159446d89a3038e11040c188db027a0c6404b808d08ca116c4a3838907c20b9417d89150446280415d807700120a82220c9af0ae6236c4ae85651346071c18c871f027a1bac506894707120f8417d8915088231241a48cc48883127424f8391073236fa1f0c3190e3e2a6c1f08441125d28364d7857311b625742b289a3038e0c640c1c183122a377417d838d157d060e09e809504460c946dc8183158d09ce18c860f04e6269a4bbc3190d4e126c24e8507099a14a428786dd0e7925be24e849f171d23e605286ba88830e441cc8baf136504fe1aa8b3e80c304f4046827904f6008c220813f00c1223e09e8daf093612746a88c411b963132445cb350279221e606850690b7041c1984765827a126c24c86331b79177609e822b1b86126c04a849d0a0e1d941914273827a18a463e849b093210441398b00827b04f447c448f883a13f2142c62918f904f618c861d08c6119422d89af027a2574247892f06a6177442d89a30e3a1ba442389f511161ea4142888715ca22ea443c463012a11941b68d2519c20c7c0b58dd10657221c1c0428588ca118c22d888b0f5204f44ae809507220e0414288bb06da3494670816a850b223c247846508c6116c44587a9135e0e441c081271466025c12e837f18b624bc09e895d093e12746da89b30bba0d4c18c861d10b6268c38e86e9108e2004120832b134e0a144cf857f09fd223e247846508c6116c44587a9135e0e441c081271466025c12e837f18b624bc09e895d093e12746da89b30bba0d4c18c861d10b6268c38e86e9108e27ec4fa8331020e267c14289a70d0617d2142c49b093a127c142488b935e04f44ae85dd091e24bc1a983190c3a216c4d1871d0dd2211c51189f511162c0c6ea89a7133e18f44d987291a65222e24e849f07220ea46d989b290b726bc09e895d0e6a1774247892f06a60c6430e8499093a15942de8b050a661ba44c788510eba360a2eec499093a14442ee89a30e6a373a2eec59f141a05e61b68a5a82ef05e40bb85a8891f04f44ae83190c3a097404b8095091e1b7c37286e31366269c38885dd11760d746e486e9108e0d7c6268c4114462fd45f18391067e080469445dd827a25741b38de8891f123c4d7813d12ba36c44d983190e2217744a3861d08c6119422d835d1b921ba44238851109e288c3ae881b06be310406a885b1792317c4458cd51345222e18c896f11160eb40e08d1f0266277c07e8d0918220d0a42dc13d1ba625722eec13d0bba2572429c3411aba0cfa0eec1dd07dd17761da837f0702223c04b8095011a11946268c410406032c015885b053904f64d785dd125e04f418c861d06021c7c429839108ca118c22d8baf13660e643d4848f024e0d646e486e9109a1e441bf8381175e26cc18c809708ca15946ed86f30346194435b8683134e33f414e82b51b71123e45d824981e6378a09ec9af0bba24bc429835906321c7c180846308ca126424e845b093e25dc5b089b3027a22ec6e489f3035e06dc0e481bf179215b42df83190c3a24bc6e486e9109a1e4442887a51116123c29986f3131e194402986b704de07e434186871a2e092209ec853063204f44f98535035e126424e85650b7d04f6429825d0936126424e85111736267c28c898f0aca16fc20884f5027a11124bbc9af0bba24bc429835906320c0424d846308ca126424e845b128e25dc2888dc911762e6c4cf8519131e15942df85bd03be1c9c5e489b307122fac20889a70c4e110a5cdc49b093a2e6a4bbc947135e1774497885306b20c6438f83010c3a118c2328499093a116c37489f310a206bc3ea87a507ba0e245e4856d0b7e14cc4c78de51176338c1078a0690a70d6418c871f06021874231846508b6268c6e686e910a21f544bb885307c6071c5e48de581d6378a429c3d506321a9c231846508b60e444298baf893a127c5d7497786321c7c1ac861d1b9a1ba442887d513460c0424e849f11761ed41c88baf06321c7c1808dcd06b218744d188bb0dd221443ea87b507220f54353846308ca116c429c9b30e7a0e643d4838106fe025437886ef1bba060c15a83248bbb0c641ea89af0d4e214c4d985dd0e7a0e7c4d1831908c6119422d8a4d1792071c4f98511131625dc5068dc18822133407984f08bbb0e7c194835906321c7c18083d504ba) (ReplayFast.packedGroup 6 0x34c600d805499fb08bc1924b4f844208d441642cb85960cb226cc4250dc2189c2e48b07194a36ca130c2490a22381c29b8261126623f44b088df13260e7c1a587150c421ba44238b4f138625841a587150a221ba442887d5073e382448c84d9137d2bae2ae8aea89b336e433982310b9213942f442618a5a092413089671b72139426c855d0ade2f5c67e86e711e5098638985370a5a381c28882491c16071c13088eb11f6240c1cf8d3084c30924703852d0a6e1c4c70585111c1a09846a789ba84c30924288852d0a6e381c3898e0b1c1a0e7c2d181c704c22644698c57f1a2f373c5304261873e1c4c698839f038e1c4c28889f3161a26e46fd8851136e1f546248e091292245c6818d170aba15bc36982609c1b071c3898931125615fc586884f103616a42a88db91271382e46688c911ba235c1cf8d319a622c320e1c2ff03860f8a704c2f3071a0f726ecc1bb1bb1381e7038e051385381e7038e0512cd381e1248e0512061c4c49c8e071a9f0e7c6cb8d4e9bfb08846fe4e078a5a26ea702c5731b7136b654584f300260054236800b0805197e6d685a386b20d4c49242618cbe2a3a0c6c4ad031a2ee421c843704c20f8c2d186fc9b43058c6d04ca58c0e18041008ca483a702a40e94dd18cba305a053c0a71ba1380e1cf8dfa9c030c946ffc235044220726fec235107d35766ae83249bf7211c5a7c9f516052c7642386e88ee31dc44264aa193f617d253ac24f0dc618a46958aa08cb300f40a4420981da2d3a02cc1170296352458e865900b229d41044df991c2238c56d88d6925f157449740a1814209ba55fc627157d37de2668cbf027a13ba6fac2350442104454b88309bd325945658ddc84131b9408b84cd068a35241048c388a8b1044317844281671b9408b8149028e02cc2a24ddd8c5e35f25d0cba10dd1376e37284cd1401375e0e38dd5871a34ca6e8c0ab0b59373e2a88db88187030c2804dcd843208a44254dcb9036213a6e4c36914b536fe20e843890db100c4364bef97de32f26bac2d91ae936f61fe89750afe13f26dcc6f30de2199c39e4d839b4a360a698c847144634c26dac38d05e62ce201bc0370076140a6d9c6670c5e17926d8c67318e136961a3820706fd36862b081869b070d1c1bf82d904ad357611082351061354607080ef1061353e390851106b21ba43108537133134ce1ac82f307c9018e03183229a530c8c11082351089322e645828a9a4307146a74d1d8d4e269a665c3a319952f862498be09a2f345c6814bff8ea62ffc17683e29a2f15742b784d9197e1b64236800b002a004c2024d038de21bcc337873c99fb344c330873d0ddd338e0dd85a899c31d043bb40638112067c0a1802500c5335638b8d1c90b3312442c8bfa945f133c51740d389aa046c0698ae31aa111c626a811b08e2034a55ac0f9156932de07480fb187131f62b78c0d801600546064c618e3e273221fc725087d02f633380bc9827198c2f44b0d8c422c32576c41915d908ce20c82330bd107960f281d7013102f62e486251a262ecc36386c9154602f42634aa9844e2aa2608c52d1585303600988408007000c41b4a318d8e26ce05e86c8887f28c43338d13084e10fc4d94ab384962aca5fac8f314e52fae1808bb0975f1c9c3824b9b8c3610da5bcc69d0b9e182a5b7c67705392cae33085e895d715bc5464ae5878e0d1a563c13d02d92afe2e4841115ba2a2c3308671151d2aee53985e6953715bc2ae86b0941b15a45064a8f8016004c00a882e951b004c0058015109529ce20c8417149711b4009801507fd28a60098015001620b2506c6710dd928163948a4c9403173436c49ed8a5e159468149b38d2e18ac363498f8602263a4d7c0151021269e4b2865d18c1268e310861d132d267e3928c64931f18743af498b807e010419f497787220cfa4b7c20104a925760e6872307c9251e34b8602925f15bc5eb491589ca17ac2f182050b96004c236800b1871162e36b84df0bd1047e08f850488c716bc29e858a86131334231406180c20c2246dc0611b4922ee0308da0911f0184690411980c204620d6c06103590c3e030830e91170184609400b80c2002a009c061002520360308a728ecb0184595401580c200521dec061077919660308a8e8caf01845b745dd80c22aea2a2c0611519127e0308544893b0184575449b80c227b224cc06114090ac603082b0877301841dc409980c202620eac06103a911c6571850888cb18a4232402d89da00b427744658b9234ac57b80b484ff02dc05e827e88c714ac4eb445b8166017a228c46b0aba05b21f0cc57123e19ac4e64319927215cc4664285882213d2139c673122d08962d484710b5905b647285710abe31aa09ec5730aba15bc5e4409798ae1bca04ac65708a21962030c09500c2263c299876480c326bc04a816d0e6a159418c8499093a186c03085110a4a14642df88bb133e25dc09d8a4a80c326bc04a816d0e6a25743878061027a1ba41a4835b135622ea04ac31913461c7411288bb012a025c4c74095812a1d92112c0950eca0c64112899f1bae269c307849b1a3602544d1871d00c2262c37483490bb9089604a831913461c74030813d0a2a1d9411240958632268c38e8061027a144404a88bb0a6e08964c7861b0dd20d244d540958632268c38e8061012a267c295898f0c36)))) (q (q (q (ReplayFast.packedGroup 6 0x263a143c653050d2d1e10f8db088b319fc5a341a9892e1162031c1a900c536761a98d9c83a712440e94a3586920c7a4c7c71f131d27863718a348f430d743d0471b8e36278264bc34b192d1a361cc868c99971c6c6654beb8e462faa711c36314f12e162e48b8497c300ec5f04bd38a6e2f4a586c721161937ae36f86d89ba31b946e84aeb8aca2baa506c72714192b9636f8ae496f31b6c5bc4c5b86da37aa3c9c6670f250b6616c8c5a955317245544e218c3a22a270fc575038529fe6f28a7e9c3b18741374e1b8d6e1aec23984b299ff2a9c18f8a7919fd29fe1c083631bc60dfc53c898b063e03bc101846702d6024c08a8a7f13cd300660081369c3319c45e849af8026002c4d747198f2e10e2289c7190a2531ce0db8c7298df07e46374d9791ca03946cb4e1781821d2270ac05304dd30866108a431875299638c83990712299213dc24b04f5341e68380b4893708ac24d45a387aa168a709c34f1269126e398849a9b570d3c49c45a38b4636aa708c2050809383e36c81a50a9a0e0a706c31f14f237d2701c219108937fe1108235002d37ee1fe85f28937199c24d8cd09bf311ac5c84df7919208a44154df5845637fa130c8df17e609826f9c20f063d306e4fa8a231b36306c37d4ad584422b526cbcd9711c937a649c83611205375e1ad88c48da319ac3684dd189aa046c2844d9781ea2112671c0530c4209c22bac57519c5353e1148219002d2f164988bc49a3b0d841904d1786c23312677c21904522102238c6e508e1338e33886f28fff1d8c3ff45618aea158460646778aea19dc3794cd9827233641f14ac38afa1bf215ecac3057a2742666cd2710462036077848b846a0c9a15ec2a1158625a44e282491276241415e8e050916239a16ac41105aa2c02245c1c7069e1c8424588510faa37541f283df12420c041c88393139e254c337837f07021bcc14a85470ade1ac2245c0f30e422294586899b0a6e0f46208832505ab37cc27842bd81e625a470288e707120e344a98921064a2ab4681822f0aba15bc41186b1021e2034332829507a2022c16a848b0579325e1208d7293e301444f84c7994462f8a5ffc0e106452cae2e58b2a93ab0dbc4ea4be9899e31e25c2c6290bcd2c1e6fc88dc958703cc0c68aa586de0c8250dc62d143528fe2e68a94943717245524a198d061bfa4f0c58319c527565448a791ae220c2150c36f054124c624b84950dfd21de10c8229107d1f4e0e38261871a0f7a0c6c18d138606343e989bf04c224646818aeb0cca1bbc649873c84c306343e989bf12c21c5407988fd049224cc1a5839f04c20bcc2e48e0511be38241c687cb0f9e283c4fa8a230eb619ec196832f0dfa08dc43b89c10cce18946ee86030c0a1b8421348778af203f444b88fd0d4e187437484f9136a1334583890e8fa706344b0871501e623f4124893306960e7c58189f51c0a1f2c46f8e090c9b2ccc48c451386960e7c64b42098a26123a0cdc57f0a2633520c6c18d12ce0824124818d11de168c3898881124a09843e9895f0a2a03cc43b884719d20e441d4893d07020c941bf89790406066c27784f10aba15bc5eb864b0532193462d86d90822177c37384270c09066e26784d1080605ac012819b028921de37486210c3a37a44ac47d3831a23bc124892504c2133407984ef0aba21dc1d4893d0fa60c9243bc4cd01e613c412485a30e262204492841112b2147c31086e9108e27d4511832f10b3333437e47d381e613344408df51aba043c089859b121d08260c6826112ce08242678573149a1bcc68e873c834b0dfc0d28382838730145e8418d849206340e189030b461c6c49c839f113e21dc4dd41c3831a1c6c13087d3073e070c47d857f0a2a216446481c71a2d21661048573099e1bc4379873d0cda3742346c71b10b111665da868d08b220e4254874e83871f4c0c681c290ef15fc28a863d10ca218c42f87d50f761eb43ad832d1606278427e8b0d0dd208f45f0826319dd070e12485a3073e03cc70281c30e36381443b81c7166636e42a889310afe14545304931936e245c55f82f3071a26443108c5283870e7c38d8b031436070a43bc9ef1b2e23723e9c18d0e360924475893113aa15fc07988771b721f4c2a88319103628fa43bcb331b72241c6eb8318831b21dc4818877099a13dc13082490b4624e41cf871b01e613bc2788551080e10444cc851f0c422c346fd884710a2213c4fa8a230faa1e5c40d832f031a0cb243bc4cd0e3609841248ac310ee23ac464839f069e03cc0e384ef09e215442ae856f182e104433088f50a3e215c53089010af2286447f86e116622e146ff4a198bda10a46a7487784c22b0c27b82490b4621dc1cf81c31bee133438d8e0f161a03cc27784f10aba29cc2088e0d1329070e1cf871b0482185c7018b03161a27bc3db89f51432071c3ba87cb10be17dc0e18c210dfa00ec20f85830fc62ffa43bcac3099a1c6c43b8927119a03cc0e384ef09e215445f884110c7224ac479851f161a1b84423884f126a288c40d8d430b522fa42d74e0f899a1c6c42887d51c1203cc27784f11666157448d8a731c1b1b8465f4e0b8aba29ca6fbcac311c203cc3708df6831b08f40c64aa18d062a82703cd090df506960d2816a983303bc60c4e018482185c2fa4dcf8482366a55bc21d156d353e28381131c01) (ReplayFast.packedGroup 6 0x4445f78342822f26fc47f8963138e1c3c39e8363022e083c6e141179bca238408b86a9078e292a08bc1c706c618741ac8301131e314c59b8515132a01144db811714d50876192822f043a20b2145c833051501d603a8e3e9d1b393c4e44e89937e0af47444e81980a1064545800a977b2eec5de48bb917631c2736c6d709a239b42014e4f8a46147429289bf136e27b44ca4d67883a359a58dc2411cf90da636d8cbe80bb172458d405980ba14b41b486e500b10846108821313d5353617783030edd34b639689e8998734b4460464989c2353209dc6490e0d032609d80c91985236e299856511b60a125a2c2fb0e3e1ba442486bc91b7159446d87270de1236e07480fb1d0215944118b4511b624825a2c0f3118e03e4473859f0a66159474781bf1c9e273c746890513ae13344de838d0c3a0d7428e8b0516893a3e53686f09d1b22947374e818aca14cc738c4cf13ad399623680150016004c1ff840309d9393e2b28e349c2b0c0c13748598752216251fc62f147d384630c8e149acf041c6b34a278382041c51385169be30dfc72c87069b7f13043674d2d8a2221a42e48afb12da0b5458082211c5d34662e48b0113ae2bdc10d8df099df14444bd86e1099a109454c8a0b0356166c2a18e4d0db131f63ea8c48975f349c7174a3587aa0d247428a35148233ba569c0f9031523b656988ed1a592e762ae8c7c97330f1c56c4b57838e2d2e1c683e495a7163c5d749478ce230321d5c29b06fd0b261d5837705921bea368c62d0d7f1b6c4a3402b805603a411088308cd31594276465989fe13f40858be083eb27ec0fa465781d20c922ecc6310da115c601f865889b70e4c58142dd846a3a3208dc0f90642046c103c5710dbe075650380f90aea30147388cd282370d8c1b083490ae21b7c6e980f91b2a2e7408d85cd0442075436c84cd099e0b7432b866912da2dcc26d8407040e179432187070e1e176437442078dbe176c31b869517321c3438382070e5634641a344db8bd2136c2f3466988222d2c732465781f21b7c2b886d9099e13341b183611ba629cc44785e90bce19a426d8b4b0e7e1c1c3848bf70126166216ec5cd0dbe2c041288427041a2de430582dd053d136e5ab86370e561afc38341d5823608842e6800f1b2a2e741b18361069215c436f83cb079a0cd432b820d053e11ac4798647099a2b54638860d080e104426d896d084e2de431b8dbf0dd21c3c648859903aa2b4a6dfc96d0bb3213c3cb89c9120623144dd899902c3014c6df411b914215c436f80f91c2213cc27788f3082210641ff8a730bb20584537854f0236163c7404e118dbe13447278c38973b1bdc1e38a07199238447278b9d1d1b08842014e4b85e6392a708c57101f213cc37b83c7140e37ac6648b9d005e3842732c6df0bd2196c321873f0e0e39943824e8b8c2e37d2744c523118115c62af8a070ae215cc36f888f1c9e088447984d110893a1e5808221046a1002742ce8311de0d744584e8386b60d644544e8186460d8c29c4281845618c41404e7f83ce079415e4e7d883a18542fb4e7b86be0d02703c4a5095e381a73cc2430661363e24b8d8f0d1d39de1c9813e9ceb1bbc378855d18b939ce08389ba9b03157c6c04e71899e223a207c40f111d2e5629584288c6b18d411384111729390e5398e4296832d0467c49159b3e199c4cf8d7b122939be299840c996314a4658427d8c6209f256cc38115b2068c7144e6d917617a2735c50f11252f6662e8bd90cba2472734c1f904de08fc65c4e6780ca02fa524ca4907bd39961e685989c8f134c2cb8e469cc72a3432e89c090430c0430e88209cc335241b0887084ef09dc1b84aa3954619c455742b792960e4c4994189856e05840c44e5f896216ba111c32504460c8272ec3931271396e38386f1173e367c3778643111d396632582dd0d41395e108823b03fd15ae472856b138539560d3854b0b3136a60c78da888f7267423d4a5d8a962972729c0f519f9394636f8b6115d22972727c0f5112308d4192447b92ea224452a407388f601ca591c65d179129fe00680051081292e1b1898b1bca0c841c08a7f1c462a2407788831c5204540b54a2586c62c8a28bc5171449088e1118370881b1044319822b0bce32cc36985cd196d0c66466831901cd023608385170119017e01684ed081a292a011c4110892110c05b805f004a008c6594e4d8dae174471d4e4b85f62402513ca27102d28661cf8a18811b023459f4e498c8e0e0a723c50f1c8b28cc2a744b78eae1fec25b4e438cd2178a720c0fb01d2212a308c6110c2623d2073c0e709dd38fe07b818a806b00ec01a843a90b3288c4fa885915c12d7e5af891e9c7b290407d88449c7700b469d4e3981f620aa073c4ed005a039c1ff4e3781f603a400b4d8b8b96362a71ac73118c903c620c80f109e938ce01783fe99170bcc17f8c8a93e3012c4f84e31853632ec32782e104b1236e46d86f29c5f03ec07488409c5b1b641028cb69c0708a47014e2b807600e42fb4ad986c22b64372831f06422a244c5811b005630e2714c37f07020d84714831f06422a244c5802b019611a256cc36115b138a668b8361198e0cfa713c223064938964fa8b3e9b63002c00a8c3883a7074c35e4cff93ea08f41964aa98c522aa2354c16f07122edc1b18cfe88b31aa422c498f86b2)) (q (ReplayFast.packedGroup 6 0xe2462487cb13ea1ef4197832d01fa08dc1bb83790506053c53d887d00e20c9407d8ba7105901c618e8a6f169d019e4a6802512c6034c49a88e1140e2724390834f072615cc03389cb0de6267c4e38071118202b448d8387104223fc1b78852815b272447085730cca19dc0c48a2880e3271c012896301a624d41c981cd13e608ac47f4067804a27242b9859f0dee36e2012c21d004a271c39989c8804b009443e821d07ce0db459b89bf01a624d41b588ff1392019c32880710de62e342b78a2880e30d2438788c10a461874374884713921ca44e5815d109e206c42887a50eba288c3de89f5134a25f444c894d18da0ea45708d9b14b21bec07f82390afa18ec35584590b5e11e44f58743008e203c2ab406781a624d443e834906d623fc10e870f06da230459b89bf0a461874374884713921ca44e5815d109e206c42887a514461ef44fa89a512fa22640338071129a31b41d48a590df615f433f8459035216ba038c0711236019c069893510fa0d241b588ff043a1c3c1b688c1166e26fc291861d0dd2211c4e48729139605744268791109e206c1f389a512fa22641bf828d050623840e08d1f0b5e16a42c184c917cd01c603380d3126a21f41a4836b11fe0874387836d11822cdc4df85230c3a1ba442389c90e52272c0ae884d0f22213c40d88510f4a1eac51189f507ce0f544d2897d11320bdc58b86bd0d6e12c4253867f179a2f745e2894d0b520ec4627837f038201c43e28283071e0ab2033c55101a624d443e834906d623fc10e870f06da230459b89bf0a461874374884713921ca44e5815d109a1e44427881b10a21e943d58a2313ea0f9c1ea89a512fa22640c2891b00ce07044ef8553015a25341bf87f50de60ad41928657027502b66368a590b422ea2033c91b01a624d443e834906d623fc10e870f06da230459b89bf0a461874374884713921ca44e5815d14461ef44fa884f07da269444c88e1051a253463683a915c2366c52c8ad30df603fc11c857d00ce19fc056878a851b21f410e83e70fea3324729882c830b0bdc63a8b170d7a1adc25884a70b4a19fc5e68d350ece1e9c3e287ef051a347c1c782aa804b087401289cb0e522722012c63910fa0874387836d11822cdc4df852301a624d41b588ff069226944be889913921ccc4e3861d0dd2211c428884f13ea1ef43d2881b004a15f42c1815d176a06144a684590b5e154460244599b3608e457080ff075207040e58bcd0f160bdc58b4185966e26fc01285830c7225f410e89c90e66271c2be889901a624d443e834906d623fc387836d1182148c30e86e9108e05745da884d0f22213c40d83e7134a0dfc5c982950de6246c2a882f717ce1aec32a845882bb0ebc67f4025843a1c3c43e836d11822cdc4df852306920dac47f89c90e66271c30e86e9109e206c4238a2307da0fac1f380d3126a226c52c894d07020dfc5c983b705361bcc2a885a90b4e070425088e1192a33240ae8185064a20b404c8025017d08765c089c8831303e4503818904392e063778d9f0de219842ae8a28968f148c33389c70c3a1c743744b3793921cd437885690ab6355c5144b0f9466141a56cc1bd1b2129ae0838c5f036221542808be1047a0cc20d8c103036204ca506c6d30e1123b636e870682a305441bc487d9a4e290441680fb169e0c9a429ca41151220b4114883381f60c9a40fca4b07020dfc56c8d7510a504ee07d882c81a704ec07d80e9105a034c238c35f1a4d04ee62080d2822f03845c040d3822e1b7c06989bf139215943938a0d133e1bb433088ed1451045e4e489630276045c0748d1d11fe13441ad89cb0e2a034c4df8565166613bc48d853305e626545b98b0910a21e9467d8ce28277045c06989bf118214d436285651391045e4b189cb0e2a034c4df889b022e035407d80f901e620b447088c1037e04ec1b08219049639bc460835b132a02d4292860d16262c2407e8851067e1f543ae839119b104ee4b1811701e623041ad80f911c203ec41689cb0e2a23fc5a785cd02761f3c3ad84710c933a3437444718c1a2a545b94335899e138c736413b8b9a0d6c0df8715180637544a6891b190a0a44106833506fd045e5a7832481a727244b181170dee167c15e88c1039a1c8409d88ff0c9203a4268883311c2034c4db832508e2145c2a88cd288e3207c3ea8dd51666246a069c0d3172a11c2419c59f022e1bdc70246498276258c08b86f70b3e0af446081cd06b63a245a78325169e03ec07c882d11c21734324891b0ce621f45a3464991fe0e34179898f1672271c6d98b7282770d8468e80fb01d22a24416411792c6272c08b89c902760d8c36f80f3064637243548b4e8277272c36f88c1039a046c5358d171732246c5db813b138e0bec419413b939623045358b990236345c5db8361039a148c1ad86df0e42199c4e5889b0dda35ec2a8856f0c9228a4648813b0af20e445244a6b839a148c36f88ff0dde1bc46cf8e5b0aba0e4451489f30cba271a08bc9c912c629ac47f8b0f023623842cf8725138e045c30e88c1167a08c448d4b0f823623840e386df11360c7c1b188c10a46272439289c7131e0e341c483251236253465b82910c1129ae4e48963023623840e386df1a2e1c9448d89c7071a34f4419cd1d06c2226c06a80f3196e2304125835b0a462c3a354c3630022) (ReplayFast.packedGroup 6 0xe041558df906fe2884611829c841727ec4fa80870122023c4508161001a2cd44388b030482185c1c883a90bea2d9c34182ab113a199c6b14207908e288c4fa8161008200f4006839f0df61bf4197832d0cf6081c019802516062f8c4388df504fa2272019c195109e1e5c4238a2302c2010c0208885111a00cc41a8d790c52189c449860d0c4a21c44448585021213e427d889d13e2381c21d4207944605841cf86fb0cf60f5437b88a10652010c0208207113617246bc86290c160dc40c686d501e61fca103ca2302c21bf42bc89f51142010c007803f001a2c0c5f188711bea22741b78cd114fe1b4c36b813f1cd50586048808f001e0014006887902c20dcc10386e30dbe0094452820b10620f3c38a839913160d24450836306c229fc438828d108e214451187d5182a2c9c62383e1143a20aa105c20b166a21c2105c879007e0104105833f0722081c36f88a50dc6009410e889d0e222f8c42f875b14b60a3643c82070dc6009430b86e5001e00140068a7f13060d74374421d99b62282103c28d02c20dcc43c8091011e010401f82070dee0f3c1a3420790f2010401f834510f2010401f8cbd055a010c0078005001a208c10e88971962224c45088db111214641a48831071e188437488510faa058443c8041007e29fc103834710560e44593438f9cc221e210ec8791cc2003c00680051142208c10e8725113a21e4020803f0c3a32f41c7421d90f23984450800f000a0034411804304ba08741c7860d0c3a2dc401189151139087610e8878871f167c1a4800f000a00344118831055a22840b08879008200fc4bf82070dd20d1c4158851072231f21b3c56f08d90ab60078005001a0ab44258721051a2202156c8a10e1e3072146c87906be35220b0c8790122023c0438b6702c22284146803f00822b940078347076a02440478043148e1334294850f15c6166c23585431a060a741c1428d807e010457288a5001e00340028347076a20c438a8391068a0d2404788931142087453f8983055a20ac0df8e6113e6227463485510aca28842ae856f1096223c2bf8d6d05190ab645081d58ae6075210ec03f008232f20b0c879007e0104047808701222d9c57286e502c20e441da83391142003c0068005043a2a74415421d914a003c00680051062224c10e884b057a14542bf8a7f06b6003c00680051062212c0e388a50e2a36e46428551051b21d41c68a48843b003c002800d0aca087453f8983037e0c7c3788731113a27cc6fa421d8a6a03cc2b8416190f2023c043809116ce262c10e835f0dca224c146851d13160d2437180250daa00fc0208ae5114a003c002800d10621c541b088710c2e1ba44278797055a159c52780f90a6613cc444840702c10ab638a86170dd221343c888510faa023c0078005001a20ac0df8dd5102a0e0451088a10de62b7c3288a2b11390aae048800f143a0dfc6c48b9316de11b2146c98b06c621a210ec879131600fc020808f010e02445b38ae5043a21a41b382bc843b21e4047808701222d9c4c5820b1142003c002800d109620c40e686e51126145401f804115ca2294389898b06921b8c01280911c5221c41bf86170dd2213c40d85170aa21bcc6818b930539082e1af8878836b230c48089b91b4e24da0d4c7070e1206145ac837e830b004452e838082830ed41bf40f189562a7c0cd857f0aaa16b469081b51a121be2069c0a31a1102b61f983f9062e0ee203cc55d17b1019e266852d09dd009603c89c9004a258c0698e13126a0504378870f00ce26fc0d487270e62272c4e3839f1a7a0f743e7875b01e2061432488c080cf019c4e481410de21c3c379807901a600944b18e131136167c10581af038e073447088c101f2281c54e8da1057a0dbc60880ad133e23fc4db8a29138e14545c983911041082e4e481410de619c44e481410de60874514828d01f2082c470428d899e334c192420b9392019c0a086f30de21c3c03c80d3126a00944b18e1301e603ec07488c1105a082c1bf839107be1f2c3e789f50eb62d1c47f832d043208dc5d3420b81e6230407d80e9105a272403381410de60a4410582030cce246c0128963138e2cf43068a9516f9050603389c90aba15bc2b98a29043a1bbc0a080fb01d2069414d882c843b19844e44141864a08ac4e483210aca26fc01289630ae623840e3855100f2034c709889b11fe0dc415e8725138e215c4c789950a220f4203cc067139200944b180790aba15bc2b98a2911c20e3448d8295034a03a4599407993920094069889b0de6087447080f9140e2a7403c80ad891a121c46a818b09ea13446a5814106e101e603389c9043a238437980ad01f2281c03c8c05145101e622f8d8102c600a403c421d939200944b1838d1846246a0d4c9c90aca308a07fc62f01fd06263178adc827708ac2f540ff81e635f2033c94d00ce26fc012896301a624d44e4834f0aca03fc07888c11c9e04ec3748185830a14cc5b98b7d0936271a0c2c565113638d44e3861d16fa103447f40f18aca14d407986c501e213d45f4882d082238d453982a10c6e198456a413b90a21f5442389f5004a258c069893513920d3c1c9813f164e26dc4708529156903fe387871f18ca271a033c0670a22148c28a851f118226dc6e0899480e3133469c4067804a258c39080d3126a25341a7839300ce))) (q (q (ReplayFast.packedGroup 6 0x146a541ad800a06b2187c005061d1266002888a88d300144414467800a1d921ffc00507fd1016002840488bb00142334403800a11a21dec00508050ee6002845c85af001448742d1800a0ef215ec0050bb90ace00282d68563001424e429d800a0ac212ac0050771065e0028a708133001404c418585a60952007c9651b3225941dd800f0e161c24407849a801f25941dd8a871726152c62c8489090e003c4c384f501f22972007c96507762e4c00781970b720fd4168829d0406281c0c2400f92ca0eec543854b1caa1b74266800f0f8a0acc2d08b58856731744e6419785660a3c0028499171505f620f85f682f71e943ae8c5f00a62ef409a41598e1e2932055c52b0a09028e00283d500e6210437b82bd08ba119c234887480e7049c422835b0cd2028c03988808147208c05581270cd20354051866910fa20b442540ab800a0f540938403080a1174233846910da15cc05587a91bd60694192822313ce024c1e48b90815700141b9846915d61c8409e81270cd2221443886df10a220fc3ea8dde81470014403846910a21d74039817b15d61c840e68551109e206c2d487d51046028c1ef81970f920f9416185af01561dac3c3813d0f1e05f409980c70a7e0564434888482f700144118403080a21b436c8deb01aa21f407c86dd107e212c415876d105d028e002812707aa100c202846915d604f41c688150db237ac36e883f044620bc06a876c80e71c54422807302f61544051417b800a21b407c882b071a308c40a40a3800a213c40d88510eba049c1ea8403080a11a42008aeb027a07342d48517071a15e441788150db21b9411180d509ce221a039c005108a1c54427881b10a21f54201840508d201cc051886d15d607346338517073e20bc5b1883e814700143c787d508ba119c23480d501f220ac0df8c0302fa0f7c3d4814f158901ce00287150f1e1d743ea845d100e1f2423384690aa221b406a80f9105606fc60183e507be04cc09c87a905860e441cf83a301fa028c1c0883f1c521dac0a7881d0ece05ec6ea804700e522260e68516910b001461c4871800a0d6c2348881104621c4575882d8e4220b2440c715105921f6002859f104611a4422872710f32bac37848758b3e14d45758e6490e300144a0840308ba119c234803f106234ec436851101aa03e441581bf10d236c2416c82d0dd121a61ad86df0dba20fc4178e77020e295a429c2f70d6d20d66b480fd0e2225dc63c411f823e142a416c0050c1a0ffc2338405108a179c2f18c3f0c3a37d2334c00507fe100c288866912fd207e34d83c30e1517b62f6881e8d5317b4354480f8bda3962012cd190049017602e8024900733bc01247f395f600921b4c36900491f162f68df08f173a1c01246d18da2009235fc6bf00491d0e2f68bf68dcf2a8c01246e398360092370ce4d00491b6e57a80248d5717b471846a59aaa0092350ccdd00491a7e554802485ab0b54012469d970a009234cc5ed160d1a5e50d80248d2729d401246778bda360a32bcca50049136626c80248c9332fc01240bd817a009231bc9e1004910fe21f80248c5b2afc012462b8bda35d2232c4650049085e10b80248c5334ac012462799260092312cbb30049182e5f680248c0f2abc012460597120092301cb310049180668a80248bff344c01241ad835a00922fecc9d004917ee60580248ba3322401245cf990e00922e4cbe5004916962f68b728b43200c0124585960200922b8ca990049094e1298024849b0934012425184a20092212c4250049155634c80248a1f1a7c01244fb8d3a009227cc6930049132e2e88024849f093c01244c98bf6009224dc6db00491236370802488ff18b401244798c520092236c6e3004911663138024885718ac01242598bda096212bc5ed04ad10a62f686a084b717b412d43cf8c1600921c7c60500490d9e3018024855b181c01242ab8c020092146c697004909f62ff8024843b17f4012420b8b9e0092103c5c9004906e62f6842a82c317b435240918bda10a2047c6250049021e2f68636806717b4373400f877623b2002c8a100661c3c00286f0801b19743764005800a159444b4005810e00cc0078005001a1c8438e871311022274411865d15ad021e043855d06cd021e58280328087014c5d540418462172c609403f8e521bc201ec355020606e45894033811e021c01e803f1142081c01980430dd2144404880f3008215c40a285730aca0db40f94043810e2284021803d001a18340b08411088e1124299820b08fe132c379420b8c1a199c68985eb1d1600920b0c8a111122dc430d8615113a286c44d4091801e29fc4508005001a25fc4c1852513da2222020c51101e6019c14288930a322222019c00f001a001445080870122023c1038033041620c441188510f4a1f540b08041133e308c60286f30de2227443a829d0ce21c9c22082fb08da212c5b38b570706058c4154041840e22840b080430082003c002800d0aa215cc2b785650aba20ac425846d038e2de433085cb004a1bbc392889d10ae22242088aef0bd221c41078c968417003c002800d10461ca456b86f11b3e19842ae846c840f0584194835513a60d4c434887101e6335a019c847144627d44508161040e2204105889b043a1bec37e832f065a19ec019421d82c202440478087001e00341c883a916ce) (ReplayFast.packedGroup 6 0x12342128cf690f31854589487586c20c8a425c46d1ac1207e63b826f009a1d4a401c35f06451c063178a948da3132c12686d08d8708645aa46bf941a207c38581e50d860fda326c53705a9161e63d8a7288e3173420242b7811e081c35f4299882232cc52884f284c3081c36c41998f8a13c20c6c3511b9d04be26882dd14a1047e274832281b31e2c07482d480b7270c02d896104c223f408f8c4112660d4c0c6870f1862187414c88bf01b20904192812f017a1ba44c9851107a104be10788510f4a30bc13540d9840e016c4b0818d023e270c19083e7064a083c14c88bf04c223f4618861d14da1c3c620893306a61fcc4da897b020e1ba44238851109e27d4400815d0eba1e94570894b06fe0e04101814f056e030466488df14d62b6406c812f12320a5415a8aeb0de504be08382f718ea09c444a812f0762161c0cc42b7922a212a14cc05b02f225820c6c1591385047e4e1811f02b31bc4377866115d5047e08f891904c223f407988bf06ba016c4b089c30e1e29b43948c310c3a0bdc0c6893302b202f43748993100607d4120893f0f3a04b41374159831a24cc13088fd00b625844e18c3114da1ca438780f3117e390407c88df01aa211c428875d02b2255c0fa8802831b016c4b084711c8105661ae880113ea07d426587f314d626d208fc26111fa03cc45f835d1c82270c02d896110ea2a9c4e0835f0c3a24cc08f870f14da0f9c3fa894b19320ea426587f3136a25ec098cb3f13fe1ba208fcceb10f1016e13088fd13860d6402d8919023e264c09888bf12ae014c0ac80d501f22fcc09c8783109e02f4387871f1ce9056602d864c8263016c6168cb4823f016c48c89c3184610440208aea80b7016c4e2826107aa063445f871511fa0d644e18db90ae62bac44e86610b961f3c377875b0e7a06244c980bd8c422c2202dc26111fa0d644e186f7017a226438f861d023e22fc0798de311220c94499820f0442212c268810f11c2334c2b98aeb11be19842e588f306d21bbc64b87010e061e7c3ac864f07021f3c426829912f237543748099035e14444ed805b0289047e13088fd0dee270c44c861d024e047c450811b1119047e4ab897b06121b740ac40bd9386098447e890f117e047c36f811b017a185c09888a112ae25ec1848159899a236a098c6f7113102f608f811b121e22fc4e1826111fa081c05e87f3138225ec30e88a0823f246c48788bf12960e1c13088fd06b20f544e18933056e0dc449a8131017a270455e88210a22255c4bd878b099a047a098c2f306b2185c4fc8b2f16062fcc09889f502b22c7249ac49b153a2fcc4fc491b921e0f5413089c309a203a41928a4119a60dc457586df11e5243e4a583870dee098447e835901e6378c44c82b70e3e208428883d1121e276a48ac9c3046a10645458b2b15d62a3427986710dae17a2487c0f31386133447048ff8dbe1aa2470c6dd00ce236e4798aea912303bc44840bd8e4a02f2460c6670c0522961b1880c913b237c5f98dd4912f0a34382488d87aa0dc454e42618542225c4468961117e270c115889d04c22bac184899312ae186c6118919140e228646f8bf30a170e3459d4261911a258445f889d099a08ac44b871f06b6270c5958661082201744c989570122183c37488a1108e21442b984eb09ca288c3ea88df17e63474499826105e2229407e82d70a1615e436e8a191389229637488510eba211c4fa8b13026e036406b804f1cf22252178c2f107360f8a130c39d04c2193244ec22b111a258444b871f117e0d6c4e189b512f6227430684790c661ba44c98539108e107440088a51656198445084eb1a3a24cc0838500914b270c57588a10ce2176c5798a8c91431bcc4e1489d917e22744bd871f06b6270c2f38a951556179420b89930a7224643308a8d0c360bec5f480f911be2fcc1c6875e913b270c36986d70b9617342dc8aeb0cd213cc2088538913714ac2b84897912e390456848999382270c4e28c3d133e1bbc6cf855d1cc5225e4e189c1112717346f6488d86d636bc520884b1b9a20ca02fcaeb00bd222e10584f90c9d221e3308d5a9107086c59541bd827204d40de8b429103132c43ec46d0db1016602c80911a3521d63998a82887f109c15641b3872e06cc1ef40bd851a02f421f487184aa0e0242cc6610dd921560ca86fc906b27ec341860f083a341441a409b81360262153c0f300cd02e61f982d3033a02e404c414181de349400b40ad84da0a9c137400980122732007c0110522368c0d24009929e00240078673187e17340b48016801f003c4a78965001221644168673187e19c426786d902d2005c378870f10d2167c0bc80ad166a349c6ff88c312020f9c1f683eb064a281c1bf838101aa01f414b81670132050418484c51ccd050649b89b90066041c2c28855132d02b60a080ad04063132436c46d068d21a64e08c31183921662358c3f1399002600480071c6e37fc192482d8ade157462c40ad86be38dc190400f92ca253c00787291399001600280ac866b001419a481d800a39fa012c00500490b7600282dc9007001440147c9800a21623e2c0051c651036002840c8ecf00146d840e7800a039a18cc00506311d960028e2c8dc300143704669800a38ea16ac00505a90f4600283d08bbb001443641e5800a07922dcc005196d01860028060893b)) (q (ReplayFast.packedGroup 6 0x35aa012c459040e2b72011c42501550036014856501d6256c0148025017616444d887150b1a164c09d89a1135206b401184cd19e2020c03f8407117200344c6861503d90036006805e83db124c2488b090a4a22fa05dc029027626844d481ad01d6009401185c10b7a02ec25e80910a0e06742668ab509de03cc0f641ad805214a4012413b804600a401286a7027626c436e87270b221c2438282e30e86062e2b286ec8277008c30780eb12b61c7c0148025092a125c24884cd0aca14a43348c21060223dc5448361125a0e7c6ac8caa81d7008c66d89a901d61c4426b8495035a303a077c5690de903ae0148735004a26c456b85911262190c5334029827600a44ad836b1b5e03ac520880681d700a44ad813b045203ec5aa405981de2d52014c721027600940118029069e0d6c4968059117100a6226813b08a61154427881b186e22740d781c7117223641b780eb17aa062c54483270052201a22ac453089a008c01286e90c2a0c244c64453889a008c2a88c7f10321d6c2b7855d0dd2236c30686150b9623844c6444d8276148c15088b88277009409d85110a3e148c4c68dc1117104ee47b844d06b21c84011813b0dd2211c4fd8894889b256c229895b089a26a447b813b092a125c0d686f91a5a26c2226c02312b6246c47b813b092a124438e81ad181e113461988430de2206c6af41ad804606b4430444d8046125424b8491181e1ad44d8865115ad04ee30b8022804b008c012860d0c2e185430788f7131a26a4208866702750096226861f12b61c844ce851508aa11ec40b834f06b630dc49688b9038e009230fc99d089a145401184950926228426bc0230c1e336c4d444538e1e1c4c38e89b113522b5c4cf8d9f08a511364ce844d12b6121e39a8158889b05642b280230e1e2684307844d0a2214d423d835b11711136041847b0a3214744c6844d117111ee22a8b1c81070d641a7835b0105115624a84931aa511360798284835b1dd444a40818e3e0c043d040238046367c37786f10aba1132011c4550046263404089b10e4a26a430d87270a3e30cc0d68c3b17be20f442180450eb6206c3748b0d113a0d241a788f711722904349892c88ab1c3c6cf86ef0de2114e2b2855d0e3a236c32e89a8810724b447b8dc911710206011898d040e020423d88f708a6188411a822108ba135c36c846d125a0d4c041895b19b6115438889a888a70204011898d118226a422986510aba1bca23dc023131a08ac34b805d13521944229c495092e1244388861b19590206103808111ee11e411585e700ba121c226c66111b50206011898d09261244040895b19b6114c4d4834906da187c45c871108f502060118081084e12344c68621089a26a42ff88c1005e08840518a7309aa1922226c7150899114e011898d19b626a430f871108a50206011898d0102256c66d89a9166a23dc30f871108ab008c4c68b3511ee124c248845506920db445c847b80a61494584877108751156011898d166a23dc66d89a91a4e321418f8913041e08d417b88071a4a1e8445c4453990a244c17b8c208103008c4c68715010226a430d844d984206b618082fb11ee1a7c48940838e2a1234236899d125a14645d088988103081c3338ded0bfe023c53986db09f2222c23682d9071d008e22c802280ff03cc0338be90b361592012cde511b1008e0d6895b0eaa008c07982d4804706b44ad8755117201fc2b2802501b2008a03fc1ad12b6148c44e881710021154229844d0106020403f8495092613f423d82070bf60c2447088de8eab125424985110a6e14ac29988b9133a1d5444e41ad92321c3c0d68158923324643788d9f11be24646ab49318de2367c2ad88da92331cd448c891b8a4605e445c491987aa30cc39a8495092e124453185510e6a0f546198495092e124c184899d0a2a285a0d0c5bd0b8e06840f580990562155436749158a36359a487c3c71ca123f61768c8a80871864021481d88be390a02fc53300bd06ce1c481b28e7f15cc611402588f200922afc55f145d1cee045881c8a1b18c4286459f8b3e1cea0f7c59f03dd07ce2cf81f28aef167c2bb45398b3e14e239ec59f0e7917162cf873e898f167c26344c58b3e13120f8c59f03e1166e2cf859a8b33167c2cc405b8b8a016a2dfc5bf00b5170e2e1805a8b83170402d45bd8b7a016a2e3c5c700b5079e0f3805a83d707ac02d41d983b2016a0edc1db00b516362c6805a8ab7156c02d45598ab2016a0f4c1e900b514a6294805a8a6314c402d452f8a5e016a2ddc5bb00b5130e261805a897f12fc02d44bd897a016a2dac5b500b516c62d8805a8b27164c02d45958b2a016a2c7c58f00b516462c8805a8b6716cc02d44bb8976016a2b1c56300b515a62b4805a897312e402d472b8e56016a2b3c56700b5077e0ef805a83c3078402d456d8ada016a2dbc5b700b51cde39b805a8a6b14d402d45658aca016a398c73100b51c9e393805a8e5f1cbc02d41e383c6016a39ac73500b514ce299805a890b122424248e18cc22b7246fc55d11b517ee33885fa91b70054009800b100d06b6390895b0e261c744d881ad13510ab62468425055922fe3b884369143251444a489d8a4607343908c3691331c541cf8930891f146424748958926125c2f946e387521b8a0cbc4110a6e065a448c0fb19f91c6620d8718911b) (ReplayFast.packedGroup 6 0xca427b803300420e7c035809d915223bc046c36d1c1901ae035836b14d222c2035c321151216e2034ccdb11850086010834f06a60d541a4806911de26ac4584069966a383445440399bea0c9a010c57f0a2a1c4c0468039102e20ec42386e90c1a18f443288630f761eb419684fd046e008420d85f1013a02a44d0855100d20e3c33d86f300d6194425886b8813b1c4c0468039108e145431e88650f760cb411b86e9004215fc43187ad09fa106c2f880690c1a0e3c37b809d013e113c389808d0072211c28a863d10ca1eec19682370dd200842bf88630f5a13f420d85f100d218341c7832f0216217440b86f714c2169c2a0842f0cb2108416087e50fc61e543fe84b50d4e1a8c321864b029e1bbc1c1873d07660f540aa81d0813f1c4c28a8039108e18f443287bb065a08dc374860d0afe218c3d684fd0be2106c1c7867b004213dc6de8861102e027c2d3842f0cb2108416387e10fae20a431186af094e1da426b409f8e26023401c88470a2a18f443287bb065a08dc37480210afe218c3d684fd083617c4034860d071e1bdc04ec5510a2a301463486f10d461cf41608b350cb2186c480406b80d6230c150890080d731a4034c9030542231201cc71319d1008611c823d048208dc01c871306a602342bf851509ee183430e862104c6097c132863d10ca218c4308a230f861eac3d6881b1b7a13fc084865909fa106c210838f0fc219ec3ec87790e8a01ac20480a900d2154c06d8021013a027c2d640698fbe1e9c3f6806909ad02a653080958152169a034c55700d21d340bb817306f20aa414480950ed101ae254822500d6169c0e2847501b61d32056c26f015a0c12050c57f0e2602844d0c7130afe029a438c8a71b922322425c0e901f60ee2359caa70d65162617f8ca88a9315242c446b3948220ac117883289b30d94127884a85df24ec08389bd020621c44cd8053024e25c430e82ef06060c045dc86b31342213c3cb84d913a11ace3d187590f2e213421d86b30dd121c64cd812712e209044d288510f4a21c470849a58c3a1ba44e8870f0e3a0562438c2f710e224824d0c61d0dd2274438e85290aca1b82438c99d13a105f6083810308f61f8c0be44d9937a0d3448284d91336014c13782ef05ee2ee44908b0b14da29da0b2c87102ca02624cec6730de62a6c02084eb1665263610383669317013470a49838c662a524bdca7718461cf42b2434d869a0d844c1488387262d4a1a6c9d112f6220c61e8565131a26f415088c713160d344b4870f127626740d781bf11ce26944a98e7713ee26824d2c0f9140e2d7469f499d93a225ec4418c3d0aca0a84463898b069a25a4387899d0456308c503892111ce0bec5a549a18726110459389210e7e239a441c9d1131625ec39e898b12d208ac63488830649267615088c71276262c1a6898d137a041c28e87cf0f0204cc4cac0d515a126364e882a1131625a44bd822b131a1cf466888930da6264e2dc8324931b231c2b28c3d0a520c243708ab512e2183c4738c23037e142c490498b86d6260a4c3c22b1b15260e5208a891a7e20cc411497b92f627444bfcd571535220e15088c701d203ec275888300e525f614d81a4910727444418a9a92f71bc44e840bd86de02f24bcc34b06611fe61a5839309b627dc3fc4181830238424bbc25506fd258e26186ce8b27076c2c9805a92c30e34592495b846e106c1e749238e2e248c5218be28fbb1f7441b450586d60fc41f981db00c10b6e2c88504815f0afc15d80af033e0b6a4abca2d07f125360ed81eb0131252e6ca8b33019629724a2c72514992506393815885cf090402980431c222eec10982e705ea119a49fc4c30d9924d612083510086297c19642db85b60262499c6dd0b221c22498c65509ad24b62ad856905c5246e079836d028d24662a5859a9227362c55d48fd899e15644eb48f7939e30944f448e185e60e3446fc75f16721c3c0ac48db939e23663338a1c917f07ac18b83f4912f126c44b48b9980a15d400948a1882223845458012913b1444291851f07a222da44cc16b034a024c69b43e79c920cac1c083e7063d008e24684cd004522563078b3c89231f6c248485981e62ab2370c6e10fe5210e0df8dd4903f0c0438f83e490331c8c5b448079b3e15943fbc859111d1fbe20e8bbe8f8f1d2423d47738cf60aaa006c00d103d06f600681bc82f700340bd476f801a35323b5c00d17f9084600682108eaf00347344755801a27aa25bc00d096d1d4e00688fc8e9f0034639474b801a37623a1c00d0f8d1bd60068cb88d3f00343b94693801a2bf230fc00d17cd161e0068c4e8a9b003452a4549801a1d2a26bc00d0fdd12fe006874e892f00343b74495801a1daa042c00d0109124e0068756892300343fb447b801a1d4a233c00d1685054e00681528403080412b44558976171a229c6e3108d1136350824f1652109a224c61b11e9110e5fc885085a307ac168436985ee0da21dfcc1f075a12ac21b843d00a22ee218dc09306350da638887a085c72f5c00980150016028a16ac4bf088908a61f983f9077e119a0f6c54d0db106b63188a0282771a1417586ba801b00344d640eb897e07ac02d40bd84562ffa05dc35d017902ae2668369040e161a041c5430a9213b202fc35d163d00a622c853301b210442c282d50892110c115823501e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x149406a80f90b72232c10281bf00be36ec47440818102047612488aa8103020436f86d9024e250429c85cd0dbe16e42788be917e9020636f8911023a024468d88ab010214a416d40818236232c0df852506b6185436f87210dd221443ae808101aa16e42908b1311d203f41b08a9281030c940408d1d11d10206107808100f1047636f82608143242c124891f058e23a4455835b0842028418e811d08da1b7c37283390c2e248448b87150a3a1ba4423884f1446206c227890906fe080c16781cd0352145c48e855118d1047605082211216092448f842101420c7416388e9115613f408e82cf0352247419b855d18d10cde48e8bd90de615bc5e8862f11e604bc1e841a99216248438a835b0c3a1ba442887d503510b3e2b2853302ab19a40aa84f483533144353890b12421c541ad895d0e7a1ed43788a4d0dde367c1c8855d176e2e4c5e8411d89fa23a408d88cb037e01e44c789f316ea0e4430481a907022d645748b61121e1c9c0d38599019e14ac26185fc80f301e448e40a1859e264c48582491156247c16388e908420b3c08e852b122e14cc39084fd095206fc1ad842d121a11b436f861712421ba42bf833d108e2144427823b13f61e9440d80a10bea2a844ee82250b5a1a243b5411d89fa12a40df816f06b6150433485510aca157439083b10c2e1ba4428884f0faa206c2d485790aae248428b8c03122e24243728dd1023a142419b83808aaf1b7c4c945418daa264a27ec5110a4614742b28917099a19a2167c249123e22ac16785230a3a1594262c309122d0b3e6ed82ce894f1b9450040798e4a267c03c86ee859f07dc2108917059e161448f84a91216092416388e911560d6c30b84c509fa129a262c91f1216092416384a9067a2484474861711560d6c48684c509fb1e0c42786e902cf1c3c38f8166898b185c0df816f06b60c9406a813318be03f437a82ed09862edc46f44c3878e19da19ec8e90c2e22ac48581bf06b6243438a86e9108e2144511875d067a350c25386f506762c4a254ca071195129e0df804688eb15e42bf85650a661cc425e85bc867b312c19dc0d506490b3e0fb890b04920b1c47488ab06b6243423686df067a0ce419d8617124222d438a82830dd22144426875d140e0c9446580d518be0b3c0df80470dea2c4a167c68b047e0bb41d082ce889f30545fd891d08971594217c7310de1108618f840f948210261108c9e87db17344c142c786c22a241638d1c877312f42998029037215121d8c3b10ade15745e8820b10f90ec64408668860b10942b8830514150cfe07c83d0860b06ac2cd42c7948203ec40a42c18cc2386214dc72f05350aa6225852b03710a6e4a683f6852f14a437041ed83da153a144c58f0ab6170a132c427079d080629a809d0aca1f1427a41f381e6188430b864d133502ce1b185310165067e1ac871f1041045639d81f280c70454049836300c6080418f406381e6067c08a836300c614dc0a34201867e0d0c100846c817f130c05f4209846e0822131c1e90a6a053212fc40308ba0ee42bb8e64847b1a644734209883a14646728e7c83cf150c2cc41dd8e2227420ecc529099a1b7416d41d18c660a620d2c1e703b202620b9c4d10779059e62b86ee8153183461f80a90bca17ac6b286150b96103c4cb415589a2104c1de40f1846e183433d85ef091a2632051c39f069e3892017c8e5004200bc24388d0805f00bc453835513de211c1cf8e24805f0084472817911a200bc464836f1512028c04e8df681472ffc6f780a2805f05e4468834f13de21443ea871511ca0084079832502aa232c62388cf005e03c40088203034a14d45f4402f805e14d42b284f482ab2ab411780f18146027629a85650d8901661b68a79119236bc4158df700b1025639a86f080d702543a185a8806f106c27e4021806e00841d4839f0afe145438983b312ce2cd4481835302f22314083806b09fe081c4048801142a1eec423885f06621ba405d8ca7046e183430e89990cf60e3c56e89cd0f1619ac0b4879280d30db40ee403780420ea41d986f707220e7c389851500d203c435381550afe0dfc0bc8167143a1bcc2a88173173a0a6c7178cd70e2615fc01083a9076614541c8839f00d203c437b86a702aa059c50e86f30aa205cc0bc83af0762027471083530dd200dc427881b012905ce28a8355020e13fc4008817108e16a40e089ee82cf00841d483b30dee0e441cf87130a2a01a407886a702aa05cc378817917260dfc1c08b350ce619c40e281671992281c07c82dd19a5059e0bb816902ce117403e8d2704420a5c1f583ed0b0a02642628e66838b03ec74041778026005444c417397260e045c686eb0912004c00a8a4d14ee22620aac73d0de21bbc5c9892e81e313dc19480f112ca2b2c103808f03121bcc213892f06fe13e41c7869705b103c62bf80f10e6600240bc86f3143a230c2a88a2711c503c637886ef171a30fa06dca6911620dac4544095812a16a2054c2070bc900de2bf8847100219642bf8847100200dc27b8dbd109e206c51180f10e8633e204fc269060a084c5dd874480d301a41aa810700d715fc28a871309fe20244008a150f76211c42f83310dd217bc653406980420e7c2bf85150e2601ac1a982410c2e1ba442388011542082403488b112ca256456580fe80d305e4034406b8dee) (ReplayFast.packedGroup 6 0x8448b420588120b04207891f124202044838021122e133419e88ab0a460d5438882c70dd2211c102841303ea23a2209c07f121636bc1b58a4110290816266888d17d20812207c07f1216121c48f440980fe05e448542c18582247a19ec41301f613c20d3c54b034e1662160c07f12162b5c01f855d0581079e04983c311da079c38542c78c1a0b1c04089070822181c16082c90aba008426242c780fe242c307891d0e660b1a102c48d040901fe03f891e8597133429484ee859314cc47e42b787360b2a145c9fb13c5070e1ce832e833f073c72f41679a62387203fc16712120204483819f0386247439887251242008448b84cd051603cc296832509e21044204810f022601fc16b428b838624741ea808118d215742b78bd10b9637b41b884208387059c48483d50102070c14586f3180a0b04338803d02d207144888409102a0c7c1f683708517070c455819f0102241c1a783d50aa215742b2856f0dd607345e88857122210446ad8b2b06e2103a0e1c081120e0d3c07981c3064a232c1108409040213440e38cd30aa2215c48881fd8a6e0f420cfc6ef16fe0b020b3c37302ce2edc254891e82cf059c0408907093a247c1c9834f0f9627d419780fd0f7a0a2c0408907093a07f40b3834f07261f2c4fa832f01fa1ef41bc814f067a29ec4748409033e1614227891085170b043308379029e29ec2ae803d0812161448841fd82ce0204483849d07260d3c3e589f5065a08dc51187bd123a130c0fe82b7124107f664182c906ee18fc0fe828a8987247448f870f0e421c5449088970b1e0cde5ec86ee82cf247c0b38081120e0e4c1a7849d0f9627d458188e9123e0cbc07e87cf0eb61ef41bc814f14f60cdc30786e90a22113c2068910866f247462b83371126106440a449d923e0204483834f093a02ac46584a98ae602041ea80f903863014190803d06e2244411581d0838715cc0e1449d8aca0cfc37989110a6623f4160433f980a00f20e1c1c3122214dc19f44778c960f3a1d8c1a7123102ae3908dde812f01240278466807b0204483849d115602ac01e8909012e24841d483b1122e13340d484f30e2602044838355123e11dc428875d0faa035407c88cb18061e144858b3511d1025e0408907007a2424055849d11560d5448f899f007e2474485871f072611dc423885113ea1f5459f8b27122e232c2668d84807b02ac01e8921012e1b5c26884cf05ba17a4160891e81ef1c9c6cf409789e6025c48b8081120e127445580e901f620542d08d2311d2130c48a8846812f13cc36e8a010b7100f6055891f007a232c24e88ab085a12a450e809708ee1bc470f8651109a133c54581690abe1e4427680f70b6e205415c853901a717343f9403d807a247c48587150dee12744558081120e31a437884770e7a211c05181a9122d00f624e88ab0a9e02044838355089e2434439891f095231a437986f108ee247432882c10e6a2144427884d0c3614ec25581c1007a1d7440d87910d6a1af409c89df01a5153e06a854189e614862688436815729cc055891e8a13133c29484fd8b1a391416b40ab89fa02ac490849d115610b404084a908ee211c42689f50f2214244848c690de6247432885db15ce1484267842d00660ae4294858d169a28cc16b45218102241c1aa848d122e109c0838ba3071d142624e88ab095211dc4238a230102241c1d483b1122e12345f18c69123913f6267891f0db2175437944a98e1e1c44632891c88ef02044838355161202ec30d861511d21a5c48e43b18102241c1aa8b3f13ea211c48f8477123a186c3888b088157133c24e88ab089e02ac27483b10db2133c2e6866887630204483849b0dba245c083841d1a4623a45b684c2815710640408907093a22ac54080ab0a52245c254849b1a4623a426183b1108d130e30a8081120e0d54584870f123e319459a891d0e3e242a254c081120e12744558a810a52245c08384cf0b1e153c2278a0108d2242436c84a9040e1fbc3dc44a98102241c09f8e770722242c39787088157020424e842d0a721b747238091015512760e1891e886f0b7419241c3838603cc54584f305821b5c26884090bd1070e24e891d0c3610b41538427122e113c0408907080e105c37881c30de61c3c261802109562484394890b069e1ba4427884d0f2e1e4421b841d093612a2261c53501e62fa2254c6510bb617543b986b4893b0a9c48b891f08ef02044838c65133e1cc40108920889f147c2278565123d113e28c89170a4a0a9c45543b18102241c2948535122e2454455401d80320074136433d8456017219bc22b17050c16310835d18890b6e39b83f305b60fc205cc0b907e10b6e0ed82b0833313343728ba503310206040835f081e3132163cc650c5e10442b7855d15e22f42102c4cd0a560c12101c47708e610f20eac7291b3d06a62948cf08103020448f411d841e2f2a040c081099e134416e82c10b161bca050c4cd09a21b541b0849d064603cc52985b88103242c05089110102248438a811d0da611b43728615122e146420e824911560d6c584884f0f2e206c16388e900a610e420381a90aa222242b241a989e631a407480870812179a08ec11d0db2242c050808112421c54488835b0a4a098430a86e910a21f543ae81a903aa173447988cb180624244c9840919a605a42b78bd08353)) (q (ReplayFast.packedGroup 6 0x83c609803c83bb15a4120861706a616dc4dd84d30dd207744f284cd0a5216444138a7d0f762e1a2dbc0dd0b2615942db85bd08220b24299830916a2144c4de8727100d144e289848712bd16f630b8353012226440ec899b0e2228ea2dbc24106a6384417b85a08ad303741a9825d0652164c2b4842d0086024410785b70aca10bc4dc8087099a14a41658cf71aca30fc2c68b0f169916de2b4842d0122185c12080dd0b260d4c4c289bb099a076429489d113ca209c3dd8b030662366c1c880fd05ce0ecc16b803d12960e022c9c61709da1e722c5c5250ad3162c2b2842f0ad1162e4cc89bb139a18bc20882c906122bc42b18c6a8ad326e418489968a97157461f44d38482185c51c449d904e1eec42d40dd8c2e0d4c12e832901ba22c41b884ad118e2314252854b0e42230c2b088b7093a1ba44ec86dd099a0c244798b9c893b090442887a51be635ca06ec49d1189007600e8dc519c2037224ec20503ea11a6252851f116e144436a889d13ae162c2088e2f0dd608845d641f58c2e0d4c2c5870f0e661ca437488c3118e07d4423445f8e3a214a1f3c2f70079081622f856f07ce046c45684a5181a19842e58ad715f2081222fc3e70de619844a343e7823622b4252845f0aba00fc37886f30e6619cc10284d3093a22bc1f38a01038a11a224ec4a5023622b410288c3118e0c2408d88ad0752134c3798651094a22dc30d84ab12460982101c4ab16920c0c10186bc856b12b4458411b823622c41af8baf1881046e2c984a50ad222a42a588c31c420c0408d82b50712314c59c88b70a2227642668a010b790ad608d85691152164c2a588c31c4212b446388af078e182424e803d172e1fd401e8993173a0ad4379449d894a152c4618301071a2ce424e889d0b9a38ba08dc4ad118e046c453454b895a231c392854b114e16dc2e1ca83007916de25284ad118e1c9439082f316ae1f3c3ad8b0d116e199c6328b9d0b9606222c9c3d51d0a15a60508d1d140238ba252c5690e4e1cd446384a5116115a63788d570ab615a46064583846200f22b0cb0d10922faa20ac23508b210522a5c99f0e4a361c2b044ad8a96231425286f707aa164c2c184ad1bda172c5ce44a5894a2312257c53313ad12962b2842f1186152c38a83d510ce22cc2b586510cc219cc338803d05c60bec29d84cf059222dc30d85b7040e21f4456834f073e1ba45a28c07108e129425789f51446342442a832e8b6f152c38a86830d6e20f43ad8a350dd1152e462854b118616dc217851113b2147c6788411116d16de2888565173a276428f84cd116e16dc2dece2f1a7116de32e85d3031115d6553803c8ae3010401e454b918a330c35387150a9622bc1cc8be310ca1f542c985650aea16dc4548571115a11042d045b78e2a0e645f188650faa311c2d0cc23007915c62888d1d081a02842b88e2e8aeb0f542ba454b9986183c35387150dee0f542c9897b0aca00f417d854b1ab222b41cf8c088a97159430785110ad63014328867118120b8c1c88e71070225b4048854b0dca113a2ccc4cd09a205cc213862907d9164e46286f707aa1cf42c5c6f11aae2e72256c3d51d0612b42c1c6f118d21cf2256c8a9118e1c541ea8867116615442b98b9d114e18e42e58661038e1bbc39e8189116e2c343108847109e2384511881b007a12b42d7871b1a3e189c2518d430a9915d67428511069e22b405089d70cd215c6253896c867319ac01e41d595ae0eec39481d517261bc41c0855d02ed09d614887f5174e0ce413a837081a3034406584f280570c7c01583208ad71594379455f8e62062a211c6830e2e27ec51186f90c261a0c25584b10afe160c34f420388462ee43f080510406135a188c31107e905061b68d251a4e37fc0a083268aaf126c13044e798ca382c2ff438f8c0a13e42468427071d087e10f803c890334e414284d1099e12243b34401802a002c009840084ff05cc3344227844e00f205bc6cf0902131c13f808b016e2ae412d425f81f6139c12f454f8a9e15a42b5454f98d615b45e4452f8e3a2ed435a446587520dda226c44d049e1192276c9fb13c9131608387ee83030bb411f8181184d130e188803c89530db40f4873507e5103e12e8a89148237dc419882a80b30d5402c88a6876b1334207436586ca0ed42f684d8893b2764248c4cd16c511de1fd8491081511ae3a4810b08f5113e2948a0a8827104c2d744218afa1be2209c53d0b59073e0dd81cf0929103e29487c8881333942f9433f9366131a0a4c1471ade052219bc6d70daa133426884cf05ba17942f48a73082210642018427010e094423b8ba6858f132c128846d0ba2099215ec21b07d908164638081804222f203fca1d0aea03e403f85e1140d01fe2b98e81180a2a2c27988b9002a0ef203cc52f0b2224cc07582bc807b01fc4858081120e01e4488840f123e00f410285510ae6232c158817911550ac61aa81c110ad081603c8911067e247a01ec20508d6157401e420580fe242c48e8733066d01e6102891d00f20ac41dc42c193ea0cc2158c205123a01e425e807f12161cdc1608593056212f416483090c5e2daa03cc2c1040a247403c8917099a0cf421083d101d20c7451f881480f308140408079120d0b061028081120e14cc295891700f300844908079123d081604089070582248410285330a56) (ReplayFast.packedGroup 6 0x506120898b19f205f2092c00d06a6211c4fa8b03074e0e441948aff04820cc46cd83a509b6213c40d88510f4a27ec000867b0c2e0504458814b12aa259c083852312be23b40928c2482830d4c30b800d108e27d458183a707220ca457f824106620e94427881b10a21e944fd80010cf605040b388c5130a041c29189bb024a273439688ec82cf05040068353108e27d45818391109e206c000867b0e5223b438589d90af2059c0e085a90aa200fa0b3c9d903e905061a98617001a211c4fa8b03074e0ca457f82410662366c1d284db109e206c42887a513f60004463898913a2148c47b81258382090433e898b13be05f42a684ab082503864bf86f0801b0d4c42389f516060e9c1c882410662366c26d88510f4a000433d861701c20504006848713a100361a983311b3604343858591024a163c2c8835306522bfc19883a5094a36dc083897515ae1bc46cf85b5151e0fd433282e5001a00f20a0c3911162052c083810d1266257a092ce73118903861a9884713ea2c0c1c882411b3603840a584a913a1015617b805481c30d4c42389f509b6090419880fd01c10436536872f12cd0386070894112cd03860f485351235015617a8d8e8087229c08388dc8003050400080550b66038402180a581e60b2a02ac1410e1e164c02a80a500860004070853109ee049c120861706a60ca470089fb108e1ba41988aff01fa064c2838091085a03742938731101604343b7812482830004070814106a624cc0528b76828300040a0816700aa0e7c4b386f11aae24b20b3c16712a6000402a839113a229dc1c086f10dde367c6ab85470ada05da0b3c14100aa052e1c98ac882830294021836d000207a407085310482185c1a980550b260e441fb82e504de01145c3814a824b085413740e182ce1c3c070800102b103861cd814102ce1c4438f86a70002010c120861706a60974194896713a207a40d2836d04c614d413980fd024a03840a68045165a0cc2139c043000214d40a081670e3e259c1b681e901e6051a131c093078a0c6c14d41a5808600040a081670e3e259c0f4871113a21c3c1b6830e82cf050400080430482185c1a9859302ce09bc18082f704e600f4131833b12b221646a8853507a1059e2c981410002010c09382410c2e0d4c1cd8215108e21344fd87910bf2069435d843102ce1ffc70d42158b26000402181270482185c1a986e913ca27ec41d81a50d6e1aec239843504290e6e0a0800106020bdc01e833b12ce19cc2b5433b808600040f482e500aa0e441b683ee84e726ec4af827306071cd437742638c2e0d4c28c89e5146e1ba210ac4b30ffe059a0d2c30311f1065e36b8bd3032d05060a089cd000206944b3804306da090430b835301e60c8c131820f008a164c13641a59376000430b8353034a0ee44cc841d1981069602180f3000214d410a8391073e27440d285590ac631ac34a87070e1616042d8804301e61e4c36385df0649069629a84ef15021b5438386950d3631ac0d28454842b00043958055073e27420a0c001008608540a089650a6a15940798be9067630f41cf8054867730fc37641418282010a10ac6670002157a0f2cab112d103fe45d803c81070db4079832305ba13c2000c0a50002020c28a851f0a22010c1208353066203f407f803b132103fe12e84cd15da03cc69c895906da052206ec9bb1b82266202ac0a506a62c0a000c353014a2c0c39080a50106145428f85110086049c120861706a60ca41cf839d073600042fc882713f61f543d2883b108e2bfc19880fd00aa043407f80dd1375015618086bb003609bc25880550ec211ea07fc1e505e600f407f8a8281bb274407980dc83cb03fc3908a83149a00f45ab89ee81ff199c07f85d6821b265c01dc0f307a10006052803b0482185c1a989e50662209c3d28000814b185c3db877513c900ee30b84ed102d0006041851f0a2a107c3f2877d073a010c093810d000203f401d839b097e0d4c30b8589014a090417f801b04d61d2c3f0879908360e7c39085111c02209c4fd87d51076211c0f2821516ae27bc19d85070af216ac2a88c1105850cee4dc89bd128a26ea161c9bb0612266212fcc3f0de5079e23185ac83cb1c745d886bb083e12c43f2876302cd075e328867307ce1ada041c4d3010501a662d8069041e30aa096c729007e0db41f983f103ca075c15981e68107164c02182410c2e0d4c37489e50e1e1c8438e8713104e20943dd87ad16060cc41c880fd04820d4c04189e902822592041c617139a259c4e8836d01e603744dd86bf0af2123c4cc853708223774041879281bb14b426686dd148e34e404840438482185c1a9832901ba127409685230b26134c37489e50e1e1c8438e8713104e20943ae87bb0f2e2bfc58183310722010c16189bb139a27444cc84cd06121b74295862f1a722e7c07480f90f262b5412f42c393d226e44cb830903bb355c4164103930227a44c24043820609040298e1100860b0c10781dd05ce0ff41fd843883bb077419d8bda893b090430b8353093a17d20eec085190104b606e81dd0a4a15a409680f78a2215942de896d0a26104416489bd16a21c9c07b87f68b7b159418485b78bae1bc2096c0dd03ba14942b482410c2e0d4c4dd899908220b24184856318d604b441389e4825b172c3dd87a5066204b4137826d05ee))) (q (q (ReplayFast.packedGroup 6 0xcd401e4217842e00f212fc627007904ae095803c8463176401e4223844600f2117c50d0079089631a803c842b345c01e41ff966600f20fdc293007907d63fa803c82d30a8c0b441e99a0200f20f3c2a3198d0796651803c83bb321401e41d9955600f20e5c2a318a106ce1518bb6834b0a8c5ac4193972e00f20bbcaad007905d6183803c80fb0a8c03e4167852a00f20abc2a30cf1054e331803c829f0a4401e407b854601ea0a5c2a3053d050e33a803c825b0aec01e410d857e00f207bc66f0079032e339803c815b08bc01e40ab861a00f2054c04d18c5028e4e680f70152028c056896509b224dc1b58cc5063e335c0558d4f0042032c06689b90656123432440f7815a21a44b240ad81ee230c051810d11c60d6c0df80ad06c224dc092812d0aca30f414b839f13722654083851d028304cc712877e825b04941ea80a30e7a155c115869d09c60c92092c6f10a961bba051c14101462732078cab70079028e05189cf01e204943818ad11c6e280426784e104bd049605481250de620b41d58e3715a1049605180a9139e049405680a301560d8449b89cf0dba26e408386d31282148c390810d11c606fc1a4822b064a260c06a8879132d04961bf880f15d230fa055c9cf015204344b28c251cea0752051c6f7021a238c05583d501e21cf42b580a3071a315a051c0ab0dee0f540568349021a238c0df871506c224dc1cf80f10e7a15ac2b2812707be1f2c61f80a3059214244dc40f183ba1bc2055c0ad06d62592054c0a906d602aa054c965025a253c0788141021a238c09289370e420d3c6ef87cf0eb61f2c3de83930456071c1c4852311061ba44e689b901520de42cb814f1699049636f812481e32594115812d129e043447189cf01e224dc1b088751c6e03cc12585cd0c82230c372835b0d1a26e2078c3990e420434471834f0042377c4dc87cb0f9e27d4511875b065a1bec07886e90a46050615088c2825b259408688e3129e0e2409689cf0e2a0e6407b88c306b606fc59387cb015a0d8449b8883137214a420683b4825b25044e640f786de35c407b412b8ba61e22092c0a11a3a280471b410d80fe2732056c0ad063d03de5448a79002d02b65208d4e815736bc5208e371a9e2d52052ca770079027e147803c80eb0ffc278406b8d060002034c2210f8901063e58e08801b0004120861706a60034374851100d201ac03a8967113e136c1c987f90f661edc4fa803d0f7e1d643ba87cb0bee106c03c80411332146421989bb165e09b405281d90ace27444f78689071206cc1bb81fb0ea5010611880f30822065c0208581090217a203cc5110a3e145406e407580d601a403a809d01e601e401e87f91ab901e60798aad04020c9203ac61706a60034374851f00d601a428880f300ea0f444ac407586a6003426d87f913ea00f43e58ddf0e7e27ba035c06906a60974194837100d622c446284db153a12944fa88a70f9602aa035c61706a6003437480690a4602ec28e858b01ee259c16183930602159c67381bf13dd01a61a98617001a1ba4034861706a61ba403588c508d20812035c3d506a6185c37480010a4602ec28e858b0d0603dc4cc89bb13a2043403c40698a2200761b68d251a4e020c20c83fe801b0d4c1948847109e27d440d84db074a2c0c57f8391074e003403a809f003a02b40928069024e000433d87290e1615e403585510de101a603a801d015a185c120884706a627d4581839110a21e9403488e4824b185c423835313ea2c0c1c880010cf6145409288e50482211c4fa8b03072221443d28068824b1ca44768a0511b9007604f8075001a0d4c42389f516060e4442887a50f561e3c00e812d015b01d4120884713f60d4c4fa833101fa366c26d80f303fa02444ac8b1b12be14b40f2405599f609aa00ec3530c2e27d426d800112ce0db407980a7007a351c1c58127048227ec0c989f5066203f458183a706522bfc6cd83a50f7a09ac13681ff00aa0bd4022801d0c7e18ec0a1837b055e06bc0ba8152814f0db460c88591a4a211204fc075108e0d4c4fa8b0302f2052a03ac241108e0d4c4fa8d9b00ea2744006824106a6211c4fa8d9b00ea231c2918331020e0494473861713f62c0c1d3832915fe0e94427881b10a21e9446d898b092e204c04f81e7025609bc177842d02f9027e120898b095605f203ac12500ea0d4c42389f509b622c44538a05118901d609286170482211c4fd8193001a0d4c4fa8b03074e0e441948aff0662366c1d284db109e206c42887a50f7a000433d8db70a46059c3858579014e072c0958085092a09bc13687af013e1a9c03a88ed149a010a053c241074e1e942d68225014e05040428493092a363c3d787fb0f0e115c31f84b502ae014c056837a82cf09041a9884713ea0cc40838b030722136c000867b02ce15e45c7895f0e5226ea0b3c00d0a460d4c120884713ea36dc092861713f62c0c1d3832915fe0cc46cd83a509b6213c40d88510f4a059c4b3872d00ea05da0c9c3fd0bed05de30b8851109e206c1a9884713ea0034291824106620ca457f83a50f4a27ec0a089cc814f01340538c8c80eb148c00082410c2e0d4c0d781cb0256021424a826f04da1ebc10780751302027a03ac2f70d5a00f42d3855111ca01d407c8da3193617720b3c24104ba0ca43948c2506e205040958df304d9) (ReplayFast.packedGroup 6 0x5e445340d38692103a026cced0735010e26782be8023013400880cb11c90046069804d11a203dc00888cf01e60e6c0ee80f104ee2b52008c11511a203dc466834f13de211c4fa80d3009a0cb4008800d07262324197822701e603ec1cd804304c6173436e86d8822b234407b88cd069e27bc42380d3009a0cb44738117005e23742c180f3073613342f485e50256104427487c9119d03de06980d5009a23441968011022a239c08b82330b0603dc079839b0bd2179413189ef114e101c20884eb09d218344238851109e235c511875d0f2e149409588cf182a0e6447181ad0dfa15e446480531a5e017c21e81af094216fa095c58303ba09d436c411781a6045c468411581a601344688115022f17341cd411584661b7c2c180df84c61b6206cc4ab0a3e10f2069c1ff009b034c02688a701b22a9446440d981a6037c46688d101ee27bc42887a50022185c179805584820152026c0d301be233446880f713de21443ea884713f627d406c832d002221ac0e6852315a2232430b82f3000209043da8c8d00a60134166817c81a7037c46688d101ee27bc428875d108e036400888d301aa03cc1cd80d3114e07dc11088c9039a148c1f681390266239446b88930c2a012402788e30516119a06fc8d101ee27bc428875d01b2004406f80d501e60e6c4538221039a148c09c8133008a03f406988c906c20fb45598a930c621b7c372823c81a7036407988a70a4623441cd82210b9a07c406a80f713de21343c888510eba1f54196801105e61ed469788e51b52235c20887010bd2034c47140df9a3a0c9446888c905e6004430b80f713de21443d2875d0faa036419688d310d6083c110823504d609c4415823f047601140608115114e148c05487b5162e1d243a0847b0eee037c6d4411591fe045c031811481ef0d6c1ac834f114e23246e488cc81b32394468832d0022159421788e30c1e0bec4a088e70d06036446680f713de21343c88d590d6d03de1ad835910e1036600888d1069e0e7c4f78c79108d034e30788d310d6194433086710d6e1af45e486830d0a19f4250853b11ce2ed43938288806f11b406c401191a20e2c1a489ef108e288c0698037002223241b0847f0da22334473833b073e1c545bd86a4802303dc01b84cb0022034c468812b11ca0cd447387f311ba00bc466846d10fa0b1c707849f09f21b0456386f2825706cc47240f7806e132c069838b069227bc428875d108e288c468821f0346232414888a706e20944095820d029e233c4728ac701ee05dc2e1899f01aa1c3c39888e71a5e0e641ce88d68347132c1a489ef108e0d8410b847f0da2233446788e706761c54371403781a6097c46880d3071623941c388c905e60e6c1a489ef10a21f5419a832511ce0cb4107803707220f8c0d188a706c6079a01bc39b070e23240d98325041e0cb419a88e705e60d244f788510faa0dfc01b83e30346229c52581e784022334010833b11ba133413041a3873627bc42887a519c6073416788d6806f0e1c46481b307020cd447382f307360d244f788510f4a211c400839f119a11b41b188a719c6235c21582cf0762148c01188dd034611d41a381e7006e1b6a0d9c8cf03660ca41c883990c02239a1c3c39b15a1034e46880d307360c9411a81730307081c130887d01b30cec46640d39b260e2c00888d111c60e9c0c188cf11ca034c09e845112f9034e468838b11c60e9c0c188cf01e6229c1a480d311ba147406a82fb0e3e27bc428875d0faa1bcc37880d9039a1cf41f1813309360e4407e80431b4a233206cc8dd0996250457388e7005e2334236887d04a20f3c26e80d9084d060e1a489ef10a21f541c38441030623341b088c8842f0a5410b839a874f2394103831b01960b0c11985a109d605dc415439d8dfa15e401188dd0c7a15aa0c1c3010c3a1c7c1a489ef10a21e943ea886b103e060c61388cd06c6229c4ae874f0f3631bc029802911ad0e2e1c588d086530bcc1ac89ef10a21f541ee88e50e1e1c8438a818b11ce19b432e8329112d0e6e07980e901f601cc717438b94b6290419088a701f6349c039437b899a226a19dc49b091a239c01788dc845b2ee45e387428437123419d822d043620ac26a8260867711e4103848d11c61a7402e84070cc2182c20d842511ae12ac5cd40cd840e3134620887d019a0b7202cc02f11ba123438888c900b227bc103847908a50cd63928897133e1bbc6cf854316450cb6387872111ca1bc42ad8d570a9d045e1b1811686570bb46f043298b1e2f220bec17d12f103fe10f80fe863703a40ff430f93a20a3c4e8830f0a460d34482835d0d4e236447b866711ce0e341798b390c2e1884012899a8203040406b81328623310449d430f88962742186c09f0259070e1518902815f0fe405783f0823f047c2f3400584aa07ac002410b8216070a183c0a312010aee00a82ba85df18c46c542c38b06032c2f4429f853e13ca15fc26d001e05ca14fc177053e0c9215dc01300160aea151c9390546231215dc07310810abe0798e2e854726ec6918998853f02b40b940a786a2041c5e1403d814e00f20eac2a303a909d613a803c85370c4401e42959c4e00f2149c6b3007908ce119803c8523216401e428f933a00f2057c0af007909ce151831a84db224401e41ad835a00f2007c00f007908a6114803c84c7)) (q (ReplayFast.packedGroup 6 0x19ec2bc83c08417082c1d583c1079e08e421341ef8af20efa0b7c16f03dd061e0b7857680fb05bc03e407b82de01ea03bc16f00ed05ae0b7816a8023061c00841e183c2004207ac0f500210f762b9801081cb0394008416382c600420adc15b0021057e0af801087a71bdc39e43cd8dee167a1e5c6f707a500ce37b803287931bdc39c43c78dee166a0b0c6f702c10f1637b86a287871bdc2ce40598e1a01621e0c70500b10efe384805887771c1c02c43b98e1601621d8c59500b10eb63978058875713ec02c43a7879201621cec3c500b10e661e18058872f0f2c02c4395879a01621c9c59700b10e2e2878058870f0eec02c437d878201621b2c69b00b10a36146805886af0f1c02c434d8e5a01621a5c72500b10cfe39480588677126c02c43358dba0162197c6df00b1099e2958a1e82f70d440bd424f84ce093a173c61905cd06061ab8180865b146441a40e38ba61aaa003c00701c50a3e1a5828e8653372422643118e2a350a187c1bf0a150c0e1ac882085db1c5450741518712054206cc61b01b1067e391819e80bf149402f41b5814606d2175c35d19c50b6e0be862c859f081c20a42cd8c62261a163c0fb091508c60558230812b156c04a42c18cba222a15fc35b057d06ce29281b2827b0d6409e42bf86aa2492154c84b11a90996103802904c90a4e08382c083a71b5467a41499032074a071c0e302910a4635d84ab13310a3e028858882a30e5c0a8428b85da0e541ed428988de12da141c58f00b109de2ac8c6a82a7050c0a982ba84eb1c9c02c40b986be39ec05c834284d3118440e424f841e09a4686832484971cac02c423d859214cc20884bd0c5e15145788401103a1b5c0d142398b220162116c737117d088e19f86c6843f133c29a855909dd086e47f8058842f0d7c39b849905a20b6a101c2a9088d08066e9801083e70b6432741f1987e1e4c4e641e79376008449c41e3899e21f20efc6211346075622589988337062c3388661033506ce0d989988397092c68341b38a4615942db41a38ac6284a0cec0e901f620ba091c5550d9103260ce80c90596048a0cdc5650a6a39920c8c2f30396259207cc0f90021052608881488307112c481417d899a333a07fc411059203fa09ec3d51d0a03cc1ea8e850b46388c1a480388257367c60b4117804223ea08ac1df002103b647a8adb11f5039e251854c81c303b400840c7802205cc073407f8d4211e4127820708da18dc57b859880e3159c008405993a20d344828059018e25a41ac81f3051e03cc03f82f300220e340708b3918a6144428a899b00e226f2070c05901a703cc04e85350aca10dc27740c780b20db46928ccc80b30384387834d120a231c18789cf0c3a0d7402c87350a461ba44268791109e206c3cb88510f4a0a3c03f82f700222c5c0e089df018e266c029885709562ec406c85530d7a18ec23b40c7918e0c3c4e7834d120a0a3c17b80e10e1e18741ae80590e6a148c37488510f4a104406386eb15360094595820f044208d41358823048203a418840c788220164147807f0022231c18789cf01c21c3c1a689050c3a0d7439a85230dd2213c40d81c113be21443d282f7162e21343c8875d1312228c60286f31ab20c2433881d70d7a26f40e286b1096204044ee8a8b01aa03a45898823020a07dc340405981c20d3448288c7061e273c30e89690e7a0a3c2b2807f002206fc28589710a3a0c244de403f84460dc42ba839a806f078c008402f918a2cfc4dd401191ca00bc387801113d2238a008c02f00221c4438e88e70aca00fa017c02f119e239401b813d022e034c4f7884d0f22211c511875b0022234c43584870de21bcc39486510ce231544738bc9075a307c29d80c700b20bdc30e861e818f183c34182870a5d016601b88e5027a1bcc3388bc9099e0044378872911ce315401788cf00b218dc466402f91ca00dc09e811701a627bc4268791109e1e5c00881d5090e1bcc63488e70ca2315406388c906ca233401788dd0612235c28f82b90435031e01b88e5027a004437986711792133c62a8651022e0754473848701a627bc42687910c3a117c3418182806f045c47280d313de21443d286610346192c0d988e3018e235c2088887004a2cac464860f041e0bdc135803702f9031e0d988e303460a0c00888e50cc20c0c31c811701a627bc427881b0f2e21443d2884714461ef44fa88d310d6147c095861b0322233c56b8115180a239c466855103360eb4341805914b22b846cd837d04720bdc1df857d018e1d1c61a877a832306cc471861b11ca045c31c866102560044181851f01a627bc4268791109e206c3cb83d511a621ac0ea8c0511ce15440cd86870d06215c66a88dd032215f410d88c9040608b20d9c8e519b600420d1c01111ca19842e58639022e193c33d81a311ae04ac66d88e28347172c47286610c9e19ec4438025119200040bec115119904ae008830301a627bc4268791109e206c4238a2311a621ac30d851f09561ad435d865505fa0bac377872911ce10845ee8c8f19f2063c37f411580220d7c6208d270229045e4728011014a045c1f58292822f239406585a1158e172c11981fb063620aa002c737000a0b6a01bc237048200dc103845906cd020e208853701e62a5c041411581d238e207bc80309e203c626882dc81a7004406988c906ba) (ReplayFast.packedGroup 6 0x156426781ec806f187419d8355040e148c38e86e910a2213c42687a50f2e1e4401b845910f60b3c0b986d880df049c04c8903002224e4103802f00522664037820f046a08841b4884502e62734047826901be26ec0688951150a029a06fc08f040e09a439b823504422114074848d0a520b2c1f5807518d6048c4b7860481a3023c10381690db231ac13e838e80df049c04c802f005226640d9890303be004449c8355064a035403789cd0e220da4374821302f62142037c0d500a6081c04787370c06179c03a840709d20684250843d0fe21fa40bd821300de1d4205ac08f1b1500be01789388133081c23c8af704560dac2f38585016a0c8c08f824d09c613ac3344011840e03e4008833b06f100de17b820713320a440298bc70cf6256c137401185c2240c07c8d93127200bc0388037005200444cc8325041e08d41b48845139a057c0ad80d1011e1cdc11680990bc2048a017c20700421fcc4dd401f840e160c1da8903003e0cec0ff80fb01bd007e2c185851332014c12f89cd0c3a0c6c49c8355024e1c44584884710a2213c0ae875d0f4a1e5c1b38265005e0dcc0ff837b003d09961aa80d905621e14203855101aa0a7a0abc33b040e11e4115805d0bce0aac20b828d0756055a0dec0f9064906c6132820d0716052a0a7c56309e5007e09383fd005203542c180fb06a206cc0d88c5f040e25244c8882f1772053c02981f7041a06f421c8237003e0c121bcc32501e21b621b3c0f903fd061e103808f06760a341a6818706ce0aac1e0808b062e0fec4b784270726244a070c38701c10d4610387f285c303e466b40b1890602c2127ce11049e0c1207ac2e111d502b605680f506490a76354883085370a740af807284ab09fc07d815482e3095414d40a787520d44029851b020e029c59f87b30f721efc3c1837902e204da1fec35d06a622b2084c10908d505d6620835f189a03a40ba873516bd07560ea8996848f06c40de804f048d00be0178938878b0e6c41843b599ae0dac21b402f92a227d4462835507520ed40174247892a11ec3a2879b048e36da170c36b1b5e290443b8833107d0ab631283fd055a0b841e244299152092447543f389ae161a0bfc36b120504a607e8129168101b6036817e87e313041ce43e386b6046c1a74383879e0c94562815f1c050bd62558cf907c61ad20cfc5a7033e15ea159c6ef16fe269a0b1c1630701046e197811a84f7014c600830483b70eb40f5839d075a0fcc0ed83b90b6a1bc2064c5290ac603220edc3f307e2076c159421d81f233ea0fac33b07560eea0ccc529033103861d683bf0db20e041d8828309a205aa064c23901c203242e0404d865e013443a419380e203e427741418a36041c13d829501aa0502090cd450241033e1978357070609b4021838103260bd40fa80730db2033c214821d10d91186029851b1802384222fc63f0d1d002e2b1800a8417129446241a78676082a0b1c1a702c50ff632286430c490b461c383ba84530a0c1fe417584520b440ba44558e66170a223c4230d750c4e1dc83bb066a069a05cc37d065e02e20bac3f107e605d44a641eb83d60c4a1d3c27502b10e161a586f084f70e4413d42f5874e111a14cc37d065e0eea0e8c7130a2a0d740e082f50dd1061e19d839d08a901664cc839108be24e41e7839f04f6118411582bd0c660e6c14c848503a2061c2a38543070a069402c44618da608ac4c1899888bf117c3698d4088bf0d8458c839b1a390796317841103c9115e0238b110dd10f3e72e895081b3014c38e80d90ee202ea0f9c33b075607cc1e742eb840e101c31080530a4a097410785df05d6195c38c87a288ab0a341a683ba88a70df41d683f6889f0cb44dd444d8e3e04f43744447813e0dfa0e8c1d11306172c56344418c362664307861d120608ac2c24437951238f221ac15f108910ce1ee86f0884b03cc02f84ac84f7053414a4219873e1c5451e41e981f20c820a6c1f50735017e06a80f9037e017a04bc0d5073604e409981f7012d051e10c827a81bb057c00840278a6a08f46e182c7004e088413f406987aa10946e4813c804f112c07989990a6a01c438a8acd1b860b1c0f48903027a0884422802703be001c28c86e9127221441cf87d51c11009e22589bb00d216d426680f3029a051c2788113004e0ffc1108dc280d3112c034842d01b901a64dd84cd05ae044c0798dc300d213c2218c0750d9216ec36543bd84720cd42274383865e0e0a13bc519137501d632d82768017156429a80f30016005400983bd00e910be0008c1684ef112c24482768857240c0008938884b36ac4b3439d873a0e6404c434f857e22c41a788ac881f092c20744159bae259a209c2bb17ad103e19783c087fb0cbc1be83be87970c2c6c688ac86170d4c1aa88a8845b022c04483cb045909f639b846d099209f416c8977062e258a011c52b0045048e185812285eb372c28b405180a20bd458a42238896139c333808f0dce13e411140b18162131a1fdc42b1b7d0fe61e986f087eb0f746ac43ef92ca099e225896681c3133429483350472099c16b406781c2019a1f6c41d0a3610e21f5c55915010f9e2288a8087070d5c1dd41ab81c201c427a416386ae06ac407837e801f053c007816307050dee06a851b16b506ae1ab8058804713341bd8023111a06ac5f483c687c7)))) (q (q (q (ReplayFast.packedGroup 6 0x8d408840d986aa0afc1fe80f480bb1a9c00f811f0e3a21343c8805d11de03644ac405d909a1e44427881b067e1bbc2198d571b3e2dfc32881c105ea26ba008c20708f22bdc115805d0d3a198453984cf13fa0042090c459059e21ec088c17304c1009619d80250232028c00f830701c200a4088834f12ca0dc46da81e882330d2c1114111867e0492012c02503e2032e267826081830cfc0524049819608cc06082c28047000c0118565090e0124110823502e6026466940498006008c24384a5023a06cc22580e1009224ac49b89250c36047a024c0030046121c070811d023212940248371063d01261aa811d0366112c2b2820704ba11e4051869d15ee1c4408885b70c362c24423885113ea1d7408f895f10fe2b440838e2501aa03e404c83af026a07dc0248246823f0c3c0de411d8aca009416485330bf6198473241198aca06a42848c0514e5008e0018119023a047c11a822102e6008c107802901c20484475892b06ba18841b48351126e14e466d83191b6a2492090c2350442083c185802102420d4429c88fb04fe18841b483dd137236d466d895e8047081c22c85fb0046088409180211bfa03a44504123833a0b6a08ec003023a047e45682b5004222f42468204823b04642c280031182007c014871301c2081c08e88eb125624dc05d884901b104762c288c1003e1c4c103830b00421ba44268791023e048409180d98956036417b84070239048e10387f311f5048610387f31321047e46082070fe626e208ecbcf0bd10466115811881030204456411980061a7423c82070bca1984539855d11822bdc1fc811186d636bc52083fe81c3160c10380cb0bd2032c10382330183032c18d86f307fe13ac0bb40b58c62028a014c51113b224a4266888d02f9007e4d1830713461122008ca0107fd000e00180110492081c2368967003e029c06f802901c203044e68441118a06cc18780b48183160c08885830181007e4b3801f139a00a4070890300fa045412482b4822b0c044cc84410e2a06cc3d0830f043901f62c1807d022303cc6f3407d8b06240c4cc89670e2a231401ec0bb10a21d742128324803f081c047801f00fa00f2070c46d06c20ca206fc20703c503060a980c1017d034607d809881830cdc47940bf94e6104c0a185e8816b081c07c852110f9026607483c48053116443d8098803f023c2368207044228444894011800611b41af801f06fa39ec1a1825100222294088884480230d7c0ee801f08da0df473d8251013226641298b35003a029c4e682f708820d0c46280650e1e1c740fa8011129a31ac53984531096158c13988030332048200fc01d04020d7c0ee846d003e273422082f70e2200a44cc806502f22312032c35d0366014c22180ba805327342208207010610440128459005221ec16788c5055a21140b989bb01d213cc2a881d0803f0074100846d040e023c13480c100fa05e44cc808f06be077459a846d040e23140d980c9000a019411082510b9e083405a801e80fb106411a85e680cb023c236884500ca01f40688253129a046418b80be81a311b41038b29087d0326029835d0c420d7c38981c1017621443ae87a5026e1e1407e80d5068a047440140c1811e081c012887b059e1e4c4fe884481330b3c01ec1730c6d007e2aa814a803b0d7c6268a411be900461d682288007081c0088939118a000c4b3801d003e0cec01e404b840e17a40f98a72807b03cc1bc403781e607fa00fc96718c2273446282a1120602244cc80f307920e7c00f8535043e00dc0ff838d060614644dd84cd091a00be5fa84f0803f0c04310889f161a147c2b08847109a27cc343867f14461e440e381bb0292073c561893106cd0076150890301122664310893906a603cc12f802f014e147c0108db513761334296848d09e20f9c5fa400381122664150890301e624e401e836d003e273417b8099003a0bdc3108353113e147c255871d0dd2214442687a50f2231d45d886bd0ca60b1c191820f044209c4162884500961a44060800281330db404c801d8a6a007204cc7110542240c04489990c420d4c079851f0956008437489bb109a1334296848d1b8613c42ef85c8803f0a8449c8187005e008400f408981e6193201bc0f3043e14d4038811503560a9c2e385c108fa02241e1402f81e6087c01485350542081c0478913046a088413f800b071e13e40c28430803f0db40798a79003a364c193852d046a20ba008c127127200444b3801f005e02641b8890305e6029c63089cd088200dc01481b313320c3c3d080f91a8d029e19d8207011e0a3415587f30db2109c268878a8133081c11581570b0a1fcc213402f803e259c49c8355024e1c541cf809906e2240c017802903be06cc37488510faa38240f440999272259c1cf871506aa01bc0df838d07be1f2c4fa8351027e26ea037c0f915a1007e4b3893906aa097c2c1836718c227342c281bf088206cc4cc86e910a21f543ae82f1012e0c92008c939024e081c00f80110132240c037833b030e273417b803700520eb44cc80c9046a0884175884502e6029c06880e9029e31aa064c939040e0cec07081270132240c014899900a606cc1d68355014e0c9406a80fb01d221140688c6b019226ec08387b1046e06c2068c33b040e069c1d581f50fe608dc1e08391137615e419940a78506) (ReplayFast.packedGroup 6 0xa459a886f11e222a41e58b09108e21345118791003900b6001806b01bd00a6001800500d60024353801501be16842a88b351152021c158801380520762004c015166a23d2002c179000a24dc66d8938800b000c07b80e107fa00b4004820b1a46034c002886913990016001820b000219ec1fe825d19b61cdc29484cd0326068c03b800500960c74110823505960fac278884500ea004c2ef83b71462059203bc0030482254454280dc80971334294801519b60c9407d80e9108a02bc03a84fd0f25002600180e10482097407b8615002a0f543898929001a1ba4428875d0f4a012c4618087060a002456a820f1c6e0c92025c003002a24a41208cdb118a03bc10e8304805b000c07080010cf60ff412e80150b060f84071804b139a070c2618737021a027c366822d097600b4136807681c7038438980e281ef00544cc8cdb132d038e00180151252185c37488510f4a1d74120836701c60124077c003118a070412740e3802a266422a899681c30c1c66d80df966a240a057c003002a0c9463880e314e613ac284409f80060ce42c184c3025a02bc06f809f02ce05c40b0893e803f01c407c801f1b26148419287c509e503760c683a90f661edc49a87bf0eb211941528e1081a726ec22589b8819b060c18340c7800602441de896c805b000c0488529099a01c40d1802d018e07ec732858d1b8e13f2065c07100cd02965bf8d570255020e53985ea806b000c341842109560ae401a86bb0276195432982fd1aee15345ee818f19f1007600187170d06184400088f500061a0c21084ab05721aec32a865305fa0fcc6bb40158106005424380a4802b007400180a5067e355c6cf80b90de20304069812516fe2fc438e8c17002a003406e87a880ff2cd4454401d81c2029466d80d3009201fc1af8c41003a349c1578e3701030d7417b80ea80ff000c1e580cd0d06032c03f82f7010203ae001860f0d061c4c0e085230dd2211c428884d0eba1e44621844681971044266830902fa14ac19e80cb01d22cac1108402819b1044066830902fa20b40748dff16550126024831b04da11c2070c0a508220f7407c854081af1334184817d066a14ac5b240cd9372008449b40cb800615bc2ae842f17e102960418003014a03841d688c508220b2429980cb01a606e44dd8903019a14741ae856318d6172c1e880d501f603a427088450db2088419785e91272191c3218241020e2e9c12c87b10732011406b40e1800623140528411047a14cc06989cd12061a0c307871106ba10ac0ba80f705ee03ec0748845044231c432886b7107620f452289fb0eb615e4374851d0be626ec20d8dc681bf25341f4830c81af0ee42d88444819b0eb40698533059210442578b51050a095436b84d105ba03ec63880cd01ae12e400a40d7888a116c2e340cd8006191c321820d05320eec1cc8258819714cc1d68239066a03ac1ce83be814b020c00180a5019606e444f8985118a26ec4ec81c101a6240c1ae861701c20d7c0ee80cd065e0df41a08343046e18ac06f80fd06fe27344a8871d05ee1ba45898851109e1d6c06b87a510360a1c13589dd13be0842066c00306ba185c20881c1113e1c4c2bf81d10dd215444238851109e1d7440d85ad019a12842118045139a04e4317854501aa039609784f281c3000c481835d1376029420881c1127210ac0f38241020e19ec070870f0e3a273431783310f721e0c3d6813709fe01142bc820307e20ee2070c00304820d7430b86e90526211a069c36b01a5037e001862f069a21ec12b808b01260b4c0b783f681bb0e1c1bf8381034a0c4a069c22b057a350436985b9064503360018411113e15fc2d684a10846080c31789cc819703344818003099a05f406580fb01d224e4422847104421c044e6806b066a2802066c52b0819032e266817d0a560cf4074847116c5029605280a6815b0d7c62680891be9029e299807101f20a12014c0290b9a02b420240a58006104407c852109e611440be82e1040224e448181e7158e172c0478951001a1c744e681f10311023e6c98387064a0e0411a843481130394190405d8ce203ba025c735014900a607281fe804720441b48840803f039406e401186da2032001c0110006037c2368025004500460018011040e023c19d801f0a6a09d4014819a803f023c19d80cd00ba000c008835101120a840538427003e034c065804b0ade0f7449789af0b460e347258c528097004415080d30676032c53980f309e636b426882dd0ce2012a069c2070cc207ca047c0030022034c0668003011e0f4c5bf86ef01b319c433082e2811f033400882a10112000c1038667011e09a4379855d05c60b0416c838e819b05e4008407f822e23aa02ec0e1000500a626789fd14022bb422e40258ce219844474003930a000a008c029004a004410381e3019a008c4aa86710cc20aea014c985004b0044001846d040e0094338866103c6223a012c011004701fc31b84d1066e0b7446040118046261400880231166249c1aa8985004a1594225811d052e121c4c0896b036625d44aa87110c360e7c09840258046249c10380210fe625d2011c023000600461d3802500520cec1038121040a01240088119003e22dc458834f1152230c2558db507ea2d12012c0250e3a1a9c07080290676081c0908011003e0364374805d0442)) (q (ReplayFast.packedGroup 6 0x147417687cb0f9a1f441d083a313f6288c3c687911bf638ac2f98c0f0d761adc20f84730ca61f942a484bf0a7a14fc0364033800a000c1ad83070322185c3af8523036614744e685650612034a016c0050056007400482b512ca00b474288ef0322259c0758003000a183c38886830ad6075c06c883d05921d6c05d8958805b001415a822b005a36ec15f402d8006001400489650c1e1c4415a801703661ba400180050012259400b8959108e00b41b08d1d01420cb406884a712bd00b60028003005600244b289670e22213c40d8797108e288c426879112aa183c15a80170366256401a85650ad62b4406c80d1099e28042848032802f001411582bd002d00ae0028003003a002415a802306b606fc0158049005a1a0c481842b00fa0c042088a6501d615c44a882c90a66010c0d18c6a805b01244e6402b800a000c00e82b5004606fc38a835b0012028c307802b0dd2144420681b2805700140158049130a0d6c42887d50eba33cc10a82951272034407f81b3012e2662015c005000601244c2860f0e2a0d6c2918ad10dd2034442882bd0faa1d744cc8cf3012e085449c4023800a01244b3401d800a0ad41b3806f002a003c011801d1206029c08a40238012003c4e64015800a259c007c0f907ba0c9437985210bc213ca004c00500061a9c15a8009047a06cc00a835b0e2a003c2d286e910a21f543ae87a503aa0334029842503fe0bcc138820f108606f200fc1bd003e088411a81e10535003e0018005002a1c5415a835b001208f40d9844b0d4e08ac05a81d50c2a1ba442887d5004600ac1b0800e8057001438a82b506b624e41cf89610379008e00281ad01a20a5200ac0050012099a007cd1d03960342004c005056a003c0048015003a008c63440298c2e36d2011c0050006005400782b500120074008838d0cce0d6c0e685230e2615442b7855d0826172c31c81890b4a1ba46da8b3910a2213c43788f111ea0ba417c87d51036332c68f80e70b5d00760028003056a0d6c2918713113e261448186171b6a0bcc37480f9108e214451187d50f4a0c946c983110f6a2c5c1078235074609ac054807308f608ec70b4015800a0ad400780090e26160c0f28049133200f44814009800a1a9c11580b500120054449801781a20c9200ac005000609741ad81cd0a461c4c4c28ad101aa034407c887b071a266430a86e91626314c42880fd05d21f543ae87d3012e0e4449c8de9152100260028049079a0022007c005056a259c00788ef0022004c6348003000a185c2a8892f03a2172c248895e802700141b8802a80230f74634400f800a0b344978c688013000c35380b5067208c411782270156089420b82ef0d92131c0458160800b05e400880090416121c00789cd01be000c3888015133200141af801301761b942278846802300241d680b90009003e0048217000900260018017000a00241be8a25001e0044197835f068603f41048e7a802f002400280b90012001419780150e1e0cfc00e88c51332037c009c0030c1e00141af81dd002a0bdc032400982f20022008c005114a0d7c00a8d251a4e2042004c003002a24a4002835f03ba004459a8c41189a349c1078013001238dc0768adb06d222f2004c009000a0d7c0ee801511ea22dc04080f680270014620835f1a4e1b942dc40118006002438986a719b603dc4628011137615fc247880510021dd44238e7d017608dc688890280231a9c07b8cdb000a1b9406480de801300141af81dd002a02b40448c4d0012349c107823519b6008c00b400f86da00446928d27105d00266938089108a365c245400582f200140048939067e1bc46ab8bf08013001400483ad02b2000c00a800f000a002404883bd0545003e0028009075a003c6ab8d9f012a00a460b400f800600140048013001e082c00a80c70122240c1de80030c1e0d544dd841d020e328411b804b072200b433d84088097041c5e0813e805b0dac11583ad077215e41d8850300c2202413c83f70eba2822014c36b075a14140f5839c802700544cc88f506d6076a007c30700260332004c003000a0054494800907fa185c12080290e3a0034374884d0f22003c19f80c10dde1bc46ab8d9f05ee194435e84ab128626bc1c38b8c801f000c00a89290c2e1c7437488510f4a1d744cc88c512a203bc708808f05ee003c6cb4029803a00b466d8029118900b609289cc8053000c07b8d23003a040c000867b048200544948cdb13760cd41688951005200b40e0804b074a0cc4349879d0f46395c3c18051008e119a025c00300a61edc3dc87590f060b9c09b402d8006007407b8d2313760cd407c8325041e24d41c883ba805300542c183e10986043405886cc803b0cfc1a689cc801301fc00e8009000a037c19f86f10aa20ac4219401d8006001400a80f7060e336c1a688c5120605fc1aa822b016a344418a8237016e32841b289bb1a16096c19a85e70d86138c5004013869a0c541b5828106d600544ab8cd6800b000c009836d000a1a0c00e800100223494693883e803b0234009c003000a1a0c35380150e22183c00e89731256249c456893901ea09741ae80bb010e211c427884d14461e5c40d879103ae1bcc37785510e6a215c01a81c100250076001800500d60074016873500ba02546ab8b35182d0076001800500d6183c38880150012) (ReplayFast.packedGroup 6 0xc1c00c8667085204f46ee80a511ea0d2c28f839f04321f4a00bc0050012008c079801d12ca2b2c00b8ddd005615740108de312490086001800500121c4c079800d0042148449e895f0a5a3574089810f078e0b5a015c6f3004700240798023000a000c004800f12ce185c1ac801100f236d2008c0370011003e00480050006003c4c2889f12ce0d9c07980110e421a9c307802304ba0d640148999010e147c2558033161a15845a2855102da114442786830d0a19f432886550b96206c2f1819f09be13944dd8335005d00a600480f303f90046004800300220d9c07989cd0056266430a802306b22c3417988510f4a00a449c8241043a09aa019c00900062c3442389fb0c2a019c4dd841d005224e412085f68053092400440238032240a008c00512ce00444b2401f801214dc1424019801202f41b78038802f004c004800501b623bc05e8038802b001428f89588027049c004c005002a004c00483e30829005600a820b000a005400480170a2206cc28e82c9003226ec13a805d03161984209401980120cd426683bd034623cc20040178006004c00f8017071a06fc00a800900520064066861705e61d7c011809103aa0ef402980d3083a00cc197803f0fe2202441383ed0876123c2808e2b1cfa11bc0ca80fd046e08fc1a384b7072e0e5404d403380060a8c22581b480471c3c11e82c918c207c40c540198006004c00f8017005206fc00a800904ba08ac0118091077a013418381d501a6112c20e889f130a24e40838ca10a02090c12288090eba1eec08081370266042c02780188053000c307830e803300643e340178006004c00f81bf002a002402480170122031c1de89991376185420e80291206070c029803312a20e244c78043007a1f2c3e787810f3e1fac023832b07da10ec237840b0fba012a021c0030026005400f81bf0012005c06380491332227c04883bd137600a448181c3006625441c48043131e2734125832f07220f5c01f880903de123a01ec0030026007c0df80490052240c00a8017001202441de81c3006625441c4828b018e263c4cc80530c2a26ec44f83db05fe00f40828151026e1e0c3e0403d8006014c20e847b010a1f6c41b804b0efe1f9c023803c8097000c3de89fb00960dda021c003131e014c20e861516121d7c0c08851109e0bfc3ea879718520fb4144843a806700241ab80328053000c0248015002e26640048091077a26ec20e80c70b06004c00f81bf009a24e40a080288067004c0a681fe803f000c0098015001203e40388367014e007c00782cb018e2b3c4cc8951113e26144dd8615083a00a41978d1d12060bcc02980330e3e010c3ae87c30f4a00fc58b832b03f207240db83d90e9e12fc3ab8749107204d406180c5100a0dd43ba804b88be17ca021c0030026003c07c8367002a002405380c700e2007c567899912a20b2c4dd8615083a00a468e89030066318440488270be6123c33d8579081d00fe00187d50eba1e941ed839108c100ce001805300260bcc20e8615113e00cc584818110a2213c3a787a50f2e1f6c58b803d87da10ec237840a805324e41e7804a802b00140098009007a00fc02188c50236005445483710052276418f8321066a13343b24015800600fc4628013007a010c1c68009002a22dc30a8c5305f6230c1668b9d0709005611580130822350415e8015110e1b5c1cd82a9173a36b2021c03f0092231201fc03d00260024291803f005201441838059045602d416680430696199c6bd80828087000c009803d0a4600fc0148051060e016405a8043071a071c3908985133218545848c5310a20b94174875d15a20e6c04b89391bd2051a02cc00912060d2c0524051912a000a014c0290005010e009822b057a0e6c192403f800600f40098523038e1c8400485830092261401f89990c2a2c2442887d50eba07fc18f80d50736017c07d82631bd2240c50080970eda06b419a82f1137100fe0028049007a004c29181c7001210b40f285c5139a010c1c481ff12a20e6c06782bd007d010e00180130e42183c37488510faa263c1ef8059120500f601e800f118900f6002836701f2004c39080090a4607340078033133210440f481bd0a4208ac279837102da0cbc47940338006001400980090c2a2c2442887d50eba1e940198acf064a0c84107822b06e2240c197835704f500ce00983df1a66240c68e8382805703e4208862f15e221ec56380e502a9005620886330bd5004e00280091162004c7428033057d004e0028013002a259a011c5330819005e002858308220b2429980ff0ae2034465780be802b002453681588027000c00288b10a4600ac307871d0dd2213c40d88510eba002400a81c1002e23bc0118013065e00f426680d7012225643c28053025204da01ec00500060cbc291860f0e3a1ba40e08457109e206c4ef88510eba1a9c43f895512be2774080803d127a0d5c0b1403d80061d6c42382871cae1d5200bc003000a0704291860f0e3a1ba4427881b12ce005c4ac8b210aa200cc0018005002e256411585230c1e1c74374884f124a1314379895f0ce20cd426681c5140202641924033865e001468e80a114020342016c1af00b500ae002800912ce00760028c25056500260028003056a002400e802b005a0d6c38a81bf071a00cc341860f05f62cec59e83e50a4a))) (q (q (ReplayFast.packedGroup 4 0x2742b28c3f1bfe007c56080870bc9000600280030012004c12e80f3001e14d41f7889f130a01a44e6823d0122075400a83bd13760044000893906c6001c694400180060bcc28c86170002090466f8e7d104e1eec3d282b7051e31d400d8108802b00140018009001e273411e81d507de01a400980f30e2a009c1b18939073e367458180d313ea07fc02080ca80270024079800f00320332007c0090006008c024800f0026183c38e8015038e0e3417d801706b237546da8c530f96144428a801d012226442668d1b125601ac12083351a1d007601d8008802f002400a80f3002e0d24566813c802f000c00480290026008c024801505f6003c1c6860f01e6314c55288f4802b00140018009002603cc00b80290122256400a865f114a379c68d822112be20c456d821a802b00140018009002600a44ac84ab0d4e005c04380150046012447782f712aa1c7430786e9108e213c4268a230f2e206c3c880350d7a194456a801d124a2294197829c803b002400180050026183c01480150e3a1ba442887a50046012400b88ef05ee03cc02a4017801200144ea40138012000c0118049001e03cc00b838d0026185c1ac82f31b6a314c288851517d207c400e89970bae27a200ec0091bba05f44dc40138026002400180170e42008c024800f01e6) (ReplayFast.packedGroup 3 0x5f40dc800f003e158c20880110a6a015c01882d500f5001e004801301e6003c29a83631a52134469c8006800b000c004801301e6001400d80171271006e001800910a21e943ea884713ea0064000801506021c7c1ac801101e6003c29a8241192e38741078045037a37540d78b87028900160028003001221343c888510faa0064000801506021c7c00880130c1e1a9c00780f3043e14d40358683079224e435d836300c602cc25081e9078600b46ea4019800a259a00bc8a51bce0cbc11086a911090056004801301e6003c29a852109de1594481401385420022000c0090006003c079821f0a6a004c12e80010896)) (q (ReplayFast.packedGroup 2 0x942f24005801203cc0078535000a34e4078800a800b000c000801500320014003893900d6183c009844d001e02444cc83bd04ed002e00480030002006438f8015000e24e400683b3037a004c00780f3043e14d42088197003e34e42f4800b09a200440b98cbb04b20b7c049816b1afd0046001800901e6) (ReplayFast.packedGroup 1 0x90006003c29a80f3043e00043538013000a02742b2801f03a613bc560808705ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471845 : (runProg 6 (evenMask 217) (s2471845,get4 s2471845 0) p2471845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h89 h90 h94 h106 h114 h125
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471845 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z840 65),(R u101 (R u65 Z1698 65) 101),Z2641⟩,⟨⟨(R u7 Z315 7),Z3910,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1022,(R u101 Z1934 101),Z2810⟩,⟨⟨Z497,Z3995,Z497,Z497⟩,Z1200,(R (R Z2194 u41 41) u59 59),Z3242⟩,⟨⟨Z678,Z4095,Z678,Z678⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2389,Z3434⟩⟩,⟨⟨⟨Z61,Z3784,Z61,Z61⟩,(R u114 (R u90 Z899 90) 114),Z1788,(R u60 Z2667 60)⟩,⟨⟨(R u7 Z339 7),(R Z3936 u62 62),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1075 u69 69),Z2011,Z2855⟩,⟨⟨Z541,Z4016,Z541,Z541⟩,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z2241,(R u60 Z3283 60)⟩,⟨⟨(R u71 Z740 71),Z4118,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1562,Z2437,Z3512⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z926,Z1864,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z387,Z3955,Z387,Z387⟩,Z1129,Z2056,Z2887⟩,⟨⟨Z591,Z4052,Z591,Z591⟩,(R Z1389 u89 89),(R (R Z2299 u41 41) u61 61),Z3317⟩,⟨⟨Z771,Z4149,Z771,Z771⟩,Z1586,Z2484,Z3595⟩⟩,⟨⟨⟨Z189,Z3884,Z189,Z189⟩,Z976,(R u101 Z1892 101),(R u114 Z2784 114)⟩,⟨⟨(R u90 Z469 90),Z3975,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u71 Z1174 71),(R u106 Z2150 106),(R u121 Z3039 121)⟩,⟨⟨Z632,Z4072,Z632,Z632⟩,(R u90 Z1422 90),Z2365,Z3353⟩,⟨Z799,Z1630,(R u114 Z2586 114),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3724,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z853 65),(R (R Z1733 u42 42) u50 50),Z2645⟩,⟨⟨(R u71 Z320 71),Z3916,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1044 u5 5),(R u101 Z1939 101),Z2817⟩,⟨⟨Z509,Z4001,Z509,Z509⟩,Z1213,Z2219,(R Z3260 u125 125)⟩,⟨⟨(R Z703 u94 94),Z4101,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1503,Z2404,Z3445⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u90 Z904 90),Z1814,(R u114 Z2677 114)⟩,⟨⟨(R u7 Z343 7),Z3940,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1097,Z2026,Z2861⟩,⟨⟨Z547,Z4037,Z547,Z547⟩,Z1341,(R u106 Z2250 106),Z3294⟩,⟨⟨(R u71 Z748 71),Z4124,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1566,Z2458,Z3524⟩⟩,⟨⟨⟨Z156,Z3860,Z156,Z156⟩,Z943,Z1868,(R u101 Z2738 101)⟩,⟨⟨(R u65 Z415 65),Z3960,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1145 7),Z2060,Z2907⟩,⟨⟨Z596,Z4057,Z596,Z596⟩,Z1394,(R u101 Z2313 101),Z3322⟩,⟨⟨Z775,(R Z4160 u62 62),Z775,Z775⟩,Z1594,(R u121 (R u114 Z2516 114) 121),Z3613⟩⟩,⟨⟨⟨Z258,Z3896,Z258,Z258⟩,Z982,(R u101 Z1899 101),(R u114 Z2791 114)⟩,⟨⟨(R u106 (R u90 Z476 90) 106),Z3980,(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,Z1184,(R u106 Z2158 106),(R u60 (R Z3077 u59 59) 60)⟩,⟨⟨Z644,Z4078,Z644,Z644⟩,Z1428,Z2369,Z3382⟩,⟨Z803,Z1649,(R (R u114 Z2592 114) u122 122),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3743,(R u65 Z31 65),(R u65 Z31 65)⟩,Z865,(R u114 (R u106 Z1752 106) 114),Z2653⟩,⟨⟨(R u71 Z328 71),Z3923,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1054,(R u37 (R u7 Z1962 7) 37),Z2832⟩,⟨⟨Z522,Z4005,Z522,Z522⟩,Z1223,Z2223,(R u60 Z3269 60)⟩,⟨⟨(R u7 Z714 7),Z4106,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1553,Z2414,Z3465⟩⟩,⟨⟨⟨Z87,Z3811,Z87,Z87⟩,(R u114 (R u90 Z908 90) 114),Z1825,(R u114 Z2686 114)⟩,⟨⟨(R u71 Z364 71),Z3945,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1102,Z2031,Z2875⟩,⟨⟨Z564,Z4042,Z564,Z564⟩,(R (R Z1365 u25 25) u59 59),Z2256,Z3304⟩,⟨⟨Z759,Z4130,Z759,Z759⟩,Z1572,Z2463,Z3572⟩⟩,⟨⟨⟨Z160,Z3864,Z160,Z160⟩,Z958,(R u37 Z1876 37),Z2753⟩,⟨⟨(R u65 Z431 65),Z3965,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1158 71),(R u121 (R u106 Z2100 106) 121),Z2911⟩,⟨⟨Z602,(R Z4063 u62 62),Z602,Z602⟩,Z1402,Z2329,Z3329⟩,⟨⟨Z779,(R Z4167 u62 62),Z779,Z779⟩,Z1604,(R u121 Z2529 121),Z3617⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3900,(R Z269 u5 5),(R Z269 u5 5)⟩,Z996,(R u37 Z1907 37),(R u114 Z2796 114)⟩,⟨⟨(R u106 Z481 106),Z3985,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1191,(R (R u106 Z2167 106) u122 122),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨Z653,Z4083,Z653,Z653⟩,(R Z1445 u124 124),(R u106 Z2373 106),Z3388⟩,⟨Z807,(R Z1654 u94 94),Z2604,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u90 Z892 90),(R u114 (R u106 Z1758 106) 114),Z2657⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3929,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1064,(R u101 (R u71 Z1988 71) 101),Z2839⟩,⟨⟨Z531,Z4010,Z531,Z531⟩,Z1229,(R u60 Z2231 60),Z3273⟩,⟨⟨Z728,(R Z4112 u62 62),Z728,Z728⟩,Z1557,Z2430,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z919,Z1842,Z2700⟩,⟨⟨(R u71 Z368 71),Z3949,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1123 u94 94),Z2048,Z2883⟩,⟨⟨Z572,(R Z4048 u62 62),Z572,Z572⟩,Z1374,(R Z2274 u124 124),(R Z3312 u124 124)⟩,⟨⟨Z765,Z4143,Z765,Z765⟩,Z1582,Z2468,Z3578⟩⟩,⟨⟨⟨Z183,Z3880,Z183,Z183⟩,Z968,(R u37 (R Z1888 u5 5) 37),(R (R Z2779 u50 50) u62 62)⟩,⟨⟨Z451,Z3969,Z451,Z451⟩,(R u71 Z1167 71),(R u106 Z2144 106),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R Z625 u5 5),Z4067,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u60 Z1412 60),(R u106 Z2356 106),Z3335⟩,⟨Z791,Z1616,(R u114 Z2577 114),Z3633⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3906,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1017,(R u37 Z1913 37),Z2803⟩,⟨⟨(R u106 (R u90 Z485 90) 106),Z3989,(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,Z1196,Z2177,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z671,Z4089,Z671,Z671⟩,(R (R Z1470 u25 25) u61 61),Z2382,Z3413⟩,⟨(R u1 Z814 1),(R Z1658 u94 94),(R Z2619 u59 59),Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3719,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z843 65),(R u101 (R u65 Z1703 65) 101),Z2642⟩,⟨⟨(R u7 Z316 7),Z3912,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1023,(R u101 Z1935 101),Z2811⟩,⟨⟨Z499,(R Z3997 u62 62),Z499,Z499⟩,Z1201,(R Z2195 u59 59),Z3244⟩,⟨⟨Z685,Z4096,Z685,Z685⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2392,Z3437⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u90 Z901 90),Z1791,(R Z2670 u50 50)⟩,⟨⟨(R u7 Z340 7),Z3937,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1076,Z2022,Z2856⟩,⟨⟨Z544,Z4034,Z544,Z544⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R u60 Z2242 60),Z3284⟩,⟨⟨(R u71 Z742 71),Z4119,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1563,Z2444,Z3514⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3831,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z932,Z1865,(R u101 Z2729 101)⟩,⟨⟨(R u1 Z389 1),Z3956,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1137 7),Z2057,Z2889⟩,⟨⟨Z593,Z4053,Z593,Z593⟩,(R Z1390 u89 89),(R u101 Z2304 101),Z3318⟩,⟨⟨Z772,(R Z4151 u62 62),Z772,Z772⟩,Z1588,Z2485,Z3596⟩⟩,⟨⟨⟨Z190,Z3885,Z190,Z190⟩,Z977,(R u101 Z1895 101),(R u114 Z2786 114)⟩,⟨⟨(R u106 Z470 106),Z3976,(R u106 Z470 106),(R u106 Z470 106)⟩,(R u71 Z1175 71),(R u106 Z2152 106),(R u121 Z3040 121)⟩,⟨⟨Z635,Z4074,Z635,Z635⟩,(R u90 Z1423 90),(R u106 Z2366 106),Z3359⟩,⟨Z800,Z1631,(R (R u114 Z2588 114) u122 122),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u65 Z856 65),(R (R Z1737 u42 42) u50 50),Z2646⟩,⟨⟨(R u71 Z321 71),Z3918,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1046 u5 5),(R u101 Z1940 101),Z2824⟩,⟨⟨Z512,Z4002,Z512,Z512⟩,Z1217,Z2220,(R Z3261 u125 125)⟩,⟨⟨(R Z704 u94 94),Z4102,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1508,Z2408,Z3446⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3801,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u114 (R u90 Z905 90) 114),Z1817,Z2679⟩,⟨⟨(R u7 Z344 7),Z3941,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1098,Z2028,Z2862⟩,⟨⟨Z551,Z4038,Z551,Z551⟩,Z1358,(R u106 Z2251 106),Z3298⟩,⟨⟨(R u71 Z749 71),Z4125,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1568,Z2459,Z3534⟩⟩,⟨⟨⟨Z157,Z3861,Z157,Z157⟩,Z945,Z1870,(R u101 Z2742 101)⟩,⟨⟨(R u65 Z418 65),Z3961,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1148 7),Z2061,Z2908⟩,⟨⟨Z597,Z4058,Z597,Z597⟩,Z1399,(R u101 Z2317 101),Z3324⟩,⟨⟨Z776,Z4161,Z776,Z776⟩,Z1597,(R u121 (R u114 Z2519 114) 121),Z3614⟩⟩,⟨⟨⟨Z260,Z3897,Z260,Z260⟩,Z992,(R u101 Z1901 101),(R u114 Z2792 114)⟩,⟨⟨(R u90 Z478 90),Z3982,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1186,(R u106 Z2161 106),Z3198⟩,⟨⟨(R Z647 u69 69),Z4079,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u90 Z1431 90),Z2370,Z3384⟩,⟨Z804,Z1650,(R (R u114 Z2593 114) u122 122),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3754,(R u65 Z32 65),(R u65 Z32 65)⟩,Z876,(R u106 Z1753 106),Z2654⟩,⟨⟨(R u71 Z330 71),Z3924,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1056,(R u37 (R u7 Z1971 7) 37),Z2833⟩,⟨⟨Z523,Z4006,Z523,Z523⟩,Z1225,Z2228,(R u60 Z3270 60)⟩,⟨⟨(R u7 Z722 7),Z4107,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1554,Z2415,Z3469⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,(R u114 Z909 114),Z1827,(R u114 Z2689 114)⟩,⟨⟨(R u71 Z365 71),Z3946,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1106,Z2033,Z2879⟩,⟨⟨Z569,Z4043,Z569,Z569⟩,(R Z1366 u59 59),(R u106 Z2260 106),Z3305⟩,⟨⟨Z761,Z4131,Z761,Z761⟩,Z1577,Z2464,Z3574⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,Z961,(R u37 Z1879 37),Z2757⟩,⟨⟨(R Z436 u89 89),Z3966,(R Z436 u89 89),(R Z436 u89 89)⟩,(R u71 Z1161 71),(R u121 Z2102 121),(R u121 Z2936 121)⟩,⟨⟨Z605,Z4064,Z605,Z605⟩,(R u60 Z1403 60),Z2333,Z3330⟩,⟨Z780,Z1605,(R u121 Z2532 121),Z3618⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3901,(R Z270 u5 5),(R Z270 u5 5)⟩,Z999,(R u37 Z1908 37),(R u114 Z2797 114)⟩,⟨⟨(R u106 (R u90 Z482 90) 106),Z3986,(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,Z1193,(R (R u106 Z2168 106) u122 122),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z659,Z4084,Z659,Z659⟩,Z1447,(R u106 Z2374 106),Z3390⟩,⟨Z808,(R Z1655 u94 94),(R (R Z2615 u49 49) u59 59),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3762,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u114 Z894 114),Z1765,(R u60 Z2664 60)⟩,⟨⟨Z334,Z3930,Z334,Z334⟩,Z1067,(R u101 (R u71 Z1997 71) 101),Z2841⟩,⟨⟨Z535,Z4012,Z535,Z535⟩,Z1231,Z2232,Z3274⟩,⟨⟨(R u71 Z733 71),Z4113,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1558,Z2432,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3826,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z921,Z1843,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z369 71),Z3950,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1124 u94 94),Z2051,Z2884⟩,⟨⟨Z573,Z4049,Z573,Z573⟩,Z1376,Z2276,(R Z3313 u124 124)⟩,⟨⟨Z768,(R Z4145 u62 62),Z768,Z768⟩,Z1583,Z2475,Z3579⟩⟩,⟨⟨⟨Z185,Z3881,Z185,Z185⟩,Z969,(R u101 Z1889 101),(R u114 Z2780 114)⟩,⟨⟨(R (R Z463 u26 26) u42 42),Z3970,(R (R Z463 u26 26) u42 42),(R (R Z463 u26 26) u42 42)⟩,(R u71 Z1169 71),(R u106 Z2145 106),(R u121 Z3036 121)⟩,⟨⟨Z626,Z4068,Z626,Z626⟩,(R u60 Z1413 60),Z2358,Z3337⟩,⟨Z794,Z1627,(R u114 Z2579 114),Z3635⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3907,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1018,(R u37 Z1914 37),Z2806⟩,⟨⟨(R u106 (R u90 Z486 90) 106),Z3991,(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,Z1197,Z2188,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z673,Z4090,Z673,Z673⟩,(R (R Z1472 u25 25) u61 61),Z2383,Z3424⟩,⟨(R u1 Z817 1),(R u37 (R u1 Z1666 1) 37),Z2629,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u65 Z847 65),(R u101 (R u65 Z1704 65) 101),Z2643⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3913,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1028,(R u101 Z1936 101),Z2813⟩,⟨⟨Z500,Z3998,Z500,Z500⟩,Z1206,Z2217,(R Z3258 u125 125)⟩,⟨⟨Z687,(R Z4099 u62 62),Z687,Z687⟩,(R (R Z1499 u89 89) u125 125),Z2394,Z3439⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3791,(R u65 Z64 65),(R u65 Z64 65)⟩,Z902,Z1799,(R u114 Z2674 114)⟩,⟨⟨(R u7 Z341 7),Z3938,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1077,Z2023,Z2858⟩,⟨⟨Z545,Z4035,Z545,Z545⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R u60 Z2243 60),Z3292⟩,⟨⟨(R u71 Z745 71),Z4122,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1564,Z2450,Z3515⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,Z935,Z1866,(R u101 Z2732 101)⟩,⟨⟨(R u1 Z392 1),(R Z3958 u62 62),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1139 7),Z2058,Z2892⟩,⟨⟨Z594,Z4054,Z594,Z594⟩,(R Z1391 u89 89),(R u101 Z2307 101),Z3319⟩,⟨⟨Z773,Z4152,Z773,Z773⟩,Z1589,Z2486,Z3599⟩⟩,⟨⟨⟨Z191,Z3886,Z191,Z191⟩,Z980,(R u101 Z1896 101),Z2788⟩,⟨⟨(R u90 Z472 90),(R Z3978 u62 62),(R u90 Z472 90),(R u90 Z472 90)⟩,Z1182,(R u106 Z2154 106),(R u121 Z3041 121)⟩,⟨⟨Z637,Z4075,Z637,Z637⟩,Z1425,(R u106 Z2367 106),Z3372⟩,⟨Z801,Z1632,(R (R u114 Z2589 114) u122 122),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z859 u89 89),(R u106 Z1749 106),Z2647⟩,⟨⟨(R u71 Z322 71),Z3919,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1049 u5 5),(R u101 Z1941 101),Z2829⟩,⟨⟨Z515,Z4003,Z515,Z515⟩,Z1221,Z2221,(R Z3263 u125 125)⟩,⟨⟨(R u7 Z710 7),Z4103,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1514,Z2409,Z3452⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3805,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u114 Z906 114),Z1818,Z2680⟩,⟨⟨Z360,Z3943,Z360,Z360⟩,Z1100,Z2029,Z2869⟩,⟨⟨Z555,Z4039,Z555,Z555⟩,(R (R Z1363 u25 25) u59 59),(R u106 Z2253 106),Z3299⟩,⟨⟨(R u71 Z751 71),(R Z4128 u62 62),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1569,Z2460,Z3540⟩⟩,⟨⟨⟨Z158,Z3862,Z158,Z158⟩,Z947,(R u37 Z1873 37),(R u101 Z2745 101)⟩,⟨⟨(R u65 Z422 65),Z3963,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1149 7),(R u121 (R u106 Z2093 106) 121),Z2909⟩,⟨⟨Z598,Z4060,Z598,Z598⟩,Z1400,(R u101 Z2320 101),Z3325⟩,⟨⟨Z777,(R Z4163 u62 62),Z777,Z777⟩,Z1598,(R u121 (R u114 Z2523 114) 121),Z3615⟩⟩,⟨⟨⟨Z261,Z3898,Z261,Z261⟩,Z994,(R u101 (R Z1904 u69 69) 101),Z2793⟩,⟨⟨(R u106 Z479 106),Z3983,(R u106 Z479 106),(R u106 Z479 106)⟩,Z1187,(R (R u106 Z2164 106) u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z651 u69 69),Z4080,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u90 Z1432 90),Z2371,Z3385⟩,⟨Z805,Z1651,Z2594,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z889 u26 26) u50 50),(R u114 Z1754 114),(R u60 Z2655 60)⟩,⟨⟨(R u71 Z331 71),Z3925,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1058,(R u37 (R u7 Z1973 7) 37),Z2834⟩,⟨⟨Z525,Z4007,Z525,Z525⟩,Z1226,(R u60 Z2229 60),(R u60 Z3271 60)⟩,⟨⟨(R u7 Z723 7),Z4109,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1555,Z2418,Z3475⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u114 (R u90 Z910 90) 114),Z1836,Z2692⟩,⟨⟨(R u71 Z366 71),Z3947,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1109,Z2034,Z2880⟩,⟨⟨Z570,Z4045,Z570,Z570⟩,Z1372,(R u106 Z2262 106),Z3306⟩,⟨⟨Z762,Z4140,Z762,Z762⟩,Z1580,Z2465,Z3575⟩⟩,⟨⟨⟨Z163,Z3868,Z163,Z163⟩,Z964,(R u37 Z1880 37),Z2769⟩,⟨⟨Z440,Z3967,Z440,Z440⟩,(R u71 Z1163 71),(R u121 Z2106 121),(R u121 Z2937 121)⟩,⟨⟨Z609,Z4065,Z609,Z609⟩,(R u60 Z1404 60),Z2344,Z3333⟩,⟨Z788,Z1606,(R u114 Z2573 114),Z3619⟩⟩,⟨⟨⟨Z290,Z3902,Z290,Z290⟩,Z1005,(R u37 Z1910 37),(R u114 Z2798 114)⟩,⟨⟨(R u90 Z483 90),Z3987,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1194,(R (R u106 Z2169 106) u122 122),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z661,Z4087,Z661,Z661⟩,(R Z1468 u25 25),Z2375,Z3397⟩,⟨Z810,(R Z1656 u94 94),(R (R Z2616 u49 49) u59 59),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u90 Z895 90),Z1773,(R u60 Z2665 60)⟩,⟨⟨(R u7 Z336 7),Z3932,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1999 71) 101),Z2843⟩,⟨⟨Z538,Z4013,Z538,Z538⟩,(R u90 Z1328 90),(R u60 Z2233 60),(R u60 Z3281 60)⟩,⟨⟨(R u71 Z736 71),Z4116,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1559,Z2434,Z3508⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3828,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z922,Z1844,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z370 71),Z3952,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1126 u94 94),Z2054,Z2885⟩,⟨⟨Z583,Z4050,Z583,Z583⟩,Z1377,(R u37 Z2278 37),(R Z3315 u124 124)⟩,⟨⟨Z769,Z4146,Z769,Z769⟩,Z1584,Z2482,Z3589⟩⟩,⟨⟨⟨Z187,Z3882,Z187,Z187⟩,Z970,(R u101 Z1890 101),Z2781⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z3972,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,(R u71 Z1171 71),(R u106 Z2147 106),(R u121 Z3037 121)⟩,⟨⟨Z628,Z4069,Z628,Z628⟩,(R u60 Z1414 60),(R u106 Z2361 106),Z3339⟩,⟨Z796,Z1628,(R u114 Z2580 114),Z3639⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3908,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1020,(R u101 Z1932 101),Z2807⟩,⟨⟨Z493,Z3992,Z493,Z493⟩,Z1198,(R (R Z2191 u41 41) u59 59),(R (R Z3234 u59 59) u61 61)⟩,⟨⟨Z675,Z4093,Z675,Z675⟩,(R (R Z1473 u25 25) u61 61),Z2385,Z3430⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1672 1) 37),Z2633,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z849 65),Z1712,Z2644⟩,⟨⟨(R u71 Z319 71),Z3914,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1032,(R u101 Z1937 101),Z2815⟩,⟨⟨Z503,Z4000,Z503,Z503⟩,Z1210,Z2218,(R Z3259 u125 125)⟩,⟨⟨(R Z701 u94 94),(R Z4100 u62 62),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1502,Z2401,Z3443⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3792,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u114 Z903 114),Z1813,(R u114 Z2676 114)⟩,⟨⟨(R u7 Z342 7),Z3939,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1087,Z2025,Z2859⟩,⟨⟨Z546,Z4036,Z546,Z546⟩,(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z2245 u42 42),Z3293⟩,⟨⟨(R u71 Z746 71),Z4123,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1565,Z2456,Z3519⟩⟩,⟨⟨⟨Z155,Z3858,Z155,Z155⟩,Z940,Z1867,(R u101 Z2736 101)⟩,⟨⟨(R u1 Z398 1),Z3959,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1141 7),Z2059,Z2906⟩,⟨⟨Z595,Z4055,Z595,Z595⟩,(R Z1393 u89 89),(R u101 Z2311 101),Z3321⟩,⟨⟨Z774,Z4158,Z774,Z774⟩,Z1592,Z2487,Z3610⟩⟩,⟨⟨⟨Z247,Z3895,Z247,Z247⟩,Z981,(R u101 Z1898 101),(R u114 Z2790 114)⟩,⟨⟨(R u106 Z473 106),Z3979,(R u106 Z473 106),(R u106 Z473 106)⟩,Z1183,(R u106 Z2156 106),(R Z3050 u124 124)⟩,⟨⟨Z641,(R Z4077 u62 62),Z641,Z641⟩,Z1426,(R u106 Z2368 106),Z3373⟩,⟨Z802,Z1639,(R (R u114 Z2591 114) u122 122),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3742,(R u65 Z26 65),(R u65 Z26 65)⟩,Z864,(R u114 Z1750 114),(R u60 Z2652 60)⟩,⟨⟨(R u71 Z327 71),Z3920,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1051,Z1958,Z2830⟩,⟨⟨Z520,Z4004,Z520,Z520⟩,Z1222,Z2222,Z3264⟩,⟨⟨(R u7 Z713 7),Z4104,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1523 u26 26) u62 62),Z2411,Z3458⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u90 Z907 90),Z1824,(R u114 Z2685 114)⟩,⟨⟨(R u71 Z362 71),Z3944,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1101,Z2030,Z2871⟩,⟨⟨Z557,Z4040,Z557,Z557⟩,(R (R Z1364 u25 25) u59 59),Z2254,Z3300⟩,⟨⟨Z758,(R Z4129 u62 62),Z758,Z758⟩,Z1571,Z2461,Z3550⟩⟩,⟨⟨⟨Z159,Z3863,Z159,Z159⟩,Z952,(R u37 Z1875 37),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z424 65),Z3964,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1151,(R u121 (R u106 Z2096 106) 121),Z2910⟩,⟨⟨Z599,Z4061,Z599,Z599⟩,(R u60 Z1401 60),(R Z2325 u125 125),Z3328⟩,⟨⟨Z778,Z4164,Z778,Z778⟩,Z1603,(R u121 Z2525 121),Z3616⟩⟩,⟨⟨⟨Z264,Z3899,Z264,Z264⟩,Z995,(R u37 Z1906 37),Z2794⟩,⟨⟨(R u90 Z480 90),Z3984,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1189,(R (R u106 Z2166 106) u122 122),(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z652,Z4082,Z652,Z652⟩,(R u90 Z1434 90),(R u106 Z2372 106),Z3386⟩,⟨Z806,(R Z1653 u94 94),Z2601,Z3658⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3758,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z891,(R u114 (R u106 Z1755 106) 114),(R u60 Z2656 60)⟩,⟨⟨(R u71 Z332 71),Z3926,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1060,(R u37 (R u7 Z1974 7) 37),Z2837⟩,⟨⟨Z529,Z4009,Z529,Z529⟩,Z1228,Z2230,Z3272⟩,⟨⟨(R u7 Z725 7),Z4110,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1556,Z2420,Z3477⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z917,Z1839,(R Z2698 u124 124)⟩,⟨⟨(R u71 Z367 71),Z3948,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1121,Z2035,Z2881⟩,⟨⟨Z571,Z4046,Z571,Z571⟩,Z1373,(R u106 Z2264 106),Z3310⟩,⟨⟨Z764,Z4142,Z764,Z764⟩,Z1581,Z2467,Z3577⟩⟩,⟨⟨⟨Z182,Z3875,Z182,Z182⟩,Z966,(R u37 Z1885 37),(R (R Z2775 u50 50) u62 62)⟩,⟨⟨Z441,Z3968,Z441,Z441⟩,(R u71 Z1165 71),(R u121 Z2109 121),(R u121 Z2942 121)⟩,⟨⟨(R Z621 u5 5),Z4066,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1411,(R (R Z2354 u42 42) u62 62),Z3334⟩,⟨Z790,Z1615,(R u114 Z2574 114),Z3620⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3905,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1014,(R u37 Z1911 37),Z2799⟩,⟨⟨(R u106 Z484 106),Z3988,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1195,Z2170,Z3211⟩,⟨⟨Z664,Z4088,Z664,Z664⟩,(R (R Z1469 u25 25) u61 61),Z2379,Z3412⟩,⟨Z811,Z1657,(R (R Z2618 u49 49) u59 59),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u114 Z897 114),Z1787,Z2666⟩,⟨⟨(R u7 Z338 7),(R Z3935 u62 62),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1073 u69 69),(R u101 (R u71 Z2000 71) 101),Z2850⟩,⟨⟨Z540,(R Z4015 u62 62),Z540,Z540⟩,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R u60 Z2240 60),(R u60 Z3282 60)⟩,⟨⟨(R u71 Z739 71),Z4117,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1560,Z2435,Z3510⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3829,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z924,Z1845,(R u37 Z2716 37)⟩,⟨⟨Z386,Z3953,Z386,Z386⟩,(R Z1128 u94 94),Z2055,Z2886⟩,⟨⟨Z587,Z4051,Z587,Z587⟩,(R Z1388 u89 89),(R u37 Z2291 37),(R Z3316 u124 124)⟩,⟨⟨Z770,Z4148,Z770,Z770⟩,Z1585,Z2483,Z3591⟩⟩,⟨⟨⟨Z188,Z3883,Z188,Z188⟩,Z974,(R u101 Z1891 101),Z2783⟩,⟨⟨(R (R Z465 u26 26) u42 42),Z3973,(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,(R u71 Z1172 71),(R u106 Z2148 106),(R u121 Z3038 121)⟩,⟨⟨Z631,Z4071,Z631,Z631⟩,(R u90 Z1421 90),(R u106 Z2362 106),Z3341⟩,⟨Z797,Z1629,(R u114 Z2583 114),Z3642⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3909,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1021,(R u101 Z1933 101),Z2808⟩,⟨⟨Z496,Z3994,Z496,Z496⟩,Z1199,(R (R Z2193 u41 41) u59 59),(R Z3236 u59 59)⟩,⟨⟨Z676,Z4094,Z676,Z676⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2388,Z3432⟩,⟨(R (R Z833 u25 25) u49 49),(R u101 (R u65 Z1692 65) 101),Z2638,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471845 ok2471845)
