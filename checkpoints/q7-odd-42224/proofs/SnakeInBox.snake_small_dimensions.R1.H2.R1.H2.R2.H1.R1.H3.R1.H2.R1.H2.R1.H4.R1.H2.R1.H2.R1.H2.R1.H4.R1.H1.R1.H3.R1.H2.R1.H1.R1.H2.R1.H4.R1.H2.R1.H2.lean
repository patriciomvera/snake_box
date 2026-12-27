import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1548349) (lf 1007699) (lf 9518817198302440767492)) (node (lf 47830836387863) (lf 125358017413317) (lf 3522869) (lf 47830836387863)) (node (lf 10805829789) (lf 122060287959190) (lf 15301640199) (lf 10805829789)) (node (lf 129205167055019) (lf 1013431976446263456) (lf 138550545711156) (lf 129205167055019))) (node (node (lf 92919001391241) (lf 139100906021037) (lf 139104060407996) (lf 92919001391241)) (node (lf 7969822190145161576596) (lf 972891882211803272) (lf 3342667) (lf 7969822190145161576596)) (node (lf 11208532131) (lf 14967070875) (lf 116558433779736) (lf 11208532131)) (node (lf 16040452267) (lf 130857387475110) (lf 126456320278586) (lf 16040452267))) (node (node (lf 1433745) (lf 69823216705567) (lf 3285391) (lf 1433745)) (node (lf 85837127663781805736230924) (lf 14832738445) (lf 3342703) (lf 85837127663781805736230924)) (node (lf 1026919682631073957) (lf 139103053717709) (lf 98967321215016) (lf 1026919682631073957)) (node (lf 1387141674136010772) (lf 15906726117) (lf 15301640271) (lf 1387141674136010772))) (node (node (lf 29139004497941) (lf 12819341497) (lf 3326231) (lf 29139004497941)) (node (lf 2080595991) (lf 6107603027) (lf 10201653272) (lf 2080595991)) (node (lf 1384489) (lf 140202699612375) (lf 109962706092076) (lf 1384489)) (node (lf 104465886920854) (lf 13503516619794991923246) (lf 126458870415456) (lf 104465886920854)))) (node (node (node (lf 4630585349) (lf 68723570860077) (lf 8523849851) (lf 4630585349)) (node (lf 100615985504407) (lf 98531217785703672605851654) (lf 3506487) (lf 100615985504407)) (node (lf 10805813401) (lf 119311441764553) (lf 16912449543) (lf 10805813401)) (node (lf 1417261) (lf 1876131) (lf 116560447045686) (lf 1417261))) (node (node (lf 1155085) (lf 16980091061) (lf 14093884496544365527102) (lf 1155085)) (node (lf 32437539397651) (lf 1925325) (lf 3490133) (lf 32437539397651)) (node (lf 1351717) (lf 68725718556701) (lf 138548666662936) (lf 1351717)) (node (lf 1071961176664260774) (lf 843817) (lf 15301640259) (lf 1071961176664260774))) (node (node (lf 927837191354318982) (lf 12819325103) (lf 3514795) (lf 927837191354318982)) (node (lf 121508719730843) (lf 909391) (lf 3539315) (lf 121508719730843)) (node (lf 56628540203047) (lf 8265136760400524181660) (lf 109962437656616) (lf 56628540203047)) (node (lf 103366442524820) (lf 139104127639725) (lf 17047347326) (lf 103366442524820))) (node (node (lf 46732801122309) (lf 12752224440) (lf 3522841) (lf 46732801122309)) (node (lf 14966595743) (lf 1531270608053633044) (lf 11543830572) (lf 14966595743)) (node (lf 101166412513444) (lf 1843297) (lf 123156845821996) (lf 101166412513444)) (node (lf 101717107875993) (lf 17114718439) (lf 138553766936676) (lf 101717107875993)))) (node (node (node (lf 319495) (lf 68723570810909) (lf 8255135803) (lf 319495)) (node (lf 1261025489527685140) (lf 1035945575865442438) (lf 3277119) (lf 1261025489527685140)) (node (lf 10805780625) (lf 123709622493385) (lf 85772107743256) (lf 10805780625)) (node (lf 90673421238059478307602444) (lf 128658297356450) (lf 138550679928886) (lf 90673421238059478307602444))) (node (node (lf 95118293082253) (lf 139100905971885) (lf 17114579134) (lf 95118293082253)) (node (lf 102815008792731) (lf 128657491869900) (lf 3490135) (lf 102815008792731)) (node (lf 99517145063587) (lf 139103053766869) (lf 109961632350236) (lf 99517145063587)) (node (lf 3959873587) (lf 16040960235) (lf 123158724870216) (lf 3959873587))) (node (node (lf 10805715081) (lf 12819292319) (lf 3162383) (lf 10805715081)) (node (lf 121508719730837) (lf 1958095) (lf 3219847) (lf 121508719730837)) (node (lf 100617059377319) (lf 1826911) (lf 123156577386536) (lf 100617059377319)) (node (lf 34638307581975) (lf 16980484301) (lf 138552693194836) (lf 34638307581975))) (node (node (lf 98966516727957) (lf 565315) (lf 3227943) (lf 98966516727957)) (node (lf 12819095703) (lf 120960776315028) (lf 13422878792) (lf 12819095703)) (node (lf 1400875) (lf 123710025179297) (lf 139649520484396) (lf 1400875)) (node (lf 833265998702641304) (lf 140203773485231) (lf 139654889193596) (lf 833265998702641304)))) (node (node (node (lf 1368199) (lf 12685107357) (lf 139104127525053) (lf 1368199)) (node (lf 101715631349911) (lf 972891882211819716) (lf 3342663) (lf 101715631349911)) (node (lf 8264866511433774596240) (lf 1794139) (lf 100065759117336) (lf 8264866511433774596240)) (node (lf 1062952877763674252) (lf 130307497435301) (lf 116560715481146) (lf 1062952877763674252))) (node (node (lf 112161730035853) (lf 34638576148527) (lf 1024097) (lf 112161730035853)) (node (lf 119857371906203) (lf 15906513101) (lf 3514795) (lf 119857371906203)) (node (lf 99517413531813) (lf 123709890928797) (lf 126454307012636) (lf 99517413531813)) (node (lf 1387141674136125476) (lf 1941613) (lf 139651399532616) (lf 1387141674136125476))) (node (node (lf 1812127763) (lf 105015911309487) (lf 3293455) (lf 1812127763)) (node (lf 8117414157133615939732) (lf 14027399313) (lf 3441021) (lf 8117414157133615939732)) (node (lf 127005875298467) (lf 123710025195679) (lf 139649252048936) (lf 127005875298467)) (node (lf 855785096552431766) (lf 139104127590573) (lf 126458199326806) (lf 855785096552431766))) (node (node (lf 1237015) (lf 55531042054213) (lf 3391797) (lf 1237015)) (node (lf 18144022470681) (lf 1540282755446358038) (lf 14228185172) (lf 18144022470681)) (node (lf 102816082665643) (lf 123709622460577) (lf 116560312827956) (lf 102816082665643)) (node (lf 104466222637226) (lf 1949932) (lf 104466222637226) (lf 104466222637226))))) (node (node (node (node (lf 1335431) (lf 33539064504365) (lf 1007667) (lf 1335431)) (node (lf 47832447000599) (lf 125358554316997) (lf 3359031) (lf 47832447000599)) (node (lf 10805829785) (lf 118761685827734) (lf 15301927012) (lf 10805829785)) (node (lf 1053937981860438178) (lf 1013430876934635680) (lf 139650057355316) (lf 1053937981860438178))) (node (node (lf 110511187435657) (lf 139100906021021) (lf 139104060407996) (lf 110511187435657)) (node (lf 7969822190145161560200) (lf 12175328519692063703106) (lf 3375445) (lf 7969822190145161560200)) (node (lf 11476967587) (lf 122060556427418) (lf 123155503644696) (lf 11476967587)) (node (lf 12819226791) (lf 843877) (lf 138550948364346) (lf 12819226791))) (node (node (lf 1302663) (lf 69823216672815) (lf 3326211) (lf 1302663)) (node (lf 121506840682651) (lf 15906480269) (lf 3482023) (lf 121506840682651)) (node (lf 1368103) (lf 139103053717661) (lf 100066832859176) (lf 1368103)) (node (lf 103916265447573) (lf 16980484331) (lf 15302516836) (lf 103916265447573))) (node (node (lf 46731190542357) (lf 12819341473) (lf 3375385) (lf 46731190542357)) (node (lf 4228112407) (lf 5704933395) (lf 10470088732) (lf 4228112407)) (node (lf 22542605918217) (lf 140202699612319) (lf 13892943916) (lf 22542605918217)) (node (lf 12416639157) (lf 16040943847) (lf 138553498501216) (lf 12416639157)))) (node (node (node (lf 1105927) (lf 68723570860061) (lf 8389615675) (lf 1105927)) (node (lf 819742003801809030) (lf 127008023060679) (lf 3522871) (lf 819742003801809030)) (node (lf 123705863938201) (lf 123709622509769) (lf 16912539772) (lf 123705863938201)) (node (lf 59926403964965) (lf 1925351) (lf 123157516910646) (lf 59926403964965))) (node (node (lf 24740957921293) (lf 12684992669) (lf 140203773386943) (lf 24740957921293)) (node (lf 50031738724379) (lf 1794255) (lf 3539285) (lf 50031738724379)) (node (lf 29140078370853) (lf 123709890978005) (lf 139648178307096) (lf 29140078370853)) (node (lf 26941055115281) (lf 827465) (lf 17046683715) (lf 26941055115281))) (node (node (lf 1187857) (lf 12819325087) (lf 3547567) (lf 1187857)) (node (lf 103914654638229) (lf 1712335) (lf 3252619) (lf 103914654638229)) (node (lf 88859811084653856798556166) (lf 9298167940976811344028) (lf 13892911144) (lf 88859811084653856798556166)) (node (lf 101167217803412) (lf 16980484325) (lf 117661971955796) (lf 101167217803412))) (node (node (lf 117108525703317) (lf 12752224416) (lf 3195163) (lf 117108525703317)) (node (lf 10671579287) (lf 1531274456545656852) (lf 12080701492) (lf 10671579287)) (node (lf 92919873962120) (lf 53332690051105) (lf 125355869110316) (lf 92919873962120)) (node (lf 12416622761) (lf 16040911023) (lf 139653278580836) (lf 12416622761)))) (node (node (node (lf 581639) (lf 68723570745373) (lf 2072701) (lf 581639)) (node (lf 1261021641035644936) (lf 1646665) (lf 3350935) (lf 1261021641035644936)) (node (lf 123705863905425) (lf 123709622493337) (lf 92369177608216) (lf 123705863905425)) (node (lf 130304812884109) (lf 1876069) (lf 139650191573046) (lf 130304812884109))) (node (node (lf 112711552868493) (lf 139100905906333) (lf 140203706269886) (lf 112711552868493)) (node (lf 120409073885339) (lf 6241755205) (lf 3539287) (lf 120409073885339)) (node (lf 125905424130211) (lf 139103053766813) (lf 13892812828) (lf 125905424130211)) (node (lf 3691405347) (lf 1941739) (lf 125357748158536) (lf 3691405347))) (node (node (lf 14026940553) (lf 17114325175) (lf 3211535) (lf 14026940553)) (node (lf 121508719730829) (lf 15101206733) (lf 3375485) (lf 121508719730829)) (node (lf 127005338443943) (lf 105784551419033653416149022) (lf 125355600674856) (lf 127005338443943)) (node (lf 1396149973036711974) (lf 16980484269) (lf 139652204838996) (lf 1396149973036711974))) (node (node (lf 116558702772373) (lf 581699) (lf 3309863) (lf 116558702772373)) (node (lf 14966579351) (lf 1761367) (lf 1105999) (lf 14966579351)) (node (lf 32438747504683) (lf 123710025113761) (lf 100067638165556) (lf 32438747504683)) (node (lf 94905178124558541550665770) (lf 9372022478413690945710) (lf 94905178124558541550665770) (lf 94905178124558541550665770)))) (node (node (node (lf 1630343) (lf 16980091067) (lf 16980476124) (lf 1630343)) (node (lf 119307817394313) (lf 936859236700815496) (lf 3195211) (lf 119307817394313)) (node (lf 1335331) (lf 6107586587) (lf 102264782405656) (lf 1335331)) (node (lf 1062952877763625100) (lf 129757741613220) (lf 117660227125306) (lf 1062952877763625100))) (node (node (lf 9961593105864873607174) (lf 34638576148511) (lf 3195139) (lf 9961593105864873607174)) (node (lf 119859250970779) (lf 14832738501) (lf 3457381) (lf 119859250970779)) (node (lf 125905692598437) (lf 139103322218701) (lf 138548935098396) (lf 125905692598437)) (node (lf 1387141674136125460) (lf 68726792478765) (lf 14228774996) (lf 1387141674136125460))) (node (node (lf 82814444134824463330082835) (lf 140200551833775) (lf 3326223) (lf 82814444134824463330082835)) (node (lf 8117414157133615939724) (lf 15101206673) (lf 3539325) (lf 8117414157133615939724)) (node (lf 127005875364007) (lf 140202833862871) (lf 98967589650476) (lf 127005875364007)) (node (lf 104465954168998) (lf 139104127393965) (lf 138552827412566) (lf 104465954168998))) (node (node (lf 17044108140563) (lf 55531042021381) (lf 3424565) (lf 17044108140563)) (node (lf 18143888220177) (lf 1540278906820018198) (lf 14362402902) (lf 18143888220177)) (node (lf 102815948431523) (lf 1013431976714764496) (lf 117659824472116) (lf 102815948431523)) (node (lf 104466222637210) (lf 15973843152) (lf 104466222637210) (lf 104466222637210))))) (node (node (node (node (lf 1327238) (lf 33539064504349) (lf 679987) (lf 1327238)) (node (lf 84023517438318590189256710) (lf 1630279) (lf 3408183) (lf 84023517438318590189256710)) (node (lf 123705863954585) (lf 122060220711062) (lf 15435874311) (lf 123705863954585)) (node (lf 1053944578930204834) (lf 1892581) (lf 102266795671606) (lf 1053944578930204834))) (node (node (lf 110512261177481) (lf 12685058221) (lf 2089087) (lf 110512261177481)) (node (lf 1269787) (lf 1695949) (lf 3391829) (lf 1269787)) (node (lf 1351843) (lf 1810525) (lf 125354526933016) (lf 1351843)) (node (lf 16040452263) (lf 6913040425) (lf 139650460008506) (lf 16040452263))) (node (node (lf 1433735) (lf 11732696719070832476190) (lf 3350935) (lf 1433735)) (node (lf 121506572230805) (lf 647239) (lf 3359091) (lf 121506572230805)) (node (lf 56628540153895) (lf 139103053652125) (lf 102265856147496) (lf 56628540153895)) (node (lf 103915996881045) (lf 15906726061) (lf 15435874383) (lf 103915996881045))) (node (node (lf 46732801155093) (lf 12819308705) (lf 3408153) (lf 46732801155093)) (node (lf 10805829783) (lf 1744981) (lf 11274616839) (lf 10805829783)) (node (lf 2751782921) (lf 140202699579551) (lf 116559775957036) (lf 2751782921)) (node (lf 12416639145) (lf 17114718443) (lf 139653010145376) (lf 12416639145)))) (node (node (node (lf 73735) (lf 33538661785629) (lf 8523833403) (lf 73735)) (node (lf 963857191877664902) (lf 963883583378350214) (lf 3359035) (lf 963857191877664902)) (node (lf 10805813393) (lf 123709622509721) (lf 17046683655) (lf 10805813393)) (node (lf 90673421238059478307651620) (lf 1892515) (lf 125356540198966) (lf 90673421238059478307651620))) (node (node (lf 24740957888517) (lf 16980091053) (lf 17114710238) (lf 24740957888517)) (node (lf 10404368998033204142098) (lf 1925327) (lf 3359063) (lf 10404368998033204142098)) (node (lf 55528894308389) (lf 139103322218715) (lf 94568469331996) (lf 55528894308389)) (node (lf 3691421747) (lf 827433) (lf 116561655005256) (lf 3691421747))) (node (node (lf 1140957193) (lf 17114325179) (lf 3178761) (lf 1140957193)) (node (lf 121506840682645) (lf 1695943) (lf 3449251) (lf 121506840682645)) (node (lf 100616656707747) (lf 9298154428528259072156) (lf 116559507521576) (lf 100616656707747)) (node (lf 103366241058964) (lf 15906676941) (lf 125358553464916) (lf 103366241058964))) (node (node (lf 117110136316053) (lf 12752191648) (lf 3490077) (lf 117110136316053)) (node (lf 12819095707) (lf 120960776315076) (lf 12214919222) (lf 12819095707)) (node (lf 101166412513416) (lf 123710025212113) (lf 126455380754476) (lf 101166412513416)) (node (lf 12416622745) (lf 17114718383) (lf 138553901154406) (lf 12416622745)))) (node (node (node (lf 1122439) (lf 12685107381) (lf 8389615677) (lf 1122439)) (node (lf 1261025489527668744) (lf 4899528773) (lf 3547567) (lf 1261025489527668744)) (node (lf 15100813465) (lf 123709622395033) (lf 94568200896536) (lf 15100813465)) (node (lf 846771849111306380) (lf 7315693637) (lf 109963645616186) (lf 846771849111306380))) (node (node (lf 112711552966797) (lf 9298010295745849426076) (lf 1040509) (lf 112711552966797)) (node (lf 120409073901723) (lf 14027432133) (lf 3277151) (lf 120409073901723)) (node (lf 99517413499043) (lf 123709890928845) (lf 117658213859356) (lf 99517413499043)) (node (lf 3691405331) (lf 15906726059) (lf 126457259802696) (lf 3691405331))) (node (node (lf 14027071633) (lf 17114325167) (lf 3244303) (lf 14027071633)) (node (lf 6936696433977169445004) (lf 15101206729) (lf 3391869) (lf 6936696433977169445004)) (node (lf 127005875314855) (lf 123710025195735) (lf 126455112319016) (lf 127005875314855)) (node (lf 1396149973036711958) (lf 15906480301) (lf 123159664394326) (lf 1396149973036711958))) (node (node (lf 116560313385109) (lf 680003) (lf 3457325) (lf 116560313385109)) (node (lf 8191210140627843104918) (lf 52232641470487) (lf 1695879) (lf 8191210140627843104918)) (node (lf 32438613270563) (lf 123709890961617) (lf 102266661453876) (lf 32438613270563)) (node (lf 94905178124558541550665754) (lf 16040960209) (lf 94905178124558541550665754) (lf 94905178124558541550665754)))) (node (node (node (lf 1122313) (lf 139100906021045) (lf 16980476092) (lf 1122313)) (node (lf 119309428007049) (lf 972888033719779464) (lf 3244363) (lf 119309428007049)) (node (lf 2617548835) (lf 14967087323) (lf 109961363914776) (lf 2617548835)) (node (lf 1433647) (lf 1892455) (lf 123157785346106) (lf 1433647))) (node (node (lf 1187975) (lf 69823216705591) (lf 3227907) (lf 1187975)) (node (lf 1286173) (lf 15906480325) (lf 3211631) (lf 1286173)) (node (lf 125906229469349) (lf 123709890863261) (lf 139648446742556) (lf 125906229469349)) (node (lf 1387137825643986964) (lf 68726792429613) (lf 15033172047) (lf 1387137825643986964))) (node (node (lf 1220629) (lf 140200551833759) (lf 3490067) (lf 1220629)) (node (lf 8117414157133615890572) (lf 8265082710607389065360) (lf 3359103) (lf 8117414157133615890572)) (node (lf 6715398561535624495238) (lf 123710025162911) (lf 100067101294636) (lf 6715398561535624495238)) (node (lf 104465954168982) (lf 9298226494919463764140) (lf 139652339056726) (lf 104465954168982))) (node (node (lf 47830433718291) (lf 117111747322053) (lf 3473717) (lf 47830433718291)) (node (lf 53328528777241) (lf 1540282755446259734) (lf 15033171975) (lf 53328528777241)) (node (lf 129205167038635) (lf 1013431976714764448) (lf 125356405981236) (lf 129205167038635)) (node (lf 103366643761306) (lf 1949904) (lf 103366643761306) (lf 103366643761306))))) (node (node (node (node (lf 2483101701) (lf 68723570860085) (lf 203417839091762) (lf 2483101701)) (node (lf 84023517546408279781031942) (lf 56630687899719) (lf 3424567) (lf 84023517546408279781031942)) (node (lf 15100813471) (lf 123709622509781) (lf 15436144742) (lf 15100813471)) (node (lf 1053944579064422562) (lf 1925349) (lf 109963377180726) (lf 1053944579064422562))) (node (node (lf 110512261243017) (lf 12685058205) (lf 8523604031) (lf 110512261243017)) (node (lf 32437673631771) (lf 1794253) (lf 3424597) (lf 32437673631771)) (node (lf 1368227) (lf 53332555767837) (lf 126454038577176) (lf 1368227)) (node (lf 16040583343) (lf 843849) (lf 15033172035) (lf 16040583343))) (node (node (lf 1433759) (lf 12819325111) (lf 3449251) (lf 1433759)) (node (lf 121506572230797) (lf 778319) (lf 3424627) (lf 121506572230797)) (node (lf 30239724199971) (lf 9298167940976811344076) (lf 11274838056) (lf 30239724199971)) (node (lf 103366442524836) (lf 139104127639781) (lf 16913129596) (lf 103366442524836))) (node (node (lf 46732801187861) (lf 12685090977) (lf 3490073) (lf 46732801187861)) (node (lf 12819112095) (lf 1531274456545771540) (lf 11275395112) (lf 12819112095)) (node (lf 828755251310133384) (lf 9371950412022486253726) (lf 117659287601196) (lf 828755251310133384)) (node (lf 12416639129) (lf 16040943791) (lf 126459138850916) (lf 12416639129)))) (node (node (node (lf 188423) (lf 68723570810925) (lf 8255266875) (lf 188423)) (node (lf 1253401) (lf 1035941177416278150) (lf 3440955) (lf 1253401)) (node (lf 15100813469) (lf 119311441666201) (lf 17046757502) (lf 15100813469)) (node (lf 90673421238057828838834188) (lf 1925283) (lf 126456051843126) (lf 90673421238057828838834188))) (node (node (lf 42334217805837) (lf 16980091037) (lf 17114710206) (lf 42334217805837)) (node (lf 10404369013426501148690) (lf 1925339) (lf 3408215) (lf 10404369013426501148690)) (node (lf 55528894341157) (lf 123709890977949) (lf 102265050841116) (lf 55528894341157)) (node (lf 3959857203) (lf 598057) (lf 117661166649416) (lf 3959857203))) (node (node (lf 2214731785) (lf 12819292335) (lf 3211529) (lf 2214731785)) (node (lf 121506572181645) (lf 1827023) (lf 3187075) (lf 121506572181645)) (node (lf 127004935774371) (lf 9298167940976408625308) (lf 117659019165736) (lf 127004935774371)) (node (lf 1499191) (lf 15906676909) (lf 126458065109076) (lf 1499191))) (node (node (lf 117110136348821) (lf 12617973920) (lf 3178785) (lf 117110136348821)) (node (lf 14966579355) (lf 990910679573102740) (lf 12483354682) (lf 14966579355)) (node (lf 101166412497032) (lf 123710025212065) (lf 138550008840236) (lf 101166412497032)) (node (lf 12416524441) (lf 140203773485287) (lf 139653412798566) (lf 12416524441)))) (node (node (node (lf 1237127) (lf 12685107373) (lf 14020088513050138345532) (lf 1237127)) (node (lf 88520954929289) (lf 4899512329) (lf 3227975) (lf 88520954929289)) (node (lf 15100813457) (lf 977398781112287384) (lf 98966247473176) (lf 15100813457)) (node (lf 1062952877763674276) (lf 1603340847750348836) (lf 13893058618) (lf 1062952877763674276))) (node (node (lf 112161729937549) (lf 1564735) (lf 1040481) (lf 112161729937549)) (node (lf 102265185861787) (lf 14832771277) (lf 3318163) (lf 102265185861787)) (node (lf 125906229436579) (lf 139103322218709) (lf 125354795368476) (lf 125906229436579)) (node (lf 1482805) (lf 16040943787) (lf 138551887888456) (lf 1482805))) (node (node (lf 936836693155217544) (lf 17114325151) (lf 3260687) (lf 936836693155217544)) (node (lf 8117288054694580748428) (lf 123709085524113) (lf 3416479) (lf 8117288054694580748428)) (node (lf 100617059360931) (lf 140202833862875) (lf 138549740404776) (lf 100617059360931)) (node (lf 1396146124410372118) (lf 139104127590605) (lf 125358687682646) (lf 1396146124410372118))) (node (node (lf 116560313417877) (lf 1613893) (lf 3375413) (lf 116560313417877)) (node (lf 1318945) (lf 1540282755446358086) (lf 14227767303) (lf 1318945)) (node (lf 58827831877675) (lf 123709890896033) (lf 109963242962996) (lf 58827831877675)) (node (lf 855787295844155546) (lf 15973843152) (lf 855787295844155546) (lf 855787295844155546)))) (node (node (node (lf 79791760605864921497911300) (lf 103916399599773) (lf 16980345020) (lf 79791760605864921497911300)) (node (lf 6789122479188201341064) (lf 972891882211819656) (lf 3260747) (lf 6789122479188201341064)) (node (lf 2886000675) (lf 14832853147) (lf 13892780056) (lf 2886000675)) (node (lf 4228243495) (lf 6912794663) (lf 125356808634426) (lf 4228243495))) (node (node (lf 1302673) (lf 69823216705583) (lf 3252619) (lf 1302673)) (node (lf 85837127663781805736280084) (lf 15906611405) (lf 3285391) (lf 85837127663781805736280084)) (node (lf 1026919682631049378) (lf 139103322218653) (lf 94569274638376) (lf 1026919682631049378)) (node (lf 11363464594523139899412) (lf 68726792233005) (lf 15034081376) (lf 11363464594523139899412))) (node (node (lf 29138736029715) (lf 9371806279240076607646) (lf 3162391) (lf 29138736029715)) (node (lf 4228128799) (lf 5839167571) (lf 3383707) (lf 4228128799)) (node (lf 8486322024707295297670) (lf 140202833862815) (lf 102266124582956) (lf 8486322024707295297670)) (node (lf 101167352037526) (lf 1957999) (lf 125359358771296) (lf 101167352037526))) (node (node (lf 30238650343447) (lf 125908377215173) (lf 3506485) (lf 30238650343447)) (node (lf 10625756950164884652048) (lf 122060287959238) (lf 15033491552) (lf 10625756950164884652048)) (node (lf 102816082649251) (lf 1013431976714698912) (lf 126455917625396) (lf 102816082649251)) (node (lf 104466155389082) (lf 1933520) (lf 104466155389082) (lf 104466155389082))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x147c18e83ff07fa0afc1f282b0897f104c0db82cb05b60ddc1b6809f09c212863448430813f07bc136826f049a095412b82350092034404f448385521802044c4390111116e0f7826f01a2116c04fc017002a027a22dc2fb03de09b41298255070a17fa17dc2d105960ff20c5c24d04d9032616f82fa8113014c29180890aa204ac37681e70b1612fc23d84cd09b20c940c5841305ca0d2c084820f08b60ef406485de88b7105c205859d028b086413540c98112154437681e70b1606b409584bf08ee137c24186bd028a075c07183250316104c172834b021216fc27f85bd0b4e13f41dc83bf0776032413582190b3a08e407a804b0076116c24984a105460c6437540f580920fb41fc40c9835a05140eb807905ca0d2c08486e701ea032413546e785ca0c743754145828a1b9a376c325011215440c586ec8d7b1af4373c3850bc1062e1078237049a094c2ce858b0362102c311847708f6137c266848309b21af420b85e1077a1b9a044c41305ca0d2c08485bf09fe083c19281ef0112162c0d686ef046e093412a82570b3a0124205802104de034404f807903aa121c24184cd09be123c26c847703e6105c0c584be8ddf07bc376c41305ca0d2c1a7c10904d90d2e1a782a7069502260f782530922076c0a8804901120772373c3850bbd014e04780650dce0c941078439086a17942ea81bb0382066c2018405035a04a4095859d094e162c2a8824707720794134843100a60774136821901e604622eac325086a17942df84ff05ca104c23d847f099a12e426c84a905ce100416f84170baa0ee437683ff086210b412a825707d201242f082d9074e16c2376c3610dd7182c1a346e780ca083c19286e508f611fc26684b909b212a4173840105be105c21a83b9077a1ba4371c6e7064a019423f84b909520b9c16f85dd08f2135c17584650dc616e414b809300f20ffc1ba83008dc70b5437146e98dce1ba2371c30b0dc51ba637483ff05960b541ba830105fe005c355828e8dd3175c1ff82d50b5e0e9c1c285d88dcf0db41ff46e5841e0c940dd81c10336100c20281ad0256129c1dc843507fe0b2c16d837706da1b9428785a50b26156433781e504d91b96216843107da093412b84ef00911b8e1c080f700ca11e423f84d70972119425486cd05d6007413b82a08dc300940b6466d83ca19b236fc40b082e0ee41ff46dd837618c417346db89420a8a36cc0950c6606ea36bc1ad03ad1b562ac86d3875a0ea42f586d1870a17ba367c20503751b360328094853b009c14e46cb88020b9a25fc1ad097d066e103819a8d93101417344a7882e129c173446981060752225c44b08d1114e229803a8d8f18cc04a46c580da0722361c23704d903be07780ba8d8305540ed449d893a0a8a1b5c36b0121127e0338327093d09e613c8662893f09e4175416780ca0ba204bc09702cd05360a681da88830a8c220849e88cf12e423346bf88721792311c203035e188a35ec14503a51aee03281c0895b137c25644bf841e06e205cc31f0171124608881ef04d9115e22b84bf09211ae61f483fc8d53012401286a88d6f0f9435946b5820e045c33e46b387860fda357c4e30d5e138c358c38d00091abe29c83a3087e14da356c35b0d570fa421646a98072015a353c3d105611a9616d838081db03b405b46a385be0be2350c40d03e51a7e1f683fc8d3b06940b644a789b21334253469b847a075234cc11504dd02c60bc80b08d2f043c136446d847a07d20fbc1f7020205e40244449889211b234ac35b086102c605880488d2705ec0fe466f849219ba348c223083d1a3e19f841e86870d0c346c22f083d1a2e16a831507051a2612a825700911a1e0b6812102dd1a1631882e88d070e3c1584681845a107a33fc3d307fd181e20d83870c0d0af615e82bb083519f61f680488cf70f2c20d467987d210ba33bc0e9086119d618e841a8ce706b40de467184a610ba337c24b009119b60a8824f03b1130e03b809e88eb130c23a466b82de05b4090813e8cd304c40e346678452071a332c24d0861198e16f82e88cc30f3c32e465f87a6107232ec2d507fd196e1088329082d196619382ea8caf0a0c32ac2bd07fd11ae268846a87b30f6420e465389d20012328c2d5053d193e16a83828c9b13bc002464b822a154222fc4cf08bd192607780b88c8f04940e3464586720bc2321c343083d19061e5841c8c7f08dc1a884308c7b08f42c3448b8896122a26ec4df09b903ae075808a8c770cf419782b08c73112c240463787ea0dfa31ac0930c6711e426b84648c63186423f462f875216d2316c2530bfd18ae16080388c5313142034627820609b2312c03b003e1144267844c888b00ec222845a8c4704ac0dc46218062015a30fc107022e012230ec3b9082d17fe0f78257009200842ff461b835e105c0dd844709b1186622484a8833706bc0dd41878336066409181868c2f0cac19a82b089ab135c26a461585b60dfa309c229083d184626f8482887f0e24002405382de014c1ff443d800210fc21e44bb88fa130c25d460f84021072306c1ad0375182e15b83fe8c13135c2524607865a0cec1584605866e106a301c22908391806157834c8bff05b40b7812102bd111e223847a8887000422284428bfb135c23c45fb845617e6087826a8bef0fb421745f582aa05b22f9c27f05d9) (q (ReplayFast.packedGroup 6 0x6620cbc017003207820b8c41305ca0a941a58325048e11bc1238253086a143c29585a5055a019416d819b08f6133426c86de8163104c17284fd03ce09b40db82e5082613f40f38171054a0d2c12982ad048a02c421a81938ab20ebc2dc4171802e005426140b188260b9427e82a509060d2c010824f04a6079c16d85f504de147c1f9819307f500c60448031016104b621a850e806317ec1db82070816043c115853104a608dc192826f03ce04b420b843507721724129850f045618ec01882ac825b081c20581af09a6136c26f8495091a12040f9819b037205c40328129025a0f3c0cb43b7848e08ac05e859709de105415683c5006300c416d83fb076e0662298c1e504dd13a601380a2899f0f94217412d8a2604b429240b1816202241158439086a133c12985e4899f104c17285bf04d6043408086bf072b17dc02440d1856e0afc1fd40b1887213fa044c053064a0344044855d0ac202c42968395030f15ac1c283a70ad902c605880530112158c31d80d109d210d42b883e5030e17fc219868909530b6c1fd41878ac20f0409dc3ab0ad5033621a8570811302c406882e5082610d404482a5019a161c2c984ed074e169c2c740cd830e11bc0d68325019a165429885b90816019c0dd847b08fe133425c84d90952105c1dc8067064a0e5417382df0dd1033619280cd0276138c1ca839b8a060e141d385068277104c17282a508de06b419284cf074e1abc1d783ab00ce169c0dd85550bce11fc09d839b097209dc25482ea8aa30e9c2d045378d12148e16d83fe899f0f3c1d383ab0b4e179a237c211040e14ba0c3c21708260b94152818709e216e43738486830f085c19280cd049a09ac1b78430819b14f41ca85eb074e1b42044c2fb030e022427880cd0b71061e2768593019b18ec29a85fb05b61a22044c0890a1e11bc31d40898456043c1378089030e07bc2fd80cd0c76133c34482db0a69133e0d6852b0b4a019410386e30375061e04485fb04560334267868904aa0b6c0188535030d133e1d785588113022416882cf0b9209342194089845618ec1e2808888df0f9429a836d085905f612681f8811318ec0be8089033103361e2863a8113087c04440b180a602c421c8568816303441728413087210d42d884ff0bca11bc29180650162167410385d5033502c61a5822b049a09ac08680cd016111be209834b045613f413781ef075e154222bc3e907f1114601d8451099e11ba1f7c24d0d29097e020803f04bd0aae1f7842e813f13bc04f859a854b0a94155834c848b0c5427e82d7004614dc18e838083ef15b41c2856a8187091422b803a81630d2c11585bf0162030c0fb4347821a162a058c62101620afc1a340b18b7e0d2c31083470582035405881988c430c7c0fd45bf854a0aac1a3458b85b2188229bc057058200c41a64487849a09aa20ac63b0a5d034602982e5082610e421a80d10aba164c2c580c705aa163435c83a30b1d034621a843900a60c940d680d10ae213a42b185690dce027c2b382df082a121c296441585aa0cbc2b186bc81a310d421c82e5082610541a584ff0b7e179411580d1056e0b641a38689063a09ac21981010cf9034621c80d10bbe10e421a85e507460ff41f485e0882b034421a82fb082a17ac3758435064a0cbc1ca853c8a2302f41a6441585aa14d406881ad064a105428185c30dce027c2eb82df0c7614dc243c21100ce1b7220ac2d50a6a0c941ca82fb082a18ec27144158dce0c941ca82d5013e121c20a80650dd60c741978381062a1442375c2d50d7914d61f283c507f5121e16a84870a690e5610880670729027e185809e872b06b40dd847b08fe133425c84d909520b9c1758401072a105a373c36f022e187c34483ed086513160f7826e882b0b7c0d682e7094612a426f84b9098a11fc0dd8415080d034621a843905ca104c063c3cf07fe0bec33082d9069613fc2f2868901ea08ac080826a8113031c0fe405380a60224068462b8b7a15241d583850aa5187616f82e6890f0cbc35e40d38a0e0012068c6e7041e062420981b7087210d42f285c90a1e14ac2dc8115075e15640f7826f04da034c2c981ad08261724287811503de09bc13680d301a208d433782db04a318ac28f40d18b260454136823704de1724192832f0432034435e85a506ea102c050807901e2075412f8487034e13341fc84d90c39034e08a8247049e094411a804901a60b6c28f46e7887210d42f285c90a56045418a82d507020c7435e46e5848e08d235ec3fd07fe0afc1d882b089fb042408a834a85770aec15b8298855b09441278048813f0d6c15683808113022404f805309f9180600c801b0741169e1f485a70d7117fe1b683fa828b09340a245a785b60db42d344fd8c0213f41f485ff0b7b16f4317c3af074e15522ffc3e505a204542ff46018a260ebc1d4851d0a4e0b5435c45ff85aa0c541c083ff063a0afc15845bd8c5e152227ec3fd05960b6c16a836d09fa169e344843289fb139c1d784f0897f0dbc136445b84a609b212dc25b04ba0122156c2d70941027e04480530312104c0db84bf09fa04540f7826d04de093411a833d01a6147c04f82d1055a0fec22d83dc8a3f008402b44fd831212fc10783250a3e13f4218824d0a36102c1ff83fd07720afc1f284170562136c19784950a22120403386e489fb) (ReplayFast.packedGroup 6 0xfe209bc1370399189e1f28432830309240c081f88c4b02cc0fd4621876a07e22fdc3cd07820aca2f2c35b061a0df22eac32700ce0b7c36e45bb8662106a007c20d001d130e0f281de80d301a4261425d83ca16ea0eec25d03b906d60d781b489030f4c24040ff87a603fa2b1c56305610a3e00d828e8513006c144434b88d2122c1a545c9863a09122e3c3c90839170e04182bc8b7f1724158423384660f242104123849207f409181828b7709a426582ac851b006c14641338266034a2d8c15104b2076a211c2230845169e1168268853b0fe41fe82b900aa0a722cec26f04d20954080459b85be0ca403184a681cb039404641cb80ba072a2ccc1310ca5165e12382688b1709542fb4569876203122a8c02502dd152e194861c8a6f019c0308520893f17ac2dc85d3093e160a299c533056113e61838337097913be188864e89c313840eb409f813e0e8c2d044a187a20ffa04fc09f0b3a10dc2d2859709de085c1d58594813f128404f80bd0b2e13bc1d583a30b2a168416a865d072a19fc1e883c307d60ac430f832d02ea0d64354409f813e168a250c3ad0a89027e108809e876f0f943384217842e19e2168c3b705a10406086810088e307ac0b44101820201221cac2d507f9085e35c82d90d1104261e1841c81eb0424262409f8872167421a85a5013e085c1dc859709de10c41af852301e90b0630f83ed07f60dcc21942178772165c2778536813f10d42d284390b3a165c277809f0b4219e434482db0d71027e1ce821709de165c21c859d086a169404f859906220b5416083830d3e187a160c4390b3a0b5404f859906560b2204fc4350b4a10e42ce8597013e0d5c16082d50d720ff41ff85a107ca0ac41e683a30b3d0b061af859505821ae42a842c18b2e13bc16d86890729027e21a85a5087216742cb84ef013e0b0416d84a0858310d42d286b9042d027e21a85a5087216742cb84ef05aa1ae41fe85a107ca0fb430f817507020c94018809f05820c542ba82df0a36018c30e84a70946100c30884ad08e213e41d481eb0a8911c612984710b0913f630a8325082d13e613686b5086513d6087826e89c7020c0d680650c6a11e2270c163012505761f4867907420e340d1815c89bf0e240af43db8d8e07020eec0e503b90c0e0ac81e081170c0c04582fe81e70f6c211408b81e6022a26bc2df05ed134619882f0846308c420e436b835a01941b58478899f0cc420f44cd857e107a265c10d04dd122630c84888993019423044c7825e0702246c2f9091a024215ec0fd01210a0615e82808987001c00484c286a711a41a9819889871a140de44c185aa0a8225ec28105d912e619a82d3070512de195835706f906d603086ce836706cc0da800087e30fc421744b1844a09ba1a9c353091112962f285b90bba127616a830b0705126e1c284518712034a11dc1b100fe08ea21ec3e5085910461c483f2881f089c112852c8803078c13742e98802103c208805b0db508ee11d81d48567171c15842758b760ac20c8c3cb032109c6169837e8323170c353418d879615f20bac2d506fd03fe1e5856a815306bc23c407b83c6071a039c0bd00e5016e17382b305d100be13a827105d100b622880fe8057152c158400f82561aec23e847508fe00ac0c8818d005e00b403281af02ea05cc0bb849d0db610f422282e3015201ec02d400d801e003404944978466107a24ac2330845124e03c809281e3076c0ef80f10119123625684628907018c19382e686cf0b441b3827286d7020c16f847708fe12b4233861903320dac173402b835600ac0c844818ac61a9a23dc201083d11e603281ba88e311a431f819888df0b6c1c14461835a11840dd85fd0909008e01182d900ad11860d681d483a706b40e9445d84aa18b204fc597013d116627f800488ab1384002443b89f2001220ac4e30009101e281800487e7143c00243e189ce0012166c4f505610a462798004851f0b34148428d859a0a32144c2cd051d09ce1628273051100ee25b803a876f132c23843678996125a000c4d100010b7626682dc80b712e402d4353897212c21a5c4c9080d0b76263840680b7117402d403b88b200ea168c45500750b2617d86bc80a70b2402942cf801a1892165c1ef0c4d0b1e08a868a8583165c20a414b83621a6a008c01102950a9616483e085470b1c1a9401f801a007a144c0130511021e0078086810b003c042429d85960b72046c0170119022e00b808a82bb00640ae415f8032057a122c2cf06cd031616883f28173031405c40eb802e03aa10bc5a1074e16520cdc35b06f9066616f808305f1064e145829c82f3118424984c0800310ec000417189be1232063c35b05aa0c2c1bd40b1833611dc044c4df0c51014e15183e10936134425e403180a6022401880b10ac60b9420981b7018e05c421a857103320d3415b86bc818f13f40f3826d0dca09ba058c0b10ac610d421c85710ad2133c31d40b184a60332018c0890062104c17282a506960c940588171086a05e4237821706de064c21880c6832710c407b850f0a56187c032866d032601e426b84650121085e058817104da0794063819908260b941a682b7054a1af20ccc31d0861064e23c84a50d9206ea063c43508260b941a583690ab2064c06383ad0bd505e6152834b042e09ac31081970c3e0d340bc82bf0582))) (q (ReplayFast.packedGroup 6 0x8c08a826d0a0e11742de4023822a0c5416382e104da1a24215802301a200e20e1c1c304e50bde13982290de5048e13982290bda10e42f0812308a105960eb816501250b861c082db0d1209b2168c37104d90a7e28382630d12032c30a83cd07821c42091c273045217b42838123086a17bc10e81c98c921aa4063412384e608942b682290bda0ef4069858f042a168420582270a72080414785d90106166c2e78123039208761d585b483930804283831105aa072420b8325086a13bc2f7861f07da0e520e4c4db0896024c00e829e8247102c2ec83bd0b36173c0d8850700ba0eac2da831105aa1c741928417086a134c2f786110d5211a41c08237097d02e60e4821d049602e41da81228597102c20485a1049a17ba143c4350bdd034e14380d303c6191a143c0d3038617bc12981270e35070e11481c284fb10dc2f742738dfe071a008c2d10021047e2f6820f0422081c08f41c5866e070e21a85ec837b09f41768335086e178208ec3ed0c3d03c600982fc81df1ca430b409b88ba0b2c248826d0092045404d869d053901f617c82f700fa09ca06fc3e307f100ee19080ee800f020c03281ad094612ac30884ad0c72112c31481d7019206f4049809101be067c2708007009e0b3c01d828708e60472074c26f04d2044433740cb8d121c5c254407181061942036c3110c0a0b841e182b109a201741888337083e0b54302820107a60ee41bd867b06ae0bb42f5857104ee01b42c9867d0b0604bc0d68397037d01b6188833705aa0dec1ab83550cf617ac287838301d2107c038806d0386071400282e301e215641d285ee80e30c4419b860507a60b541bd83570cf617ac20f8383019601c4322c3ad0ab101c60b181e900e1058e335802700e1032e0658644823b058c08e472b80c2170a394c35b087900b6027802c8e4f08dc0e9472580e20bc20dcc1af025e080c0dc47238cde1882390c30705d91c7e15382af07b91c7618882f0880f034c1d1840684b7116c08b825a8e37078c0ed4719870a0a3c378463f86b6056421e8617018e18fa316c62d0c191c5e21586148e0b1c143064305860a13ea19ec33d065e0b32240c3c309011a160e682b0850b0a14342470b8e16176238ac0630a951c4e16c83fe80a301440b6471186ae0ac22c2c1ad035e16121a9c35106a506461e181908e1f0ecc158470d883a0f1c15846ab86ae1aaa363c02505350d8e1b184308c930b541ad86c684b7096c324470b8afe1a0c2c7434b88160b7c1a5470982ea0c5c1be434b83620d2a138c33d04e1178e0d786dc8a77148c32442e187a20b82071c53b067a178a05fc327017d02c620580b081bf037c071470780ca1544382c0830c591af623b84ad03311236041848c8c9310c4217835f0d7907ee0fd843106421922381c35103311c060128056816306bc05846ff824a034a36dc6df05d91a4e1c38616877f0e14147405f80be016404843b5876a07f21ddc3bf07761b6a328c06108c118d619b867a832b0f4c0ca4631874e0e8c2d9430f804e0c5432842598ada0e343294193861e064a009c01304b117ee1c986928b3308a431a41d5879617ea0d9c1b303a9047e08f85a084f31834318827887230ecc1c84551835a11e21ebc3d70ac503ce19d80f2892b0cb41584195867e125208fc1950a71004608f801087c30ff41ff83c301890c6e14d830b051d0b8e171815102d10b8e2a8804885c30cec20d40af86360b8c05741218242194a09ac135027304e42cc41358a7e04d41f040ad803a05aa050c2e105c602b203bc07701411bf6013866a89bf0e7426f411d823a004237dc3870ac51be620f84cd083a0ccc37bc3c304e91b8e19886e28887019c3064273888609ca37ac2c3006d1bce21c85ec832b15b40ca80d28de309fc14c421d843a071a377c3870561072e09e81ca8ddb10340d780888a8315041f946eb868a16fa1b3c32700ce1872162c09f0b3d0966162836680d701ac21d41e182b609640f0436588620d9402441038222040c02446e986c210b2373c3c70ac51b96344843289770c1c087833903350976117825c88a311442f3439789760e5a371c34105611b7e13e82b08da30d0419885be8d9f185434446c981ba035c10c80ba8d8f0c2c1c0468f845e1a3a362c3af075a16ca35fc34107ae106a356c4390be118fe356828882b30d6c31f40f182b203c2303c3cb0c0d1af61f680488d6b0cc414044cb870e16fa17dc2fb0995167617d859c8c2f0bec30b419585f6065212ec2fb04b90b0617d82c082030bec080421785f6085a158c2fb05610ab617d82ac84b70bec12d468985f61a22354c2fb0dcd181e17d86068c3f0bec30f466f85f619ba22ec2fb08b9012617d80488d4f15c410785f081ab035406e831f01751a6e17d853d032a0fca140c28105d917ce18485f28d2703fc1e7856e8d0b09dc14d4499841a1832221c44309311a0e04184c88247048c0fd467d866e184a334c1ed0d89193e09581c088470cfc21141c9843a072231fc30705fd18ee10d841c8c6b07ac3344541871217aa265c219099619bc13443038afa0eb42a040e381c6024204cc5cd00ca1492046c1590606076c04c808c8c6715341d685cc8c5b18cc0484629835a11a20cac62902f6087c09281948c5318a401a8682899b133420e4629843e02cc34942b980ca0b9a0e6c3fd0572) (q (ReplayFast.packedGroup 6 0x178428383ff0a460fe4169868907ca0b0434a82b106ae1c2208fc047023e099c011857f005217b42f383ab0b6a00c400885e10a0e10d41d685ef0cba0b540ba83950aaa1a7c1ab835f0762012415882c30e01047e011857f005217b42f383ab0b6a00c400885e10a0e10d42f782d50d3e187c1ca826b085605d2014c11f0a4e008c2bf8029024605940a641238052047c29380230afe019402385e70d0215b409786730b1e079402a402980221784293811f004615fc19f8539036a168419d832d00520ac208fc0230afe149c23f846708ee12b400885e105ca011c06385e7075a0eac2aa85b503ca0b542c783ff07860f44158832d023e03dc366801d0cae0c6c260411f8022178416a849d06fe1c0c2ec40c78022181c2f04047802217840238555075a179c06386070bd9031e0238555004615fc29380c70b9e16f41d685e700221784330856d02560b540328507006210d410785ef0d76072423f828f0bb218642a586630a7209dc087829906fe09bc14f82d0818f031c02380110bc216f4104827f051e1a4c39040c7808e048c2aa406d802218d42f04047808e00442f080230afe01b408f833708f501b600885e1018e17b43038047004600442f08133021e031c2f6806d066e1a042f383ab0b6a0c440de83950cba0ec4158816309a101b600885e1066e01b433d85b503170eac2f340c7804615fc29380110bc204cc087853900c203dc0238507086a17bc12d863f018d04ce011857f026616840d780470a4e00442f08507031617b421a85ef04b618fc137826d0b1e176411b807108d214e42428339045617f414f856d0372179a0c5c0470022178419b84ef0b6a0eac1654133808e00442f08133028617b419b810c828710d40c585ee8267008c2bf85270a0e0bec29c80610022178407b861f049209a410d85ed086a17bc12d83ef018f163c38285d8808f173c0238133008e00442f08607018e17b40b4816f028600741438527004615fc00885e10a0e096c2c7855109c611dc2ec86110e4e1a520a6c0a9021a1682079c0110bc208b40e180f30439011e02380c7840200442f080230afe141c134826f09ea187c29c824905f1011e2f380c70bda149c00885e1004615fc28383ab0b6a0b541ff829d0cfe0ff41e883c308fe0ac4233832d008e0534136849d046e1c2a0a6c0f70c3e1b3400e869c808f00442f080230a0e096c1b880c5055a011c0a6813f05c5031e1d585b50a4e09f4011857f006200442f0850705aa10d42f780c704b61a7c385861f0d850a7629380110bc2008c2bf85070aa202a42c785a1048e16c430f826c84fb008c2bf85070422081c29c82fb0b41087624a841e82cb00442f0820102ca11ea0fcc3090601077608081f0838708b42e3418f804615fc106820f0a721a442f64145883e17b2086c21b083d040612381f880ab0eb42aa4011802215541d6845080530f0c31d4011804615fc00882010052141c0088201021a168408085b505f60154135814506e219ba086c011004615fc1028207040614e42f6856d092e0f4c199834507f20ac41f2827c82030eac228405583de00441b480230afe099402a81c30202168410382030bda15b424b83d306660d141fc83e70561040600882010c4a07e40c081a10d09015628380110402008c2bf8101005314e421c820d05c217b2008c0230afe07742c784510a0e10e42f684370bde08742938011045e08b429c806101fa1c141d585d90b6a162c028802904c60152028c68906c900a616c871300521c02008c21d0a4e10dc2f784390bda07742c784510a0e0144135868900220eac2da82d90e261c0433f802987a200e2008c5070bde09ac344804b049a168411b80230afe06b40b085c50a0a190c2e783ab08f213242da847708fa01fc01282d90e261c043088475068e0ee401481d30ada04bc0c7817300210146028821d086e17bc1b4850704ca015408685390bee0402086c0bd0cee046202ac0f7043a149c21c85ed086e17bc0ee858f004615fc08680550a72018438285d9085e10c41f2836109420ac2028c21d0a4e10dc2f781dd0b1e008c2bf85070b3a09a41378539046e1a24030860d08ee18440e9814300a1087621b85ef0a0e07bc10e826904de0444344421d887217b411681ef086e17bc011845107260da4283845d04da040c1f686fd053903d611780f483bb077410e845083bb008c228839303ca10dc2f7845b04a607740a6850705c61bcc2d3813e86e30b6402083fd0ad21c4a17ec21b0b2d0be610285a085ef08bc20e42e18cbe15b2165c6070bcd09ce1d683ab0aaa0c3c2da40d38cf617b2011c0d30bc2008c37941c38082011c08c416586760cb438640d381a617b4011c229004607ac2aa864102470eb42f340d3886a17bc2c581650b420854069858f004607ac0f68527024617640e185070c3e09aa0b2c0d30b1e06c4069858f004607b429381230bb2020c14781eb0aaa0eb42de85e70412173c13985390e2a018c25184ab0c22112c0b2427381a6163c01181eb03da149c09185d90386089c2fc420985aa0c4437841c38aaa141c11b8265059610d42f7824d0d12168416d81b108d2121426a83ad0b7a148c1fe85e7077219842b68209085613f2091c02303d6141c21a85ef039216f2068c07f01f20242011c2f70bc2048c2938273044a089c28381c30bde) (ReplayFast.packedGroup 6 0x31200ac39d0511002e2fa80108007002c2858003086a0fcc00d8019002a0fa41d04015802a0044005850b087213fc1d3865d09e10056005850b000610e427f843507e6006400a802902d6005c1c283990022015401d402989ce00a41d4801080530584005850b000610d41f98029039e006c0ae400b80160f0c301802d09fe002c001803d045a0f641c58406805b002c001843707e60e1c00b400b800600d402082cd065a116421b83f300160f2c00bc0030059002e0018035006610ec18e801700160c9420a80290c0613ac0d680670c1e1b72020c035056e0afc1ff4033866200ca01ec03d0c0e140a01ec019002a000c1c983ad027e05ac27340358cf6000c3098681027e00d402384e6806b19ec020400b8006002c22c84390a1608bc21b83f30c8200b620383e90c01002e001800b067a0cfc285843507e60e2c1f28011074e13c416a840700470f041fb400b805a00d400580030466142c21a83f3078a048a005c00b021e010c01e8023005a02ec01a80db055200da016c02d0a16000c21a83f3021e01b201dc3a709e100d6016850b000610d41f980230016043c02182cd01760b4c13880db058600d421583fa806b043c005826a805b002c20f40238016008c20f850a8047002c0878003086a121c1f9400b84320804087802d00ba0da405e80290036000c32681b1045e142c21a83f3044e13ac306847708fe1844233803508aa01d411d8159004613ec11c8083001500d6014810f005a0174001806b0bca1a2c27d84f104f20e6a016c043007a00b415482af006a142c119803701ba035c11180ba806b00b415782a9008600f4001843507e600d401b86c8806b010c115826b01b2093405d402d8086000c01a802d0456036401d80bb008a142c21a805907e501160ca8035806a010c01e80450a1608bc21086f501a901160018035086a0fcc02282cd00db0d5c02cc17509e21aac1d38010808b010c15382d30176035c16183fe806b01140018183007a086406e8037058600d4211850f086a142a01ac21902f900b610f8034801713cc0058091005a024a02ac01b002a0b5414d40178036005c16f8304806b037406c803501660b32023c019002a05aa019c341059900a600184ed0052000c019843708b100ce27680330032005c02384c309cd011e3038041875a140a019c4ed0006142c21a802987e6094c0cb40238c2211a427d84bb02590046020856d002203cc2f64011808215b400885e1004615fc28384350bde00a401885cf06560cd415883e5078a17fc25486e4805310d42f7850700521a2402a4029808e01042b684350bde00442f08029022a141c16d86150a6a0d5c15883d50066032c02b809d04d9015600885e100520454163826d03de16f2023c4350bde00442f08029022a141c099846f0b160122020c0230afe011c2e780550bda00c4011857f00aa17b402080470b9e019c29c80110bc200a428384350bde0b1c2de81ef08ba1a5a02ac0230afe010402385cf00ce14e4008868f0bc1011e02a85ed00da011a02ac12b008d010600885e10136179c0148041051e09ca023c5e7008e00442f0833700520c4c1638280808f00a400885e1022a17b421a80d30bdd010604d80110bc200a408a830d0082173c0778029002217841868115066e0e0c39082b50d1613e2020c09b0bce010400885e10052045413681ef00a901060a285ed0136179c0238425005200442f0830d05e6031c1a8835d00b2010416d83e080b308dc011857f0136179c0978029011e141c156866f0092163c2c285a1033a19cc101840d08ee11840b884dd03ea07cc214805901c205dc15281790109031e00885e1005204541c082d5051209ca023c0290022178418685070bde0d6c34a80470d11026e04d85d90286173c0a280c70bd9051600885e100520454011857f086a00c42f285ee828700a400885e1061a045403680ef8bda10d42f780ef0335026e04d85cf00da17b4095c029002217841898115086a17bc25b84b905620f04091c3e507f1026e011857f05e60a3c04d85b50246155409580110bc2050c31181c10b42083c106818f0bda0cfc29c4143805200442f0847f0c32187419282c6824700442f0830f0051026e31780230afe00a400885e1028616840d7812303de0a4c16f81150a0e178c0dd832508ee11fc25686190cc60a5426b83510c0e0df42f6809b050d050e01481ef0022178408a8507023a050c2f6413386be0df2091c02903de080400886990bc104760f7821b01d1034e01480110bc20eac13985b50c920a3a023c1130d4900a6023811d0bde00a40698267086a0512014c11d0bde00a42e78011038a1782069c11d0bde00442f080290b9e13bc2da83ab086a034c2f3411f834e031208ec0110bc200a42e78047004615fc2938507023a08dc132824d0d12094c2d0858505b6163c31f85d908d212142fe81b50a720ce438b83fc823b00442f08507023e047430f83ed08660dcc1fe411f8022178401485cf066a0cac15883e50c4e0db41fe411d8022178401485cf09de16d408e811f06ae048c15883c10315048e1e6818a823f18dc219411d80221784283853a8053048c01485ed004615fc21a85ef023e00c417280470022178428383cd07820ac41ab811d04ca1b3a08ec695086604743844123805217b4011857f086a17bc01882e50022)))) (q (q (ReplayFast.packedGroup 6 0x94c2c5809b061e072417c83a70ac109462b28253086208240f484390add07a6129809b0ce20f940f483a30ad507de33d834106621bea0f4c3cb0d7e16ec2b14125824a194a0edc22303361c62093c1db024e194a0ecc3c707ad05be117841f099a107419986e682b30eb41d481f6819f066c06740d581aa0512089c113059609b2089c11704d903960f281d901ca09b2067c223056a0ff414c871f07621b7a051c1e50dc20512010c1130042015c0518159019e0a2a04bc005024a025a0acc2510515025e0f4816f012e07a40ac4315813e14ba0acc02102b10bfe13e82fe820b044c0828048861b070420f42fd852a0a44111831685f3066c111828a85ef10d4294423184e213a20e8c1ed03d6144a0cfc11504d9030e0f2823104d1013e0e8819f00c2183423f846701a2024c316804f01850bb6209820704221a9c34d85a485c70b8c17642e1827e09aa110c22107860bda085c223021609c414542218d1a0ccc375419580c210e42f881950bd60be417e81b50b4a05542b883c904420b8217ec47f08ce0eb41d58559074616e40bc83090b261cac2ee42f9887217c420d86d100230e8c0084195887217c40ca8439079617c216dc19b05c60a2a163c2c70b71097e11182c8808f0fcc023813302330e8c2f540e7838614f2037c06f05b502e607380b904be0462178c05502d90b3620882c7875617aa13ac67b038a0a042654233833a106a115c273045502ce166826c80370bc400d403d80ea00a40e683fd07ba08ec0a180b2803709d42098233007a10d400d85d284eb09d416385d1046608a420f8165083a0c7418642c7886e174a115c22303c208ac06f82cb031509d62e88229058d08ce1d185cc8463051408b8530807b08c42e88275044a10e421a85d3007a050c11d83fe807b09ac01e8232846308c413ac27507a6174213ac4350ba610e417c820905e60bf413a431384e60a3a188c281083d0c3e083811700910c361e886f6858f107420f84cd07860b1a17fc1e105fd0c2e21a85d084330864183c10f04d50c1611d824902b10bf608b8295050217441e785cd086a174c1d1816485f7102c30d4275828609d40248217086109d61f680df04120be41fd81df07e209d217cc3d5078a09d2119c10700920fb406f8209046614d41fd83d504e90bce1fa842c85e30e2421d42c7850209d215dc18b063a0b22141c223053d01161118273008a0a7c163828b05760a0a14fc117020e0a7a174c5f3070e0b8e0e4827f0b7d042608482e18da2107a0aec41b051e0f0c144815c85b7070c17840238082008a01ec11704d5001e01e800685b300f41dd40c3807a030a16bc03d05d1003e01e800e85ab00f422042d3807a1112168c03d08a50b3e01e82ce859b04f412a825303d6137c0b442cb820e0122115c22b022e062a163c04504e60a62161c27f05610b060ef81c9051d0af61d3849a856f078421e42ab838a0aaa156c10905590ad611183fe855b107c26682ab85020ac2152c19d083d0a7e024829d80860ff20f3c271022a0a2a04bc1ef012d05760cd815c82a7079c0a941118222147a08cc36902310a6e1b4834883170e040c5429586fe062a148c37d03150a3e1bd818a85170e0c0c541138226062a08bc11703150416082818a820f041c0c5428986aa062a143c32f03150a06196818a84ff0cac0c54115822a062a13ec307031509e6186818a84e70c2c0c54271862a062a12ec3770315096e1ba818a84930de40c5423b85b6062a119c373031508ae16b818a84470b540c5421f86de062a10ec36d0315085e1af818a841f0d640c5420986ae062a0f0c35b0315077e169818a83930cd40c541c58676062a0e1c3390315042e085818a83830cfc0c541bd8626062a0cec3370315043e087818a83370c440c5419780821aca01ec197007a0a420cbc133074617020cac5bb08360d0426541938cf60d0419884ca831f0e3c00241038752026a04bc10302a2025c336418b800a0e240c540478262011c238418b8bbe00141d1803c803700a400d417d84de09a4088814281d308540744179807607943708145017505d60f7834e8037006c03a81cd07b905ae114810882cb00a4216416382860d8c024408b808a022a0afc1e505f9057637186da80230f0c008415b80361b7a005c03b0016077c00e849282a7054c134824f020505660a2826c82ab0834263415383ce09ba0a5c0830295000e001825c823b000c08e4051800601420a7c0030e4503a600180e8818f000c06341038006040a0a6c0030b3902160018084828b000c156414380061a2209fc0030cdd04ce001843e806b000c01a404980060122096c20d0c9d04ae03082bc82470b64363411f80c2084430640f3845207ac13740ef86a210a2002c0030009037e1f68255086503761948067042203640df847f088e186426c86cb082d03662018405094d035e1ce811e81ab0e741b8401181be0042069c39d07c1032e1ce8390818f1ac400840c583c2004205dc6c1002102ce1558010813b064c008408d811a004204dc6790021021610b801080eb115c008406d873a16f2035c6b9002101660ad801080ab054c0084047829e0042022c28b0021010e1f5801080830f8c008403d871a004201dc155002100d61ce845c80670e740af402d87420042014c3e90021006e1c5801080330e741474017873a) (q (ReplayFast.packedGroup 6 0xaec06741358962000a093c3cb0465049600d857880f7067403d401585fe08ac00a40e385120a4205bc28906460a4408380b681ab049433d852501aa0eb428940d5824214ac09286130a2e1a04001867b0a4a049c10d851b037211dc26e80d50756147206ac40d04460ff41ef83a3053e05e414a80e30a3100ee06a803a81cb05440724127883e049615583c3056a0aac09283a3070e1492092c51d09360eac292412182420aac35b821d0879048620d83d107860ac4104829907a20f0c158820905e5042e155841a80330a841398018820b07840b24103879e000a07ac239028e074a059c223016502e614380b881e7088c138829f019e0c740c540e386a208f421440cf8446079a029c4dd00a60b5421484b50dda0bd415140cd841a175205dc1af040a1752019c687006502e605c81c501c502e615981c10a6502ce082818a814715f41d5857680f7088c0ae40758d02000a037c1ef02f901ae116800280a306d41624035845e190c11786f880430d4414a400380d6000c2b78439000615bc06680030ade01d42af8021049a00d42ad8211043214b201ac0030ade01d42af824d004208040db806f03f5000e01a8567000615740288437021615ac0ba85650172156c0d6802104020eb41d1853f04460a7c15a826b04de120411b81ef050214541a982fc80a30084100857100a2070c09d856a80a315c40ba80b90ab60084100841d083e1334028833309010146010852d0536081418e86650abd00d601a827300a202ea03ac0210416081c037852c806b00d42b280f300f60e8c03a8003011501ee01082010c8215aa03ac0750a5a008403d855f040a04942ad407b80420804320811d059501d60108201061a05bc2b58437038615c201ac0b30a5a01d401a855a80eb008410082110ade107c067841c806b0084100813503d601ea010c02101460084001855d006a159403a839301ea15840818477095a0e8c21b8045056a088c2b38481053e0a04145829504e20d440cc8514820704842ad80030aba01d41d6853f006a05142b240f5875601d62b580210cf610dc081402180061574090855b035a00d42b28571024e159c16f80210ade01d42b080f50a5a019c36e8325038619ec2b540f5806a15940938567004215bc090855b000615740b7822f0ad60eb429f80f50a2a1a0c1b58237060d01d62b880350aca008403a856e829b08bc18641278ae2049c2b7805100ea15820a2c4430aa214b407a851480eb0e9c1d580ff00e90146093856f010a162c02883a301fe1c4a093c03500421592090c0350aca02e4079c0210add02e630180ff00060514093814d0242023c11483ad074614fc04281eb01e6107c05c8268829b184c199834502d6158a093c229027615ac0908229027615ac0938229027615ac1d18223053e03ca09dc13b0839051628a8125824a07b433341358cd2000c0e381350752022a067c4cd0662051201ac1870ae201ac01a814d010900d60c3857100d607242b78439007a01ac2b78439030e15c401a81c90032033a0e4c1f70ade10e40cd803504461c620e1c3a30109061e21a856f02eb053412c4159833a0a0c17c414d874607dc2b540358612088c0f082b7058200d414741458766158a09dc31103b1042e33d81038502071437d406f8ab600842b2819b00dd02ce1a1856f0872070a035c13b0ac100d613f8562804302cc2ad84350ae2040c29f802100ce14b40328515087205d40a18035047601aa081c0b30ab60084033852d00ca145421c803102160512059c0b30ad6040c24d40b38166049e1d6853e8207040c059c0b30ad607ac010805d087210d42b8812700c6145408a82310241049e296840f029902ce0f581cb004310e406680030aba05642b382df004203dc187811501be14541a8848c80430564093802105ca104c0c38223056a01ac1fe83b1074615ac1e6856304120bf4018855b03d602ca010c127082607bc13681430476008413881878ac20e9c24d803c82b30adc1158561074e00a437481cd0ac5049e29f8439086a049c2b8415784460ff20a2c3af0ac105061118271031504861d5856082070ea429f40038242040c2b884350ade000c2fd841c8007000c0f282ca8207094c00181e5020614fa090c00303ca14fc090857102820eb41d484390ad617ec03a41418006079429f8127875e0ea42b0822300d50486001826103c6079429f81210752126c0a040ef84a6067a001c1270006094c05dc4370ae1000e093824f061e09bc11b8253048e051413185710abe02ec100840d000606bc0518437045e14b411d8067037611dc26e83ff07fa10641ef80ef052904860f4807b82b214fa001c0030ab6061c38d80030ab601ec11481570add01ee001855b024201ea0abc439030e000c2ad81e30226055c0024187800602ee05d855a82770eac0c340bb84a615c41278437086a0c3c2b782290801000e2b281c90ae2000c05d8561086e10d42b7819d0cf604ea05dc24f0ae210d42b78437033a0c3c17c40a3886a15ba01dc03b0145000e0e48571036e1594128856f01760c6c04b8003086e06740cd872486371594128856f03ee0b2e29f83ad0ad502ee2b080bb075e14fa05dc1e5074e02ea0e1c10f03860be2128c1c9019907a60f28169086e054408941c98aca07a42b78251076e158c21c81c88533037c18782948393) (ReplayFast.packedGroup 6 0x1a423b847f013a12b430c804909ae059c0128284806f172c04185888027018c0308578801f004403d808b050219ec00782fd011e0a0a007c1210002004406a808b050219ec03a861300f60ee43198293029a1abc18c8351055a086c029818d0a0216a401b85d70aa6167c0288241047e003c23b81ab011e12b400984d680a70c0c1d68044806f03540c685a90132175c16f859f081a080c0d780a908ee11fc0b884ad0c32023c35086a300b605cc0bb808100a5004604582810d1a1abc04582810c26033c33d80a301160a04067807b00ea19ec0908001002200dc04f81af0d8a0eac2d68067010d00de08e86330d8a0112008c08b050201d4090801104f201ec33d80010b9a175c01b810d0b3d00de16f8067041a06bc0dd86ed08ed004604582810cf601d4309807b022a033c0088291041e0a9c145823b064200dc024828d0242000405180770b660ebc1d385530086015401640778d5e01dc1d585ac80ef019c1d68076806f08bc01b80da80f7022c140867b00f6033c0de86b480f7025c04582810cf60a9c13e807b0979025e04582810cf6184c06a80ab0336028c04582810cf6048400082a504360d0c357805100c211dc23f861108ce18c404b800b015a027c1d585870b5e08f431440ad8b3e175c0a5858c8157022c140861306861c92053c281083502761d1829c8137063c0854097833a19ec04781590d8a15241d58552811f0e8c1d485528117031c1d383a303220ad41ff85b303be1bba023c115098900f605e80b8802b08a42ab8145008e153421a843900020054045854903b6154c1d1803c81170a4c315401583c200540b24085844e1aba023c2010452089c10a85570d5e15142058047010a166c1dc8439056a18aa042c54f010a03e421c80850a9e01b408240478452155c21c81d10a2608a42ab864b010a08a42ab82150a8a089c357814505ca03bc2a1804704da153c16f81b108160ca410084e50a8e08dc0a1804b05ba102c24784d903e607d420b81730156029c0c2404783c209e40c5829101be08ec0ef8046810b10d4000407d81360002022c08b0aae13942a3820d00ce02f409782e5072606dc047851307561aec2a4847708fe0e8c2568619010a000421b8283044601140cb854f05be198c30e827b064a1bb414a831506a2086c0cc86a300fa09bc2a1807902360774062816e811f022c2ab8067017a023c043800107560e8c0428548811f06bc0d683150a86086c0a9408b825e05b2043c087074610dc067822301e60b22043c12f041a06fc23b80770756152421b843504f216dc2d7811d05be1bb42ca407780ee0eac2a4407785ca025c03b83ab0b0d01de0f7820d017a06dc21b8115033e08dc230807900ed01a6033815480070a2c2e4818a8003000c00040118502038a001c6d500060454001813b059a16e2001c541010e174c1c984390be201a4001858304421abc033811d0b4a02ec10285dd088611fc30c83a3093e004432c4087887217c4084806b000607bc1c983ab0b72009e013817c806b083401a86ae80d31b4c2ac8593012e000202fc10f0d5d0006000852a80bb027c2a281eb0ae9011e0b1834c802309dc04e4001802217c421c84110bd6191400885f1008e160c17684110bd6000407b80690b2601741498223056a0ff41d882db0ba600c414a84a506a2017a034c4110bd6000407b81e504da00ec02e405f8d7a1542005c1e500150136145829505120c5a008c001044214f407e801104ea17aa008c001044214f407e804d0502071400885be809b0004110853d01fa01342e986d30ab203dc02f826b046e030c2c980470b0601d410683ab0d06129202fc04d0ba61b4c2ac80470b060004110853d01fa03dc10d83ab0b4a16e415a83a3083205e425280690b25013600082210a7a03f407b819d024e0be416340418752031a000c0010b06000e02386d48003000410082ed0be2088429e820d0005000602086ad044214f403086d30ab201042d5850d011e11dc23f808b0c22119c22486190ba604ac36680bf09061964193836700be038414b80090182013400f82cf089e1134235800108be02bc07a8086811f01840da860d0b4a057c2c9408b88fe119c04581930bd5022e110853d032a018404783ab074616e40bc85930116170c2ee40418daa01042e980ad0bd60eac2dc83a3008a05e407385dc815b0af405885a50082174c03285b904460ad41fe83b907960f042f880310232035c00b8219034a14f419480dd01b204a405686d8823316e402085d3050605e425280e78e0e164a058c0410ba60194054844709b2039c14982b507720f2c2f8840b0062196c29e810f094a0b7c05840e7857a16e2020c541008201761d585b88083010415781870bd6088c1d1828305b501060208187023101060ad81870bd6066c11182a1003a010402e83db025e051c0a885be80bb017403080e705dd01060cd822305c601041fb41878336088c37882e9077d061616982d882db0ef406e4033806605b20c1c5d706d6149201ec1890079000e32f800282fb06243354039831200e20bdc18907b905d60bd8002806f062401b416f8312060a0b5c189030905760c4823482a30f14001414787aa000a0a2c225000503e621c822a809f013c23b86110dad01a616f806303620814382807109c603ec07c823900d20b3a09dc2710446))) (q (q (ReplayFast.packedGroup 6 0x2e318800a80270584362808f044600a41fe400f809201f2005c0290001002604780c6800f0174003831d001204540a04009803610d40038069000600ac08180030b6e006c15f8013075e155c0f78047033e01bc01c813f04760442003c01b0006001c21a802b002a126a003c27f0036000c185801b00060bdc11183fd00360c9421a806900c6088c18f80030012160400381a7008606840078273002203dc00584ab05ce0bac20282770746007c1508103003a083436c400f80c6176c30e84ab001718e40da81ff0b45001e00d8325086a000c00485810a1201a40318223055e005c18780110bb618742558007089616440058077001e155a00dc059007a014c02f831d005e01a413f8003001200a411183b9064a006c03980110062172c09284f70ba2162429082110a6e047c01b8071006a013a018c325006214242ed85910b0214a416f8007057100c61dc8325006215ec2b985170106018c38a83a3094615f430884ad02060324109839f01b2075a02fc25f00a5016602f805c80370c3c028801a80a70afc02c83c10562017c02c83c1057e000c014801500a60e9c16185ac80a700a400483a700a5016631880290109014e0188576805716dc1d585e88037087c02c830e8027004c0018435002b0e9c2db4013802600240ab40138936004c004800307fa097411d8015028a09ac02484350aae0ebc2db4015857e000c1d9817a8027004c00482bf000607ac02983fd0a22097415780810269004e1d9808680130afc1d882c3001201ec0f583b1057e004c04a802a8027006c004807b03d6078c1fa8093002610d401e830f002a0ea42a14015886a0ea400a826b046e01142a2834b0a9e0044036401387520742004c07b03d60fd41d882bf00060acc046855704fe00a414f801300220022043c2bf058501ee15f83b10006021c1d882bf0006024403d81a501150246048808a812b0ea4049c435005102460018043007a10d4046407b80f605a2046c3a90aad022e1878134810f04cc0bd407b827a05ec09c405f863a0002029c05f00f50126029805100910216000821d07f9016601e80588103126c0bd407b810a09ba039c03f00b5017615f870e8027006c03d821500260abc0c08621029e0c3c125823b00ba01cc0c5407b83da07ac0f18325000601ec21a85290b22168c2ed80630296122430e407b857e000c03482b1078201da039c25b00260ec41fe4013857e0854009800305620c7c13f806900e607f203bc4350aae0eb42f44073800a01cc0ba813702f50036033800d0841008e006841e8033088c0248077004a008c00c40778046048a03ac0bd053501be05e815c807302f401c4069850e1aba033c22f0d5d005e212801680bb10941224001885a000202dc43100010166219800080ab085c000405384ae0002028c255000101361b08000808b0934000403f84a6000201ec3ed000100ee1f28000805300a40004035840e0bea017c271016500b610480008047077c32a402180de000200fc437086a000c2f4401383da03a2008c2730512062a007c00307520c9401880090506088c011803d0d5e019c007831d031609cc2ed861d095618e409685fb0569003e11181d507fd003619986ae80130ebc2db800381160a04086800301160a04007841e800701ec0048011001a0c5c090803f0476045c001400f801a0024146807b0022022c140867b001e098c17e820f0092069c0d186310059003e04d8201001a0024045828100ea19ec157800f01ee041c1878267002618c4046804300b205ac0d44013801a01ec090800100220354004808b0502184c0a686af002619ec051863100a2161423b86d90c22007405683ad07560bc42a4400f80120034146807b00220c5c04582810c2619ec14582fd04da0fd410780490c6200b402a805903e10036004814d0d5e0484000801101aa022c14086130cf60a2419180a5001a08ec00f80eb06020924010841f040203b413681f102c2003a010c21b05c1007e0458281001a08ec1448323003e086c05a8101009205fc002401f801a022c140807b00120534357861300ea19ec05b830503ca0c0c3628633008a154a007c0a300a2161423b8171001e167c2c6840d08d9003e02e83ab081a18f40fa400d8012022c140807b0022013433d8631053d0026045828104460024144831280130ad4007800904460044090817900760394069400981160a04309807b002203540a686af002601d433d800908c6119425685fd001a007c2b981550b19007e111808b0502184c03d801101aa0534357801300ea19ec24c857d0af60e8c0cc8283004100362bc8589006a1832004c29301160a04309807b0242000400880d5029a1abc00980750cf600242bc85cd0b96162401a803707460554068870500e211dc07d8427048612b4078400980ee0584111829301160a04309807b0242000400880d5029a1abc00980750cf6016c00485730b1a01a41d18477050612b414a8351041e014c3514009801a020c068809101ee03ec14a8351033212cc257848b0c1200bc3318009003e0b3c22782430365016e111808b0502053403a867b054e175c1d1809d05060a54107805a80ef088c04582810c2601ec00880d5029a1abc00980750cf60a9c04a809301ee0a541a8820f006e014c2eb809d00b7012401c870080a70b7c04185730b1a) (ReplayFast.packedGroup 4 0x2600783a70b65001600985528007000421c85e8800300340018005001215f4010852500460054000858d02be0794012859f00ce06bc07e80610db200740be400180021734011800300421494002857d0016005c03380fd00c21c1431685d700f20644063804d03f218c2000c023000a15f40018009001600042c6815f00e6167c0d7802500ce06442ea801a804b00fc0f282688003008429280050afa019400a80230006002400585a90a02073c0d68551030611dc23f81910c2205c430c80c707a2013402d80010c6208dc022804900a20fd423081d30b3e012c012807f029200cc16982d104ca0b5c2358057011207d401c80a080470014005857d0046083407f40238402002c01181908043001400481ef004201ac06380270c61006e02685d6802f133c0c8401581fe002e00a800b046610dc01d83f8802b002c15782a9083a106c03380750005003621b80028017002c158860b0835002e0538437083a01ac053800d0b761734002857d002a16340d680cd0bae0134005805b0e26012200ac0150cea01ca00ac437014d001600285e90452031c20e80410aa616640654005800a07ac00440058872001421a8012800b154c21c8005086a003e01483fd0476003a002c4390c62055c15a800507621a1c098802502d2069408980170091)) (q (ReplayFast.packedGroup 1 0x14000800b0012003c15a81570446001c1d8803d02f60c3c00c80550529002e00482b502ae088c0038151028e00f40f382b1061e00b400882f905f9) (ReplayFast.packedGroup 0 0x266031c1d18003003e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 5 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h52 h58 h60 h64 h66 h73 h88 h96 h113 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u59 := (R u64 (R u60 (R u52 Z3057 52) 60) 64)
  have u44 := (R u64 (R u60 (R u52 Z3069 52) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1500,(R u57 Z2924 57),(R (R u1 Z18 1) u5 5)⟩,⟨Z500,(R (R Z1761 u66 66) u97 97),Z3570,Z500⟩,⟨(R u96 Z787 96),(R (R Z2219 u105 105) u123 123),Z3927,(R u96 Z787 96)⟩,⟨Z1064,(R Z2486 u128 128),Z4032,Z1064⟩⟩,⟨⟨Z184,Z1535,(R (R Z3208 u125 125) u128 128),Z184⟩,⟨Z595,(R Z1870 u116 116),Z3670,Z595⟩,⟨(R u65 Z840 65),(R u101 Z2317 101),Z3951,(R u65 Z840 65)⟩,⟨(R u71 Z1171 71),(R (R Z2645 u116 116) u123 123),Z4060,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1569,Z3324,(R u71 Z321 71)⟩,⟨Z678,(R u101 Z1940 101),Z3825,Z678⟩,⟨(R Z916 u66 66),Z2372,Z3981,(R Z916 u66 66)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u120 Z2780 120),Z4120,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z452,(R u96 Z1633 96),Z3430,Z452⟩,⟨(R u7 Z716 7),(R u57 Z2070 57),Z3896,(R u7 Z716 7)⟩,⟨Z970,Z2420,Z4005,Z970⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z2829 u56 56),Z4148,(R (R Z1393 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1509,(R u57 Z3106 57),(R u1 Z39 1)⟩,⟨Z525,Z1788,Z3578,Z525⟩,⟨(R u96 Z796 96),Z2251,Z3935,(R u96 Z796 96)⟩,⟨Z1076,(R u121 (R u113 Z2523 113) 121),Z4041,Z1076⟩⟩,⟨⟨Z247,(R u96 Z1539 96),(R Z3237 u59 59),Z247⟩,⟨Z605,(R u101 Z1892 101),Z3713,Z605⟩,⟨Z864,Z2348,Z3958,Z864⟩,⟨(R Z1177 u88 88),(R u60 (R u52 Z2656 52) 60),Z4091,(R Z1177 u88 88)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u96 Z1581 96),Z3337,(R u71 (R Z333 u69 69) 71)⟩,⟨Z688,(R u37 (R u7 Z1974 7) 37),Z3841,Z688⟩,⟨Z935,Z2377,Z3987,Z935⟩,⟨(R (R Z1337 u89 89) u122 122),Z2788,Z4131,(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨Z460,(R (R u96 (R Z1654 u88 88) 96) u128 128),Z3439,Z460⟩,⟨(R u71 Z740 71),(R (R Z2141 u44 44) u58 58),Z3902,(R u71 Z740 71)⟩,⟨(R (R Z1018 u88 88) u116 116),Z2435,Z4010,(R (R Z1018 u88 88) u116 116)⟩,⟨Z1428,(R u120 Z2837 120),Z4156,Z1428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1519,(R u57 Z3124 57),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z569 u28 28) u44 44),(R Z1817 u97 97),Z3610,(R (R Z569 u28 28) u44 44)⟩,⟨(R u96 Z801 96),Z2260,Z3939,(R u96 Z801 96)⟩,⟨Z1102,(R u113 (R Z2537 u97 97) 113),Z4048,Z1102⟩⟩,⟨⟨Z287,Z1544,(R (R (R Z3260 u123 123) u125 125) u128 128),Z287⟩,⟨Z628,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3722,Z628⟩,⟨Z892,Z2361,Z3968,Z892⟩,⟨(R u57 Z1248 57),(R u101 Z2729 101),Z4107,(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z365 71),(R u96 Z1585 96),Z3382,(R u71 Z365 71)⟩,⟨Z697,(R u101 (R u71 Z2000 71) 101),Z3868,Z697⟩,⟨Z948,Z2382,Z3992,Z948⟩,⟨Z1358,(R u120 Z2793 120),Z4138,Z1358⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),(R u37 (R u1 Z1666 1) 37),Z3501,(R (R Z487 u66 66) u73 73)⟩,⟨(R u71 Z748 71),(R (R Z2166 u105 105) u122 122),Z3916,(R u71 Z748 71)⟩,⟨Z1023,Z2468,Z4016,Z1023⟩,⟨(R Z1444 u124 124),Z2847,Z4167,(R Z1444 u124 124)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u96 Z1529 96),Z3204,(R u71 (R u65 Z126 65) 71)⟩,⟨Z578,(R Z1865 u116 116),Z3651,Z578⟩,⟨Z806,Z2276,Z3943,Z806⟩,⟨(R Z1126 u88 88),Z2586,Z4056,(R Z1126 u88 88)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1564,(R u64 (R u60 Z3276 60) 64),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z647 u69 69) u73 73),(R u101 Z1934 101),Z3763,(R (R Z647 u69 69) u73 73)⟩,⟨Z901,Z2368,Z3975,Z901⟩,⟨(R (R Z1310 u28 28) u58 58),Z2753,Z4113,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),Z1590,Z3388,(R u1 Z398 1)⟩,⟨Z701,(R u120 Z2056 120),Z3876,Z701⟩,⟨Z958,Z2412,Z3998,Z958⟩,⟨(R Z1388 u89 89),Z2797,Z4142,(R Z1388 u89 89)⟩⟩,⟨⟨Z493,Z1726,Z3564,Z493⟩,⟨Z759,(R (R Z2193 u44 44) u59 59),Z3922,Z759⟩,⟨Z1051,Z2479,Z4025,Z1051⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R u120 (R (R Z2907 u88 88) u116 116) 120) u128 128),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1505,(R u57 Z2925 57),(R u65 Z26 65)⟩,⟨Z503,(R (R Z1763 u66 66) u97 97),Z3572,Z503⟩,⟨(R u96 Z790 96),(R (R Z2220 u105 105) u123 123),Z3928,(R u96 Z790 96)⟩,⟨(R Z1072 u69 69),(R Z2487 u128 128),Z4033,(R Z1072 u69 69)⟩⟩,⟨⟨Z185,Z1536,(R (R Z3209 u122 122) u125 125),Z185⟩,⟨Z598,(R u37 (R Z1888 u5 5) 37),Z3707,Z598⟩,⟨(R u65 Z843 65),(R (R Z2325 u105 105) u125 125),Z3953,(R u65 Z843 65)⟩,⟨(R u71 Z1172 71),(R u60 (R u52 Z2649 52) 60),Z4063,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z327 71),Z1571,Z3327,(R u71 Z327 71)⟩,⟨Z682,(R u101 Z1941 101),Z3830,Z682⟩,⟨Z917,Z2374,Z3982,Z917⟩,⟨Z1326,(R u120 Z2781 120),Z4121,Z1326⟩⟩,⟨⟨Z453,(R u96 Z1635 96),Z3432,Z453⟩,⟨(R u7 Z722 7),(R u57 Z2074 57),Z3898,(R u7 Z722 7)⟩,⟨Z973,Z2424,Z4007,Z973⟩,⟨(R u96 Z1421 96),(R u120 Z2833 120),Z4151,(R u96 Z1421 96)⟩⟩⟩,⟨⟨⟨Z88,Z1510,(R u57 Z3112 57),Z88⟩,⟨(R Z540 u73 73),Z1799,Z3579,(R Z540 u73 73)⟩,⟨Z797,Z2254,Z3936,Z797⟩,⟨Z1083,(R u121 (R u113 Z2525 113) 121),Z4043,Z1083⟩⟩,⟨⟨Z261,(R u96 Z1540 96),Z3257,Z261⟩,⟨Z609,(R u101 Z1895 101),Z3715,Z609⟩,⟨Z875,Z2356,Z3959,Z875⟩,⟨Z1194,(R u60 (R u52 Z2661 52) 60),Z4101,Z1194⟩⟩,⟨⟨Z334,(R u96 Z1582 96),Z3339,Z334⟩,⟨Z690,(R u101 (R u71 Z1988 71) 101),Z3854,Z690⟩,⟨Z940,Z2378,Z3989,Z940⟩,⟨(R (R Z1338 u89 89) u122 122),(R u120 Z2790 120),Z4132,(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨Z479,(R (R u96 (R Z1656 u88 88) 96) u128 128),Z3443,Z479⟩,⟨(R u71 Z742 71),(R (R Z2143 u44 44) u58 58),Z3904,(R u71 Z742 71)⟩,⟨(R (R Z1019 u88 88) u116 116),Z2439,Z4011,(R (R Z1019 u88 88) u116 116)⟩,⟨(R u96 Z1431 96),(R u120 Z2839 120),Z4157,(R u96 Z1431 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1520,Z3158,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z570 u28 28) u44 44),Z1818,Z3613,(R (R Z570 u28 28) u44 44)⟩,⟨Z802,Z2262,Z3940,Z802⟩,⟨Z1122,Z2541,Z4049,Z1122⟩⟩,⟨⟨Z289,Z1546,(R (R Z3262 u123 123) u128 128),Z289⟩,⟨Z635,(R u37 Z1910 37),Z3724,Z635⟩,⟨Z894,Z2365,Z3970,Z894⟩,⟨(R u57 Z1250 57),(R u113 (R u101 Z2732 101) 113),Z4108,(R u57 Z1250 57)⟩⟩,⟨⟨(R u71 Z367 71),(R u96 Z1586 96),Z3384,(R u71 Z367 71)⟩,⟨Z698,(R u120 Z2051 120),Z3873,Z698⟩,⟨Z950,Z2404,Z3993,Z950⟩,⟨(R (R Z1363 u28 28) u59 59),(R u120 Z2794 120),Z4139,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R u37 (R u1 Z1672 1) 37),Z3505,(R (R Z488 u66 66) u73 73)⟩,⟨(R u71 Z749 71),Z2170,Z3919,(R u71 Z749 71)⟩,⟨Z1025,Z2470,Z4017,Z1025⟩,⟨Z1469,Z2858,Z1469,Z1469⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u96 Z1530 96),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 (R u65 Z127 65) 71)⟩,⟨Z590,(R Z1867 u116 116),Z3663,Z590⟩,⟨Z811,(R u37 Z2294 37),Z3944,Z811⟩,⟨(R Z1128 u88 88),(R (R Z2593 u116 116) u122 122),Z4057,(R Z1128 u88 88)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1565,Z3319,(R u7 (R Z317 u5 5) 7)⟩,⟨(R (R Z651 u69 69) u73 73),(R u101 Z1936 101),Z3780,(R (R Z651 u69 69) u73 73)⟩,⟨Z903,Z2369,Z3978,Z903⟩,⟨(R (R Z1311 u28 28) u58 58),Z2762,Z4115,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z410,Z1597,Z3390,Z410⟩,⟨Z702,(R u120 Z2057 120),Z3879,Z702⟩,⟨Z961,Z2414,Z3999,Z961⟩,⟨(R (R Z1389 u89 89) u123 123),Z2799,Z4145,(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨Z494,Z1732,Z3566,Z494⟩,⟨Z769,(R (R Z2194 u44 44) u59 59),Z3924,Z769⟩,⟨Z1054,(R Z2482 u128 128),Z4026,Z1054⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1506,(R u57 Z2928 57),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,⟨Z515,Z1765,Z3574,Z515⟩,⟨Z791,(R (R Z2222 u105 105) u123 123),Z3929,Z791⟩,⟨(R Z1074 u69 69),(R u121 (R u113 Z2516 113) 121),Z4034,(R Z1074 u69 69)⟩⟩,⟨⟨Z186,(R u96 Z1537 96),Z3211,Z186⟩,⟨Z599,(R u101 Z1889 101),Z3708,Z599⟩,⟨(R u113 (R u65 Z847 65) 113),Z2329,Z3954,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u71 Z1174 71),(R u52 Z2651 52),Z4064,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z328 71),(R Z1577 u32 32),Z3328,(R u71 Z328 71)⟩,⟨Z685,(R u37 (R u7 Z1971 7) 37),Z3833,Z685⟩,⟨Z926,Z2375,Z3983,Z926⟩,⟨Z1331,(R u120 Z2783 120),Z4122,Z1331⟩⟩,⟨⟨Z456,(R u96 Z1638 96),Z3433,Z456⟩,⟨(R u71 Z736 71),Z2117,Z3899,(R u71 Z736 71)⟩,⟨(R u52 Z980 52),Z2427,Z4008,(R u52 Z980 52)⟩,⟨(R u96 Z1425 96),(R u120 Z2834 120),Z4152,(R u96 Z1425 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1517,(R u57 Z3118 57),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z541 u73 73),(R Z1813 u97 97),Z3589,(R Z541 u73 73)⟩,⟨(R u96 Z798 96),Z2256,Z3937,(R u96 Z798 96)⟩,⟨Z1098,(R u121 (R u113 Z2529 113) 121),Z4044,Z1098⟩⟩,⟨⟨Z264,(R u96 Z1541 96),(R (R (R Z3258 u123 123) u125 125) u128 128),Z264⟩,⟨(R Z621 u5 5),(R u101 Z1896 101),Z3716,(R Z621 u5 5)⟩,⟨Z879,Z2358,Z3961,Z879⟩,⟨(R u57 Z1239 57),(R u60 (R u52 Z2662 52) 60),Z4105,(R u57 Z1239 57)⟩⟩,⟨⟨(R u7 Z335 7),(R u96 Z1583 96),Z3351,(R u7 Z335 7)⟩,⟨Z691,(R u101 (R u71 Z1997 71) 101),Z3861,Z691⟩,⟨Z945,Z2380,Z3990,Z945⟩,⟨(R (R Z1339 u89 89) u122 122),(R u120 Z2791 120),Z4134,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z482,(R (R u96 (R Z1657 u88 88) 96) u128 128),Z3456,Z482⟩,⟨(R u71 Z745 71),(R (R Z2164 u105 105) u122 122),Z3906,(R u71 Z745 71)⟩,⟨(R (R Z1021 u88 88) u116 116),Z2463,Z4012,(R (R Z1021 u88 88) u116 116)⟩,⟨(R u96 Z1432 96),(R u120 Z2841 120),Z4160,(R u96 Z1432 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u96 Z1527 96),(R u64 Z3162 64),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z572 u28 28) u44 44),(R u52 Z1821 52),Z3620,(R (R Z572 u28 28) u44 44)⟩,⟨(R u96 Z803 96),Z2267,Z3941,(R u96 Z803 96)⟩,⟨(R Z1123 u88 88),(R u52 Z2553 52),Z4053,(R Z1123 u88 88)⟩⟩,⟨⟨Z293,Z1551,(R u64 (R u60 Z3265 60) 64),Z293⟩,⟨Z641,(R u101 Z1932 101),Z3754,Z641⟩,⟨Z895,Z2366,Z3972,Z895⟩,⟨(R u57 Z1251 57),(R u101 Z2736 101),Z4109,(R u57 Z1251 57)⟩⟩,⟨⟨(R u71 Z369 71),(R u96 Z1588 96),Z3385,(R u71 Z369 71)⟩,⟨Z699,(R u120 Z2054 120),Z3874,Z699⟩,⟨Z952,Z2409,Z3994,Z952⟩,⟨(R (R Z1364 u28 28) u59 59),(R u120 Z2795 120),Z4140,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R u37 (R u1 Z1677 1) 37),Z3531,(R (R Z490 u66 66) u73 73)⟩,⟨Z754,Z2183,Z3920,Z754⟩,⟨Z1028,Z2472,Z4018,Z1028⟩,⟨Z1470,(R u120 Z2888 120),Z1470,Z1470⟩⟩⟩,⟨⟨⟨Z141,Z1533,(R (R (R Z3206 u122 122) u125 125) u128 128),Z141⟩,⟨Z592,(R Z1868 u116 116),Z3665,Z592⟩,⟨(R u1 Z814 1),(R u101 Z2304 101),Z3948,(R u1 Z814 1)⟩,⟨Z1129,Z2594,Z4058,Z1129⟩⟩,⟨⟨(R u71 Z319 71),Z1566,Z3321,(R u71 Z319 71)⟩,⟨Z652,(R u101 Z1937 101),Z3820,Z652⟩,⟨Z905,Z2370,Z3979,Z905⟩,⟨(R (R Z1312 u28 28) u58 58),Z2771,Z4118,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z440,Z1598,Z3408,Z440⟩,⟨Z704,Z2059,Z3880,Z704⟩,⟨Z964,Z2415,Z4000,Z964⟩,⟨(R (R Z1390 u89 89) u123 123),Z2804,Z4146,(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨Z497,Z1749,Z3568,Z497⟩,⟨Z771,(R (R Z2195 u44 44) u59 59),Z3925,Z771⟩,⟨Z1058,(R Z2484 u128 128),Z4028,Z1058⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R u120 (R (R Z2910 u88 88) u116 116) 120) u128 128),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z1507,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),(R u1 Z38 1)⟩,⟨Z519,Z1773,Z3575,Z519⟩,⟨(R u96 Z794 96),Z2250,Z3930,(R u96 Z794 96)⟩,⟨(R Z1075 u69 69),(R u121 (R u113 Z2519 113) 121),Z4038,(R Z1075 u69 69)⟩⟩,⟨⟨Z187,(R u96 Z1538 96),(R u64 Z3221 64),Z187⟩,⟨Z602,(R u101 Z1891 101),Z3710,Z602⟩,⟨(R u113 (R u65 Z853 65) 113),Z2342,Z3955,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u71 Z1175 71),(R u60 (R u52 Z2655 52) 60),Z4089,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u96 Z1580 96),Z3333,(R u71 Z330 71)⟩,⟨Z687,(R u37 (R u7 Z1973 7) 37),Z3837,Z687⟩,⟨Z928,Z2376,Z3985,Z928⟩,⟨(R (R Z1336 u89 89) u122 122),Z2784,Z4129,(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨Z459,(R u96 Z1644 96),Z3437,Z459⟩,⟨(R u71 Z739 71),(R (R Z2140 u44 44) u58 58),Z3900,(R u71 Z739 71)⟩,⟨(R Z1017 u88 88),Z2434,Z4009,(R Z1017 u88 88)⟩,⟨(R u96 Z1426 96),(R u120 Z2836 120),Z4153,(R u96 Z1426 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1518,(R u57 Z3123 57),(R u7 (R u1 Z99 1) 7)⟩,⟨Z546,(R Z1814 u97 97),Z3593,Z546⟩,⟨(R u96 Z800 96),Z2258,Z3938,(R u96 Z800 96)⟩,⟨Z1101,(R u121 (R u113 Z2532 113) 121),Z4045,Z1101⟩⟩,⟨⟨Z267,(R u96 Z1542 96),(R (R (R Z3259 u123 123) u125 125) u128 128),Z267⟩,⟨(R Z625 u5 5),(R u101 Z1901 101),Z3718,(R Z625 u5 5)⟩,⟨Z882,Z2359,Z3964,Z882⟩,⟨(R u57 Z1242 57),(R u60 (R u52 Z2667 52) 60),Z4106,(R u57 Z1242 57)⟩⟩,⟨⟨(R u7 Z339 7),(R u96 Z1584 96),Z3352,(R u7 Z339 7)⟩,⟨Z696,(R u101 (R u71 Z1999 71) 101),Z3866,Z696⟩,⟨Z947,Z2381,Z3991,Z947⟩,⟨Z1341,(R u120 Z2792 120),Z4135,Z1341⟩⟩,⟨⟨Z485,(R (R u96 (R Z1658 u88 88) 96) u128 128),Z3469,Z485⟩,⟨(R u71 Z746 71),(R Z2165 u105 105),Z3908,(R u71 Z746 71)⟩,⟨(R (R Z1022 u88 88) u116 116),Z2465,Z4015,(R (R Z1022 u88 88) u116 116)⟩,⟨(R u96 Z1437 96),Z2843,Z4161,(R u96 Z1437 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u96 Z1528 96),(R Z3183 u58 58),(R u71 (R u65 Z125 65) 71)⟩,⟨Z577,(R u52 Z1834 52),Z3645,Z577⟩,⟨(R u96 Z804 96),(R Z2273 u124 124),Z3942,(R u96 Z804 96)⟩,⟨(R Z1124 u88 88),(R (R Z2566 u49 49) u58 58),Z4055,(R Z1124 u88 88)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1553,(R u64 (R u60 Z3270 60) 64),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z646 u69 69) u73 73),(R u101 Z1933 101),Z3756,(R (R Z646 u69 69) u73 73)⟩,⟨Z899,Z2367,Z3974,Z899⟩,⟨Z1288,(R u101 Z2742 101),Z4112,Z1288⟩⟩,⟨⟨(R Z386 u88 88),(R u96 Z1589 96),Z3386,(R Z386 u88 88)⟩,⟨Z700,Z2055,Z3875,Z700⟩,⟨Z954,Z2411,Z3997,Z954⟩,⟨(R (R Z1365 u28 28) u59 59),Z2796,Z4141,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z1712,Z3563,(R (R Z491 u66 66) u73 73)⟩,⟨Z758,(R (R Z2191 u44 44) u59 59),Z3921,Z758⟩,⟨Z1032,Z2476,Z4022,Z1032⟩,⟨(R Z1494 u89 89),(R (R u120 (R Z2906 u116 116) 120) u128 128),(R Z1494 u89 89),(R Z1494 u89 89)⟩⟩⟩,⟨⟨⟨Z164,Z1534,(R (R (R Z3207 u122 122) u125 125) u128 128),Z164⟩,⟨Z593,(R Z1869 u116 116),Z3666,Z593⟩,⟨(R u1 Z823 1),(R u101 Z2311 101),Z3950,(R u1 Z823 1)⟩,⟨(R u7 Z1146 7),(R u52 Z2604 52),Z4059,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1568,Z3322,(R u71 Z320 71)⟩,⟨Z675,(R u101 Z1939 101),Z3823,Z675⟩,⟨(R Z915 u66 66),Z2371,Z3980,(R Z915 u66 66)⟩,⟨(R Z1313 u58 58),Z2773,Z4119,(R Z1313 u58 58)⟩⟩,⟨⟨Z443,Z1605,Z3422,Z443⟩,⟨(R u7 Z713 7),(R u57 Z2067 57),Z3881,(R u7 Z713 7)⟩,⟨Z969,Z2418,Z4001,Z969⟩,⟨(R (R Z1391 u89 89) u123 123),Z2806,Z4147,(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨Z499,Z1752,Z3569,Z499⟩,⟨(R Z782 u32 32),(R (R Z2217 u105 105) u123 123),Z3926,(R Z782 u32 32)⟩,⟨Z1060,(R Z2485 u128 128),Z4029,Z1060⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R u120 (R (R Z2911 u88 88) u116 116) 120) u128 128),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2305422 ok2305422)
