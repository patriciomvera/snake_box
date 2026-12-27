import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2264376 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16644374568) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 96218610196643) (lf 647239) (lf 7986798679)) (node (node (lf 1433745) (lf 131954818023496) (lf 1433745) (lf 1433745)) (lf 1062946280693907596) (lf 136903762043033) (lf 3522841)) (node (lf 118209782161559) (lf 31339772698647) (lf 843875) (lf 3424599)) (node (lf 12819095707) (lf 565315) (lf 925805) (lf 11543830572))) (node (node (node (lf 11074084997) (lf 100067638165556) (lf 11074084997) (lf 11074084997)) (lf 22542605918217) (lf 132505178579145) (lf 1711438235333132380)) (node (node (lf 11879456909) (lf 126458870415456) (lf 11879456909) (lf 11879456909)) (lf 12819226795) (lf 6510321755) (lf 3309873)) (node (lf 84628054252200188107210772) (lf 31339638497305) (lf 1603340847951675428) (lf 3457381)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 69826572574767) (lf 2031623))) (node (node (node (lf 22541666164741) (lf 109963377180726) (lf 22541666164741) (lf 22541666164741)) (lf 128104447402121) (lf 1531274456344330260) (lf 8657969249)) (node (lf 1677893651) (lf 132503030849709) (lf 69825498701911) (lf 3244349)) (node (lf 10404369013426501156891) (lf 368669) (lf 7584161895) (lf 3457393)) (node (lf 11208532131) (lf 119310502125705) (lf 62129856716849) (lf 126454038577176))) (node (node (node (lf 110512261243017) (lf 16644522042) (lf 110512261243017) (lf 110512261243017)) (lf 129205167022243) (lf 1777753) (lf 3227913)) (node (lf 99516339626117) (lf 3959857203) (lf 53332690051105) (lf 3195211)) (node (lf 990879889489035404) (lf 12819292319) (lf 136905372803241) (lf 3441021)) (node (lf 99517413499043) (lf 1925327) (lf 1007735) (lf 131951865233436)))) (node (node (node (node (lf 1597573) (lf 102266124582956) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 1695943) (lf 16712007896)) (node (node (lf 1433759) (lf 15034081376) (lf 1433759) (lf 1433759)) (lf 3288719399) (lf 136903761928345) (lf 3178785)) (node (lf 6715326495144419672198) (lf 93696104730989123407855638) (lf 7047241797) (lf 3359067)) (node (lf 14966841503) (lf 1614019) (lf 893005) (lf 12214919222))) (node (node (node (lf 13221666949) (lf 109963242962996) (lf 13221666949) (lf 13221666949)) (lf 57727112241161) (lf 132506252353681) (lf 115457138711704186634616894)) (node (node (lf 11879587985) (lf 131956831289446) (lf 11879587985) (lf 11879587985)) (lf 16040583343) (lf 794717) (lf 3473717)) (node (lf 88520954929301) (lf 104466155389082) (lf 108203214755541699262988326) (lf 3408231)) (node (lf 123705863938193) (lf 8486430125394151096454) (lf 132507192090855) (lf 85772107743256))) (node (node (node (lf 40134926016521) (lf 126456051843126) (lf 40134926016521) (lf 40134926016521)) (lf 1044928033423917192) (lf 103367511432038939215151126) (lf 3227907)) (node (lf 1946361877) (lf 11879686313) (lf 123710025195735) (lf 3350935)) (node (lf 120409073901723) (lf 34638576148511) (lf 62129454243881) (lf 3391859)) (node (lf 1351717) (lf 8560262142083443769540) (lf 111225898279995991730552880) (lf 92369446043676))) (node (node (node (lf 9887797112474236461060) (lf 15033983072) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 26941055131685) (lf 53332287348809) (lf 3162383)) (node (lf 810733704834072708) (lf 3691405347) (lf 106390194929471084095537184) (lf 3342667)) (node (lf 6375612447) (lf 105015911309487) (lf 1080992019110232232) (lf 3359103)) (node (lf 99517413499013) (lf 5436448837) (lf 1007715) (lf 98967321215016)))) (node (node (node (node (lf 1597587) (lf 11543371820) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 62128917192781) (lf 1007675)) (node (node (lf 1187857) (lf 2031695) (lf 1187857) (lf 1187857)) (lf 7449468971) (lf 1117015867454455960) (lf 3408169)) (node (lf 1253401) (lf 105015642742935) (lf 7315726405) (lf 3408225)) (node (lf 18143888220177) (lf 4899512325) (lf 131957302051020) (lf 13422362631))) (node (node (node (lf 188423) (lf 123157382692916) (lf 188423) (lf 188423)) (lf 89464347790445215167578120) (lf 745555) (lf 140203773386943)) (node (node (lf 1204243) (lf 139654083887216) (lf 1204243) (lf 1204243)) (lf 62125695688745) (lf 761933) (lf 3408183)) (node (lf 119307817394313) (lf 12550750362) (lf 128108608413863) (lf 3539303)) (node (lf 15100813465) (lf 40136939708425) (lf 140203773485287) (lf 100065759117336))) (node (node (node (lf 92918464454789) (lf 13087752250) (lf 92918464454789) (lf 92918464454789)) (lf 32438747488291) (lf 122610110881943) (lf 3326211)) (node (lf 3556941829) (lf 16174686381) (lf 140202833862815) (lf 3342663)) (node (lf 88521223397517) (lf 69823216672799) (lf 7047028777) (lf 3539315)) (node (lf 24741763391493) (lf 8560262142083443769480) (lf 132507057660081) (lf 102265050841116))) (node (node (node (lf 95118293082253) (lf 2031683) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292645) (lf 6510288921) (lf 3293455)) (node (lf 30238650343447) (lf 3825639461) (lf 123709890896033) (lf 3375445)) (node (lf 6375596055) (lf 140200551833759) (lf 16040960235) (lf 3506559)) (node (lf 1368103) (lf 14832771277) (lf 811059) (lf 13087604776)))) (node (node (node (node (lf 4630683653) (lf 126455380754476) (lf 4630683653) (lf 4630683653)) (lf 8486322024707295297670) (lf 62127843385361) (lf 8658051165)) (node (node (lf 5436088337) (lf 126458199326806) (lf 5436088337) (lf 5436088337)) (lf 11879702695) (lf 14967070875) (lf 3309867)) (node (lf 31338296188951) (lf 12282282134) (lf 1603340847951921220) (lf 3539297)) (node (lf 88521357631641) (lf 112163408068740) (lf 1957999) (lf 15033491552))) (node (node (node (lf 1237127) (lf 139650057355316) (lf 1237127) (lf 1237127)) (lf 97318121824421) (lf 6241689621) (lf 140203706269886)) (node (lf 10403094675) (lf 11215841098488869093392) (lf 123160135155916) (lf 3522871)) (node (lf 972865490711134344) (lf 483373) (lf 127558852591782) (lf 3342703)) (node (lf 2617548835) (lf 99135754527527676485877768) (lf 9372022478413690945710) (lf 109961363914776))) (node (node (node (lf 110512261111941) (lf 117660227125306) (lf 110512261111941) (lf 110512261111941)) (lf 102816082665643) (lf 999917878962077846) (lf 3482023)) (node (lf 99516339626131) (lf 132503030800529) (lf 9371954918371161129118) (lf 3457353)) (node (lf 121506572181645) (lf 12819325103) (lf 136904835915977) (lf 3219847)) (node (lf 3557138469) (lf 1679555) (lf 8892402629997261095088) (lf 13892812828))) (node (node (node (lf 918828891648401540) (lf 13893173320) (lf 918828891648401540) (lf 918828891648401540)) (lf 130303739076749) (lf 136904298930391) (lf 3277079)) (node (lf 100615582834835) (lf 12148056213) (lf 1013431976714764448) (lf 3490133)) (node (lf 10805829783) (lf 1556640) (lf 1941613) (lf 10470088732)) (node (lf 56628540153895) (lf 15906611405) (lf 2031796) (lf 117659019165736))))) (node (node (node (node (node (lf 1106053) (lf 139649252048936) (lf 1106053) (lf 1106053)) (lf 100616656707747) (lf 778319) (lf 7986798647)) (node (node (lf 1695889) (lf 16644636744) (lf 1695889) (lf 1695889)) (lf 1062944631225090188) (lf 136904298930377) (lf 3277083)) (node (lf 118208171532435) (lf 30239992635415) (lf 876643) (lf 3473751)) (node (lf 14966579355) (lf 581699) (lf 7584194605) (lf 12080021511))) (node (node (node (lf 13221568645) (lf 102266661453876) (lf 13221568645) (lf 13221568645)) (lf 57727112241189) (lf 132506252353737) (lf 2089087)) (node (node (lf 10805715081) (lf 131956428636256) (lf 10805715081) (lf 10805715081)) (lf 16040452267) (lf 53332555816989) (lf 3375413)) (node (lf 84628054252196339615170568) (lf 4228341803) (lf 1892455) (lf 3506533)) (node (lf 10805813401) (lf 98531217821735768159698950) (lf 69826438324327) (lf 2031751))) (node (node (node (lf 40133852209157) (lf 13893025846) (lf 40133852209157) (lf 40133852209157)) (lf 97318121808009) (lf 1531274456746983444) (lf 3162371)) (node (lf 1946329107) (lf 11879702697) (lf 69825498701855) (lf 3277117)) (node (lf 102815008792731) (lf 1423169371576303644) (lf 7047274569) (lf 3482023)) (node (lf 11476967587) (lf 128106595147913) (lf 62129722499121) (lf 131951596797976))) (node (node (node (lf 6198790635083801870468) (lf 139650460008506) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053937981860438178) (lf 6510288983) (lf 3326217)) (node (lf 702645114753925252) (lf 3557187619) (lf 53332690018385) (lf 3244363)) (node (lf 1302559) (lf 17114325175) (lf 132506789159081) (lf 3473789)) (node (lf 99517413531813) (lf 1794243) (lf 974947) (lf 16644276252)))) (node (node (node (node (lf 1204359) (lf 11543273516) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 1827023) (lf 1040507)) (node (node (lf 1695903) (lf 15436734566) (lf 1695903) (lf 1695903)) (lf 4228259887) (lf 1008925627905540248) (lf 3391779)) (node (lf 7895918115861830975622) (lf 93696104703966975552176150) (lf 7315677253) (lf 3391835)) (node (lf 1318945) (lf 1630403) (lf 892973) (lf 12482723847))) (node (node (node (lf 13221798021) (lf 12080242740) (lf 13221798021) (lf 13221798021)) (lf 57727112224777) (lf 8265082710607389065360) (lf 115457138711704186097745982)) (node (node (lf 14027071633) (lf 16644882534) (lf 14027071633) (lf 14027071633)) (lf 1450033) (lf 6510321693) (lf 3506485)) (node (lf 84122774184073) (lf 12752216234) (lf 108203214782563847118569510) (lf 3424615)) (node (lf 15100813469) (lf 8486466157489704943750) (lf 140203907735783) (lf 92369177608216))) (node (node (node (lf 40134926082057) (lf 131953610063926) (lf 40134926082057) (lf 40134926082057)) (lf 1044931881915957384) (lf 103367511405016791359471638) (lf 3252619)) (node (lf 1677893637) (lf 97318390276241) (lf 140202833862875) (lf 3547567)) (node (lf 981871590655615122) (lf 69823216705591) (lf 57731273269289) (lf 3424627)) (node (lf 24741763391523) (lf 7969930299079227113608) (lf 111225898279994892218925104) (lf 94568469331996))) (node (node (node (lf 9887797121271134814221) (lf 15436636262) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 3288703013) (lf 53332287348761) (lf 3211535)) (node (lf 810733705035423876) (lf 3691405331) (lf 106390194929471083827036192) (lf 3178833)) (node (lf 2080595991) (lf 105015911309471) (lf 1117020816129196200) (lf 3383707)) (node (lf 774711505958748292) (lf 6241787981) (lf 1007699) (lf 100066832859176)))) (node (node (node (node (lf 1597603) (lf 13892943916) (lf 1597603) (lf 1597603)) (lf 6715398561535624495238) (lf 53331750395921) (lf 8523833451)) (node (node (lf 2214731785) (lf 2031823) (lf 2214731785) (lf 2214731785)) (lf 4228243495) (lf 104576584825608357357961242) (lf 3457321)) (node (lf 18143619768341) (lf 104465886920854) (lf 7315726373) (lf 3440993)) (node (lf 53328528777241) (lf 630853) (lf 131957302050988) (lf 13422878792))) (node (node (node (lf 319495) (lf 126455917625396) (lf 319495) (lf 319495)) (lf 89464347826474012186542088) (lf 679955) (lf 17114710238)) (node (node (lf 3422724115) (lf 17047683198) (lf 3422724115) (lf 3422724115)) (lf 26941055115281) (lf 761885) (lf 3424567)) (node (lf 720660063086346376) (lf 3959857197) (lf 130857454854342) (lf 3359083)) (node (lf 15100813457) (lf 44535120437257) (lf 140203773452463) (lf 102264782405656))) (node (node (node (lf 110510650499205) (lf 109963645616186) (lf 110510650499205) (lf 110510650499205)) (lf 10994736881380318609451) (lf 119311441649815) (lf 3350935)) (node (lf 83417800140907063963435012) (lf 132503030833297) (lf 140202699612375) (lf 3375433)) (node (lf 121506840682651) (lf 11732412989545260630046) (lf 136905372803303) (lf 3252619)) (node (lf 3020234789) (lf 8560262142083443753096) (lf 132506789224625) (lf 13087506460))) (node (node (node (lf 95118293049477) (lf 2031811) (lf 95118293049477) (lf 95118293049477)) (lf 97318390292621) (lf 5973286937) (lf 3326223)) (node (lf 47832447000599) (lf 3825639445) (lf 123709622460577) (lf 3391829)) (node (lf 6375858207) (lf 9371806279240076607646) (lf 15906726059) (lf 3539327)) (node (lf 30239321546787) (lf 15906513101) (lf 679987) (lf 109962437656616)))) (node (node (node (node (lf 78582687194285503361908741) (lf 131952938975276) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1384489) (lf 62128917192721) (lf 1007725)) (node (node (lf 5436219409) (lf 131955757547606) (lf 5436219409) (lf 5436219409)) (lf 12819243183) (lf 122060556427418) (lf 3326251)) (node (lf 31338296188949) (lf 31339772813353) (lf 1603340847951921188) (lf 3375461)) (node (lf 10805829789) (lf 1630279) (lf 69826572574827) (lf 15436144742))) (node (node (node (lf 1368199) (lf 102266795671606) (lf 1368199) (lf 1368199)) (lf 92919941079177) (lf 1531274456747098180) (lf 8658083953)) (node (lf 10403111059) (lf 11216124826914795126800) (lf 121510666272924) (lf 3359035)) (node (lf 972865490711117960) (lf 483357) (lf 1071984270166769830) (lf 3375473)) (node (lf 6644097059) (lf 99135754527527676485861384) (lf 1974385) (lf 13892780056))) (node (node (node (lf 92919001391241) (lf 123157785346106) (lf 92919001391241) (lf 92919001391241)) (lf 102815948431523) (lf 122060287959190) (lf 3514795)) (node (lf 86321931657349) (lf 16174686353) (lf 9371950412022486253726) (lf 3490121)) (node (lf 720662262378037388) (lf 12819325087) (lf 136904835915945) (lf 3375485)) (node (lf 3557072901) (lf 1794253) (lf 1085498367919390896) (lf 117658213859356))) (node (node (node (lf 9961593105864873607174) (lf 117661166649416) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 792728653582860428) (lf 123709622509721) (lf 3375385)) (node (lf 118207768879251) (lf 12148048020) (lf 1013431976714698912) (lf 3539285)) (node (lf 12819112095) (lf 12752126112) (lf 7584194667) (lf 11274616839)) (node (lf 56628540137507) (lf 14832738445) (lf 8523800679) (lf 123156577386536))))) (node (node (node (node (node (lf 1204357) (lf 98967589650476) (lf 1204357) (lf 1204357)) (lf 127004935774371) (lf 909391) (lf 7986667575)) (node (node (lf 1302663) (lf 139651399532616) (lf 1302663) (lf 1302663)) (lf 1062946280693858444) (lf 123709622395033) (lf 3326235)) (node (lf 118209782145171) (lf 93694038668630720082395158) (lf 811043) (lf 3490135)) (node (lf 12819095703) (lf 680003) (lf 7584194637) (lf 12080701492))) (node (node (node (lf 11074117765) (lf 12080144436) (lf 11074117765) (lf 11074117765)) (lf 31339370061863) (lf 123709085524113) (lf 115457138711704186634747998)) (node (node (lf 11879456905) (lf 16644833376) (lf 11879456905) (lf 11879456905)) (lf 12819226791) (lf 761947) (lf 3391797)) (node (lf 84628054252200188107210760) (lf 94905178124557991190806554) (lf 108203214782563847118798918) (lf 3539301)) (node (lf 123705863938201) (lf 127008023060679) (lf 69826438291503) (lf 17046683655))) (node (node (node (lf 22541666230281) (lf 117659958689846) (lf 22541666230281) (lf 22541666230281)) (lf 792726454291169416) (lf 1761367) (lf 3187075)) (node (lf 3556941843) (lf 132503030849705) (lf 69825364451415) (lf 3326269)) (node (lf 102814874558611) (lf 1564735) (lf 7047274537) (lf 3539313)) (node (lf 11476983971) (lf 119311039013001) (lf 111225898279995991999184976) (lf 16644243480))) (node (node (node (lf 7379382255801213173892) (lf 13423370312) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053944579064422562) (lf 5973401673) (lf 3195149)) (node (lf 810733705035423890) (lf 3557187603) (lf 53332689952801) (lf 3260747)) (node (lf 2214846487) (lf 17114325167) (lf 136904835670185) (lf 3506557)) (node (lf 95119098552453) (lf 1925339) (lf 974931) (lf 139648446742556)))) (node (node (node (node (lf 1335431) (lf 13087637548) (lf 1335431) (lf 1335431)) (lf 127005338427555) (lf 1958095) (lf 1007723)) (node (node (lf 1695919) (lf 16107044943) (lf 1695919) (lf 1695919)) (lf 7449485359) (lf 1117015867454570648) (lf 3309863)) (node (lf 7896026205551489900678) (lf 93696104730989123407757334) (lf 7315677221) (lf 3318163)) (node (lf 18144022470681) (lf 1613893) (lf 132507057873069) (lf 12483354682))) (node (node (node (lf 1105927) (lf 13893009460) (lf 1105927) (lf 1105927)) (lf 31339370061833) (lf 8855446076609906966672) (lf 115457138711701987074490430)) (node (node (lf 14027202705) (lf 139653412798566) (lf 14027202705) (lf 14027202705)) (lf 26941189365801) (lf 6510321741) (lf 3522869)) (node (lf 119307817394327) (lf 12752216218) (lf 131407277777095) (lf 3457383)) (node (lf 10805780625) (lf 1646665) (lf 132507192058031) (lf 94568200896536))) (node (node (node (lf 79791760533807327459983364) (lf 16644489270) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1044931881915941000) (lf 103367511432038939215052822) (lf 3260675)) (node (lf 3556974613) (lf 132503030833321) (lf 140202833862871) (lf 3211591)) (node (lf 1286173) (lf 69823216705567) (lf 7584161865) (lf 3473779)) (node (lf 2751766563) (lf 8560226109437932765320) (lf 132507192074417) (lf 98966515908636))) (node (node (node (lf 86321394720901) (lf 16107044931) (lf 86321394720901) (lf 86321394720901)) (lf 7315234853) (lf 48934106505241) (lf 3244303)) (node (lf 1237015) (lf 1482805) (lf 106390194929469984315408416) (lf 3244369)) (node (lf 6375596059) (lf 140200551866543) (lf 1117024664621220008) (lf 3408255)) (node (lf 810740302977712260) (lf 6241755205) (lf 1007667) (lf 102265856147496)))) (node (node (node (node (lf 873787397950718084) (lf 117659287601196) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486285992611741450374) (lf 62128917192777) (lf 8523833435)) (node (node (lf 3288473609) (lf 17047347326) (lf 3288473609) (lf 3288473609)) (lf 7449468967) (lf 14967087323) (lf 3506473)) (node (lf 13745439023113) (lf 12752183462) (lf 7046996005) (lf 3490145)) (node (lf 53328528744465) (lf 565253) (lf 130307833036972) (lf 1105999))) (node (node (node (lf 581639) (lf 131953475846196) (lf 581639) (lf 581639)) (lf 89464347826477860678582280) (lf 6241804309) (lf 17114710206)) (node (lf 82814444134824463330082835) (lf 62125695672361) (lf 123709890977949) (lf 3473719)) (node (lf 972865490711134356) (lf 3959857181) (lf 130857454854310) (lf 3211631)) (node (lf 8264866511433774596240) (lf 99135754527527676485877828) (lf 8855513644349823500462) (lf 10201096216))) (node (node (node (lf 92919001325701) (lf 12482895930) (lf 92919001325701) (lf 92919001325701)) (lf 10994736881380318601250) (lf 122609976533143) (lf 3449251)) (node (lf 86321931657363) (lf 11879653521) (lf 140202699579551) (lf 3408201)) (node (lf 86322065875085) (lf 11732696719070832476190) (lf 132506789404873) (lf 3449251)) (node (lf 3557105701) (lf 12175328519692063703106) (lf 1085498367919587536) (lf 109961632350236))) (node (node (node (lf 112711552966797) (lf 17046683715) (lf 112711552966797) (lf 112711552966797)) (lf 95119232770189) (lf 53332287234073) (lf 3358995)) (node (lf 84023517438318590189256710) (lf 3557072917) (lf 1013431976714764496) (lf 3424597)) (node (lf 86441664369572614550798358) (lf 12752126112) (lf 16040943787) (lf 10201653272)) (node (lf 30239724216359) (lf 14832738501) (lf 13651140118577370775602) (lf 11274936360)))) (node (node (node (node (lf 9463472261) (lf 16644407340) (lf 9463472261) (lf 9463472261)) (lf 26940786663461) (lf 101553901283135817486237712) (lf 1007709)) (node (node (lf 9731940489) (lf 16644751446) (lf 9731940489) (lf 9731940489)) (lf 16040468655) (lf 1810525) (lf 3522861)) (node (lf 31337759285257) (lf 31339772813337) (lf 1603338648525766692) (lf 3391845)) (node (lf 10805829785) (lf 56630687899719) (lf 69826572574823) (lf 16107044871))) (node (node (node (lf 1630343) (lf 12214362166) (lf 1630343) (lf 1630343)) (lf 128104447402149) (lf 1531274456747098132) (lf 8658083937)) (node (lf 84672462880915) (lf 97318524526761) (lf 1826911) (lf 3391803)) (node (lf 1269787) (lf 434221) (lf 130857387475110) (lf 3408241)) (node (lf 3422904355) (lf 119311039013063) (lf 62129856946257) (lf 117657945423896))) (node (node (node (lf 110511187435657) (lf 126456320278586) (lf 110511187435657) (lf 110511187435657)) (lf 129205167038635) (lf 118761685827734) (lf 3547567)) (node (lf 99516339658901) (lf 8855234388183685070992) (lf 1843297) (lf 3539273)) (node (lf 990879889489084564) (lf 17114325179) (lf 128108608430249) (lf 3391869)) (node (lf 95119098552483) (lf 1925325) (lf 1085498367650955440) (lf 123155772080156))) (node (node (node (lf 1187975) (lf 123158724870216) (lf 1187975) (lf 1187975)) (lf 1062946280693907620) (lf 136903762043081) (lf 3408153)) (node (lf 100615985504407) (lf 1499191) (lf 1013431976446263456) (lf 3359063)) (node (lf 14966595743) (lf 12752126112) (lf 893035) (lf 11275395112)) (node (lf 56628540203047) (lf 8707854109071898083468) (lf 8523800663) (lf 126455112319016))))) (node (node (node (node (node (lf 1335429) (lf 100067101294636) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 1712335) (lf 16712016089)) (node (node (lf 1433735) (lf 14362992726) (lf 1433735) (lf 1433735)) (lf 1433647) (lf 136904298930329) (lf 3522847)) (node (lf 118209782210711) (lf 93696104730989123407855654) (lf 7181492323) (lf 3539287)) (node (lf 14966579351) (lf 811075) (lf 7584194605) (lf 12214255623))) (node (node (node (lf 11074183301) (lf 13087703092) (lf 11074183301) (lf 11074183301)) (lf 57728185999399) (lf 132505178546321) (lf 115457138711704186634747966)) (node (node (lf 14026940553) (lf 139653010145376) (lf 14026940553) (lf 14026940553)) (lf 16040452263) (lf 6510321741) (lf 3424565)) (node (lf 84628054252200188107194376) (lf 105015911211163) (lf 108203214782563847118798886) (lf 3359079)) (node (lf 10805813393) (lf 7896134315035445444742) (lf 110620845065368920025317422) (lf 17046757502))) (node (node (node (lf 40133852274697) (lf 123157516910646) (lf 40133852274697) (lf 40133852274697)) (lf 1044931881915957412) (lf 103367511432038939215151174) (lf 3195139)) (node (lf 29139004497941) (lf 16174686383) (lf 69825364418591) (lf 3277119)) (node (lf 120409073885339) (lf 34638576148527) (lf 62129454243913) (lf 3359091)) (node (lf 93469629776035) (lf 128107132035209) (lf 111225898279995991999184944) (lf 139648178307096))) (node (node (node (lf 7379454313395251101828) (lf 14362894422) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1417261) (lf 5973401625) (lf 3326221)) (node (lf 810731505810817156) (lf 3959873587) (lf 106390194929471084095537232) (lf 3293515)) (node (lf 4228128799) (lf 17114325151) (lf 1117024664621465800) (lf 3539325)) (node (lf 99517145063557) (lf 1053962173398220994) (lf 974899) (lf 94569274638376)))) (node (node (node (node (lf 1335443) (lf 109962706092076) (lf 1335443) (lf 1335443)) (lf 127005875298467) (lf 1712209) (lf 1007707)) (node (node (lf 927837191354318982) (lf 16107823216) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243499) (lf 1117012018962432152) (lf 3375401)) (node (lf 7896026205551422750854) (lf 93696104730988573316399126) (lf 6644342821) (lf 3375457)) (node (lf 53328528793625) (lf 598085) (lf 132507057627309) (lf 1105987))) (node (node (node (lf 73735) (lf 117659824472116) (lf 73735) (lf 73735)) (lf 89464347826477860678582308) (lf 712787) (lf 115457101795695841518534718)) (node (node (lf 7674638256168252833928) (lf 16644964464) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688749) (lf 6510321693) (lf 3359031)) (node (lf 88520954912905) (lf 104466155389082) (lf 131407277777063) (lf 3506535)) (node (lf 123705863905425) (lf 44535120453701) (lf 140203907735727) (lf 98966247473176))) (node (node (node (lf 79791760605864921497911300) (lf 139650191573046) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1400875) (lf 122610110881991) (lf 3285391)) (node (lf 3557007381) (lf 11879686289) (lf 123710025162911) (lf 3227975)) (node (lf 88521223397525) (lf 69823216672815) (lf 7584161833) (lf 3506547)) (node (lf 3557072931) (lf 8560262138234951729288) (lf 132507057856689) (lf 100066027552796))) (node (node (node (lf 95117487743109) (lf 16107724912) (lf 95117487743109) (lf 95117487743109)) (lf 90673421184014633310388236) (lf 6510288969) (lf 3260687)) (node (lf 30238247673875) (lf 3825639475) (lf 123710025179297) (lf 3342673)) (node (lf 4228112407) (lf 140200551833775) (lf 109412288176133265261609002) (lf 3441023)) (node (lf 810742502000967812) (lf 14027432133) (lf 811091) (lf 11274838056)))) (node (node (node (node (lf 2483101701) (lf 123156845821996) (lf 2483101701) (lf 2483101701)) (lf 8486322024707362447494) (lf 53331750363153) (lf 8523833403)) (node (node (lf 5435957257) (lf 123159664394326) (lf 5435957257) (lf 5435957257)) (lf 7449600047) (lf 14832853147) (lf 3522857)) (node (lf 31337759301653) (lf 12752183446) (lf 7315431461) (lf 3514795)) (node (lf 10625756950164884652048) (lf 112713432342661) (lf 131957301805228) (lf 14362402902))) (node (node (node (lf 1122439) (lf 16644472884) (lf 1122439) (lf 1122439)) (lf 89464347826477860678565896) (lf 5570600981) (lf 17114579134)) (node (lf 10134659219) (lf 62125695639569) (lf 123709890863261) (lf 3506487)) (node (lf 972861642219094152) (lf 483381) (lf 1071984270166769830) (lf 3285391)) (node (lf 1335331) (lf 99135754527523827993837576) (lf 9372026984762365821102) (lf 13087473688))) (node (node (node (lf 110511187370117) (lf 13893058618) (lf 110511187370117) (lf 110511187370117)) (lf 96218878664867) (lf 122060287959238) (lf 3457285)) (node (lf 99516071190675) (lf 16174686377) (lf 8265145767599913156766) (lf 3424585)) (node (lf 88521223348365) (lf 12819325111) (lf 132506789404841) (lf 3187075)) (node (lf 2751766533) (lf 1695949) (lf 1085498367919587504) (lf 10469629980))) (node (node (node (lf 918820095555379332) (lf 17047249022) (lf 918820095555379332) (lf 918820095555379332)) (lf 130303739125925) (lf 123709622509769) (lf 3178773)) (node (lf 87421443301523) (lf 11363446580124630417428) (lf 8302034753247350751392) (lf 3473749)) (node (lf 10805829787) (lf 1556656) (lf 130857723322538) (lf 10469212167)) (node (lf 56628003282983) (lf 15906480325) (lf 2039989) (lf 13892911144)))) (node (node (node (node (lf 10000343173) (lf 139649520484396) (lf 10000343173) (lf 10000343173)) (lf 31338833174565) (lf 123709085556937) (lf 1056861)) (node (node (lf 10805715085) (lf 139652339056726) (lf 10805715085) (lf 10805715085)) (lf 11745452199) (lf 6510321755) (lf 3178801)) (node (lf 84628054144109948558278664) (lf 31339772715033) (lf 1603340847549022244) (lf 3424613)) (node (lf 15100813471) (lf 98530627489893313900199942) (lf 62129856897071) (lf 16107233392))) (node (node (node (lf 1122313) (lf 13087719478) (lf 1122313) (lf 1122313)) (lf 128104984289447) (lf 1531272257321074708) (lf 70927023743073)) (node (lf 1220629) (lf 11879702701) (lf 69825498701915) (lf 3195197)) (node (lf 10404368998033204142098) (lf 434205) (lf 1908841) (lf 3441009)) (node (lf 87650737709102135901454371) (lf 128107132035271) (lf 62129856946225) (lf 123155503644696))) (node (node (node (lf 110512261177481) (lf 131953878499386) (lf 110512261177481) (lf 110512261177481)) (lf 102816082649251) (lf 122060220711062) (lf 3178761)) (node (lf 99516071190661) (lf 3691421747) (lf 53332690051153) (lf 3162443)) (node (lf 990879889489084556) (lf 12819292335) (lf 136905372803273) (lf 3416479)) (node (lf 99517145063587) (lf 1794255) (lf 1085497268139327664) (lf 126454307012636))) (node (node (node (lf 1302673) (lf 126457259802696) (lf 1302673) (lf 1302673)) (lf 8707655931444491223180) (lf 119311441666201) (lf 3490073)) (node (lf 118208171548823) (lf 34638441930775) (lf 1013430876934635680) (lf 3408215)) (node (lf 10671579287) (lf 1441952) (lf 7315742765) (lf 11543085063)) (node (lf 88859811084653856798556166) (lf 663631) (lf 8523800631) (lf 131952670539816))))))
set_option maxRecDepth 524288 in
private def p2264376 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xadc1aa86c78d8e01ea337c7370cdd297631081c90af20a1252dc5790c41296616881a711bd295e16f89a0892f125c1964a5590b6218c260885891bf109c46f4a398c1618a2514ca2914710e661c4839894a70d741bd4a518aaa16ac2ee4a4f83160dea25dc14d097529364ae808f057e0dea525c0d501ee04d2349c2f70d2608ba524c3450655291e2f784370a39291607d845a948710bc21e4a41881a102429d4955862e0c5407e8954947f040409a4a3d945a0c5251dc207062928e62ee85df07f215c41f34a37804e03a251ac185011d28ce076844894630fd41f883c8945f166447c4a2d86c20d7c0474a2b899a115a514c38907160f224c9c95d1325289e16a892a944b03f418b48c387ba230a511c40d080e1772510c5eb0875287e16a808e943b10bc2254a1b841216cc29a4a198aea098a50bc1dd040a285612d81c6942708242d6853494230b64507c05f049528362d585550a69282e305863d0c51282603881a102c1190e3ab86430001281e0c584ec940b03b42254a0381de048a330c7530cc12806244856500c20f4a4ffc5ab0a6527f61da84470e031bf4369465589d2195438049fb915a180c42749f9913e1814427412f8146007c097806493ef1c9c3ad48ef8e4e1a3a374c6e907a91a9623880cd0952049c47786a493eb14042a2899d138a146a4f9c417077124ce18c8317054a24ca4f8c45b0782117a4f7c42f08ca0e3c21f89ed926e14624f5c061079d27a6254843c93cf157c4f2c4830c11278e2f5843c93c303c4077864a93bf07544e1c2df05ed1bce1c789c28d4b1a94379892f85ee17cc21e4693925e1a4a4eec2031211276e0798605061127661ad832982860ca24ebc39d0a511a7e16782bf011d0ae615c869f00f527563408518928f064c27647218c421a064a387208cbb1974340466b8cd601ea4e9c39d13a3140429249cf868a0df232cc6590d2527361058314935b03244d649cb83e20e6c29c49c9820a0c62371c6e307a9271e47786f2938b1c7434849c38a0214624e0c10108b913862708120937f0e3c2a68520937b00fc11b49bb895626d24dcc51d0bde10fa4dac46f136926de1c78924936b0e3c22149b382020c5a4d8c345062926b60c989ac935f11cc4d6c04b024d26ae066843e93530aac1ba49a78ac6177a372c2030629193e1ea864f0dc9269603a8284868f07d41a3830684cb0a7c0e282648cff1c5c33f49a382020c624d0c60303f20c1a4cfc081059e0dcc1be48db86ee0dfc1b388da933b15140fc822e933707e42a582328dfb1dac37e499986ae0cb24cbc1ad05aa0df2363c66f0e6e1b1a4cac17d0152023a4c9c4d10c71264607e808e931f23343ad42c5858a023a4c6c20b0a71262e16d82c7011d2626213808e8dbf02a414e808e8c8b191436f83d4930f1674260862a930b140428d4983885e1122316c1f1041622ac28085fb0a4d18ae31685e10c5526062f385ed0c5125fe0ea883692fb0a9c14e824a92f71d8437ac7550de925e6164896692ef17fc1a5830892eb0da4047836b82860dac196436984b20da24b9c1ab06f925c6152824a92df16742e2496d874a117a4b5c6e107a90da61b4832a92d3133431b496783ba091249cc359127125962608628929b05dc196833102f625324b1c565129d25860d1813292bf0de44aec36506ce023a4adc24b038209324acc641095213b24abc357062d2556103808e92a723b421f495184b609f24a7c4890c112536150808e859b078c166824c92970e9422e4949919e14a24a3c7430ec5251616481e30499250e1018318928306c42438138927f0d8c31a493d802a24ee1c4838b079d24e61ad808e926f1c843a186f6926b0a6c499c17b011d24c61618207049524be32c86a8925b0824047492b8586023a494c73d0e3b1d7c38e492786ba0cb21f7c3d1079e0fbc1cc46558caa1c4a492c42f087d248e28087c092430e9429c4907920e1bca48fc2c903c6091248ec2c904891c7e3aa871e90a321443c6801492370b5c1254919891211fc44e491785ae177248ac7690e1d244e466868e9223060c0a5490f869618a2357c6af0ed619ea486c07b07aa19ac3ac86e09217061c31b4909862a0c640c2810a8e2b1c5c38a475d8eba241e3af8710920b234c39e49038ed21cea395c7550e551ae632e86b88ed31dac3b4490181e621ea47fc17f0176042247ec59d0b8d23ee26084e891f312f431248f78ede1ace3aa86b291eb1124479c76f11e31d5438046ad8cba1ab2477c75f0cf923b632d86aa91d7072412648c186c6230246bc8d711051d1e3a385f491d30b5c0ce837c8cbf01ec02786690eae197a473c1430659239624e862091c701c414246738da2194e03d86530ce5238625784e891bf01c405748dd838a086246dc1a7011d23660cf81b3011d23061b382d71182023a46bc63706ba214c2fb83371051230602d88c091ab0d8c31b46f9890221ea32dc65b0df1234e3af875c91a3180c28081d303f2146c29388cf8e361c9e3b58726919b1dac357464b800201ec32387590cd51926000864b0c91232e35488c98e861c82463c75f0de5231600083d50c921d4c37148c387ca12ea460c24b049a070410c46a78caa1a9a45fc42905b2177245ec75f0d491a7e33487570d3d22ee19382809173214c1c7843a916f1814079846b089522d60fe859f0a4d) (q (ReplayFast.packedGroup 6 0x59c0b48628832f19a40cb4ae7880a100c312434d8c2e130c1a64ae583d20bea571c3611315219e06681d510cd2b8610a8adf801e042a56ec48315b715643044ad993160dea56bc59d0bf618922bdc57b0a06146a56ac431093e10f2569c59b0af6171a1a6c34d0c512b462fe889c959f240c2e34acd897a1122565c51d0e4a1c8c356865b05ee17cc4d54ac986fe0de41b0869e958f1564280885c958b114c18c486788e62a42018c00910cd00be018802f02452ace559845c95870e6c2cc853285c71b3c171839f05ee149455ec6d90d511bae28085450a35191620e86450dd5253606484ab157a2532560c71d0da92afe1c786f71192147255ec67d118e26d255dc1d30a352ae618a8319030a02dc0854ab78dfa19ea55ac9290b8d2ace08384d908ad2ac623880c9095610f2557c2a504292ab630b89649557003c00380e29553185c54e4aa78a6614e415384da954b1894479844695470e3c28e4aa1893e129c3744a9f897a103c27d49658bfa259254ec5fb0b3a189a54dc60303f2151454a4a998a662a5e227863289c303cc21784710d461aac37e867f0cb6138254ac5010a51138636384e108792a4e2cc8534952315441c789b89507075417b4869801221a2525c5590a69257e1bf82cf12bd209e00488268eab1d5417b497f92fe0bda514c4bf09862432512c045032a049a05ac43301de02d2509c433087925ae1d285590a6524ee2ff81f50b420c1c47b86269183038406c874090ef160c4df487388222432437c551150521ae1a585ff05ce0c7c4bb880d060d21a6009801110a1219e00980110e1920360fa880c85bb02b416e486593b61b1c1a2883f897a18da413c01300221d02406c1f313590e461c884428feb1adc382844a8fe30ad42e547d383e6072c1194401880219cc1d147b783a608da3bcc5ff060d1dae3fa87ef0c951d7e0bf80bb021d1d661ab8375144a1a7a3aac8bd0d610b960a3899885c70b8c172864886530afc16783288ea716043ff432992720ca4047475183aa1f223a7c2df060d1d361b288c08e97021449d46c78c0a1b1a00ac79f00291d263cc874a8e871dd43a447418f461d0a39bc7890e811cce3c287368e5b1e5c39947178f361cb2386c7790e2d1c2e3d3870c8e131df438546c98f021c222dbc7930d910f9e01d85b6871710241c543a788120e9a1d4c40907510e8e20083a2874310041d0439f88020e7a1d1c38307450e861c183a0873f0e0c1cf401380260f9a004c00907cd004600883e6802b21bc00a474b90d200523a4c7b700291d0e43980148e8320fc00a4737904e0052399c86700291cb643580148e2f1f4c00a470d90ee0052385c7f100291c2640680148d93219400a43e387c600521ecc3d900290e261c480148ca31b2432846c58d921b1234dc6c90d351a1636486848ccf1b2433346638d92198a1eac70d07a901ee386807a80031cdc00046cf8ea61b3a365c75912d5191e3ac86468d7f1d6435f46658eb219920bac6cb02e91a5e36586968d3b1b2c34e46718eaa19c236bc7550dad19b63af866c8caf1d7c32b41bf8ebe06fa35ec75f0d791c1638b87048db71c5c36d401b8e86006a373c7430e811b663a1872c8d171d0c36c456f8ed615ba249c76b092502d63b580b48beb1d342fa46878e9e17d233ac7510be919c63a585f48cdb1d242fa456f8e6615ba249c7090925195e385849287ab1b9c1ea41bf8d1606fa0bac68702e902d633a80b480f719c403d464d8cda01ea00dc6570035000632680008ca3194400043af88d20eba4dec2f3137927865118a28935b00c44f0499f80fe267a370c4050dc1253623789ac9277022c4a643ef92760fba468c54511a1197e017865e8d8f119c36349878c7e261a45ac603116906660cc8a4a9423158c508497785ce25da0ffc03303fd10761ff841c8b4f10142d3404f805e013a026c02f00990e8e01a83a2874300d41d0439f806a0e7a07ac03101e926562ab8a128dbf103436f48dd88162652033c03700cd018e01b806280cb00dc032442b880e10aa216c4070859042e01c810a821f00e4087410980720422086c039021916de14f88dc842f00ec10b4215807608522dac40d0b69084e01d8212843300ec10c44d98816136226dc40d0b6d135e20584da8757102c26b438b87160eaa1d3c38b074d16e620685b887530e2c1d44a1985462862097c037025d23fe01c88fe8b93257426886390b9213ea547c59d151b14042934a8b86c60df2544c4cd09f127ae1d285328d8f10bc07984488cf30e944f5466f8cf219bc03d42b18c4e171c15886250b8e05cc15b83538d8e0d4a543c0f310b1191e3238000950b01441224a83871e0eda540c1f904651aee3b586ba926b02a449a4a7f820a0c5a3a3c76b0e8d0b0616982c1011d237e12d832a8e6b017446f46e187aa169c37087590e6929f6154808e94f70c9c13d4a79897a115a53bc107062d29d618a820711b129ce1fc83fb050129c60f28244937b02fc17a89bd02750c4e01c803b062529be030813a94db09741954a6b83aa1eaa344c68914a529a619f83370fa1299e0a5832c94b7296c13e4a6585920dfa531c4c7098a24323abca4708751a261ae88e7131519a6334807a875f139c1d784468cd319a43ab868894c3020403f83728b6316c431a45c9881e16642e44a5f8816101c27e43558562) (ReplayFast.packedGroup 6 0x1da4393885d0bf6182c31d859d0c4a2e1453c421d8c1214fc120846708c611943d9885b10a606c42af85590aca217c42e87ed0b02140430081d50a361c6c39383c7093a174c431863b0439174e1b1893f062a166457a42418c12215c3c68acd10b6090424e84b30fa206ac27f8abf10be174c2148a2d12e52afe120849d09661f440d584ff081e10bc304853f0b022e8c3f681d5158e1c8c36d865b078e214c1c783bb135610fc01f87b3017e04ea1e3c4ff10ae1e342128b1c848310bc30488570f1a2afc42f858117461fb40ea8ac70e361c8c37e865b117210f42ac80bf019e033442e87d10f6618040d18241027603b41e38b5113052e8e2b2855b10a62d9e5b3885c957f14fc4f385610aa62afa566c53f09522b3442f85610aa6157c55fc7ed10ba214c5b181d50a022afa566c8570f1a160456686f711922b1c0ea8a6912561fb2566c4a9085e2e4445c8acd0f6528fe05f80cf019a1f443d981a3147d2e862a781d5045d2e6e2d0859b12192e4621780cd13d12c9e011802b049114ee2ad853a96432c9c1dd411d8b020e3c2a68b17023a2c824acc581082a1bcc4ac87150e450ebe38a83af08751d76310875d09cd27462a085fb0b3a2742547c541151d274e2fe859d13a52b362ac885d17362b345c844e1863e1382566c2fd0c8218042c085010aca1fb429f878b10aa2e6c0768b9f0e361c7c37e87690e7e2e844318363085e118c56686369743167430582b0973f146c0ea8b9d8bee208a5cdc5230b76215c3c682418c0e0c5c18c8a2d035a04e4120805d0ad10f0e1e181ad02712e6658f836303362e5e34f837689d710542754b9588ba115c0c380b702110fd61fa839896f71adc35987050ede2dea47ac31506320d1407688f50c552e4e1c5847d0751241e483843a8a4b0ed429287270da52e460808858971f03b409c4b8d855609125c5c5ef0a492e2630a8624970f1cac3b78624970b217429f839b13a121ce20d8872970703cc5c0c46b13b617cc2244b7f8bde147a5bec5df0baa0a742dc46eb83aa1baa5bdc4490bd625925bcc5f30bca29325b9c5430a022dca5bbc4bd0c652dd62c185c696e71bfc381871d0d161b6428e83b7044214a25b8c5250e5e1cac382876f088e25be2f58b3881d718fc4b740e581ca0014075492b96de2c74516819b12560dda5b7c1a705aa0dfa357c30b0d5e048a5b6c8c70dfd138606684e113bd2dae32d86b696cf150c280842f08ca2d9c1c7849d0a322da649b843a96cf11941ce8601085e14041c789ef0a321c6c39186fd0db6112c22383b5076e12f4207811509ea121c3d94ac78a7e26fc28d8ac710a52d96066895296c710bc429846511712d862a481f90b3a0c2c5a4852696bf064c0904b3d967a18ca5aec2a5054e18d25adc5e5085e10cc29486470d9a0e7a5acc42107f92d5e1c78551136a2d5649b852096a7076c17b4b2b828a0cb216cc9db16561b1a162c2d9058929d653a837c945711e422b492588f228aa2dec38f0a0211cc300839d13de249437886f70e4e1a2c29285bd07692b2e55a851892a70c840ea8acb0be217bc4a982f696a312f427e4b4f873e1b3c3714acb83aa2b2a5a6c5270a4a07dc339c673073d2d2e0bc810896931b6435a4b478bda189a4c8ca2d062a0c5c108899084c309840e34b4585d20bac3234b438b5e133446c84fc8cab11c432a86c696471054239804b0b022c8c1c785e90a322b041dd49038c4a240c2e24b3f8ab2217428085810a7e08744318b3f0e36232446687270ec618842f68b41163e20ea5a0c31f0c0607e4293859915e60c1a59fc8570f1a2cd44af8808843b182c29f855910ba160428086210eb61d843b187270e3e1b9c10e851a8e0313e427f84bd081e111c38083b8967b16642924b3b85a20dea59cc5fd09821892561c5fd0dfa1da42238ac30c492cde168837e966b162c55d4b338a7214cc598c2a704252cbe21f89c7938e048a596c423090613fa595c7050d6d2ca62178467095218843ad87610eca1bf437a8715087a044c0668838924b119c4924b1788e212a458b8620964f1a2c37b4a4388ce290a592c471083606544ac4ab3874a14cc29c8ab3054e0f9426d4b2388e216042a7804b071e2c82089c4a9085e17f426089e90892044c2744b218952105431083bb0dae1d8210ec59d0bf6171c10e8526963f0d8c1bc4b1d945a0de258dc8290ab220ca58cc47113d12a7e1bc837f068a0aac54f4aa985ce0d2c4d088f715512c5e3b086f5088517264ae89a90b91238e16788e2962b01c40b0417182ca05c42744b1382ca048a588c5030a310d1e173834686930b9c0788348961f1b8c2828648961b083c29a49b98e3a231c1ca81d713712c2e1a586268d430d2c19242bb8d420aea584c43108752c1e0c780f102492c162cd862696070dd453b869e96030d8c18b4585896216143104aff87fe100c2734aef8a0a2bba57ec02f15d22432571c37f15c60de20e5c1cb03e608ba526c307101a0c222e4c5c914992bee02081d7046d0d261a4830895f3030421f4af7897a18a2137c2b3046d06460228191024d01a6034826e95eb07c42934a9f8b962a7c3144af3868a18d2578c351069e19aa577c1cd0a350fae24f84e887d30fac1f4844295db0ffc20184ea87db10f41f6843e95d710c43a34ae9870a0e0421f44938862127c25f84928cd3))) (q (ReplayFast.packedGroup 6 0x18d22e6c0ff10c1087616d898b0b9a264a07fc21d107603fc33d831d173919ee33d803f10ce1fb442b878d10a621742ad85f710460cf4534880916de0b241bf824b033624b2429c8670fda19ec01f88570f1a17dc411833d14d220245b782c9173e0ddc1bf8b6b0316066c42d808f054a092c29f85610aca217c4ac885292e70e4c58b467b90ce1fb433d82c9101217dc19e882291bb0b54161895d06f2237431b43558a820d5233dcb5110b62e7c43387ed14b603fc10e883b10ae1e341bb837f068a062c0bd897312ba2dbc05187d10192049c33d867d119a231c38e8b190be6179418381f1165a092a4b9c34510b6219c3f680ff0222087443183730c7a295404082a510b225cc3048247049611f4010806492e7087441d85ff0c16219c3f6853f0ac228244b98acf10bd2d465cf80ff16d60dfc3e8818b019212cc093867d118e1c74521885908f22d425cfc8670fda03fc23086090aca11cc4294a5b81fe0aac2fb882314d22dac42d84710556219c3f685f7104629a45b5885b09520cf440480ff019a215c3c6837706fe2dbc0c5819b12ba049c352808f10c619f40e482a10c1618f44698a5a96d706ac1bf4b518c122cb643387ed0a7e156c504856510ba1bcc42948cb86ca2362433c8670a7e232c42e855916a2214a325c1f503e6192a4e5c2210245219e10e883b01fe219c0798605165a232c42e831f0bee208c23380cd13be1a8c46686fd0616272c50e48679196217407f821d10760c7c10d811110b217dc41180cd13be1aac354865b1192219c429855908fa0e944a58b3308ae003c084c18702112c8e3208b22965b087441d82df1739232e07f821d10760c7c30181f9173e232c230848308fa216c42c8b9d01e60b7c5c88b6b0615232e2a28b9d165a217c10e883b01fe0c7c06689df11962612596c21d10760b7c5cf81f90c06148c07f831f043604443c6855f174621641c580f3165a0c2c42d86b108d6231c5c84ba3843a20ec16f81f90c0603fc18f8501019a277c35188cd0e4e0c2c29480ed073611725cfc8530a962d42381c60301e611b41ce8703089617cc2f7830b169214a2381c6030e0e1c0c35c86d9061617c42944b978aa627fa5bcc31f16f12e0623884a909d12cb6241842307920f4401180630146029459684fd092a278252ac60b0c46087441d80ff01e61814222885b14aa25943b987710d721c145c04b858be6112a48ac629122a13a25b3c57d039a23125b1c60301e60e7450e4b5181fe17dc411847308a92b3e567862695971db438e8518958f16045654ac18182032c3234855968a0c2a3c5c4cd08f211621aaca9d0b3a2b3a07fcac10fda1ecc07f88530912087441d878b10aa2d4430485f70abe1564411885f10ba0c6c16f81d50b02180c0fc8ac713ea1c6c466874f061605bc1aa4b5195821fb407f8853043a20ec2ff8b510a7e157c2ac885f10ba16040fc859d0a02149c394871d173d2d463d980ff129e214a59ec76916712b0607f885312c61eca45cc4810c1103fe3d980ff11721fb254fc51915820ed245cc5f7117129962b08608917322e44114a098ac2160442f49738ab6158442e859d10bd22e619e8a691012068c53247018e52187e463843a834b180c0fc899b076214a207fc7b3034a216424085f71046215c3c6833d14d220240d1837906fe1a7c07f818908b518761a28a4e8b930dfc15589bc834b0eb410e883b10ae1e34302870110ba154459e89730c12154c2fb842f08ca217c4118581063607544df871b0e4a1c8c38f87690d5a196c39f89df067a22e430f861d14d202fc404849d141206942e48a9f10c525ce380885d167a216c234842f12e6217c59fc5530c112cf61d6878d088a0e9c230848710b610bc2548b6312e61bc442f87690aa614cc4ff859910c6182c31e8b388e032d441ce854b043a20ec0fc8605088a10bc2328b3f10b606c459e849d09661c0427c87d1007e04ec4a080d5030e043a59ec39d043a20ec30283ad16792cfe1ce854b043a20ec0fc8605075a2cfa5a8c39d0a96087441d81f90c0a0eb4243885b167f12a459ec50116c614a436c86f6843b08745ce4b1d897a2cf257ac363127e14bc18a49858b0207544c24acd8b9a24fa55fc179062d174e0d3819b145a2e5a10ec5d310be087423088570f1a160455f885308fa122424188590f66216c5c884a90c821bd43b0862114d20cf430588091732218a55fc5d310be160410e8461071e2afc24084790f66216c066864112e617ac58b4abf8ba6217c2a683ad0b020874230878d10b20e9c217897310b6121c3d984550fda2d9c51fc55b131925ce1c7854d075a1604254864111721bdc37a88c90ec214644a9c5e90c41174e42b878d14d20cf440482d115920ddc0d38a2c88ab0e3c5b243c786c6090631b8451062d0876304853f10ae1e3410e8859147e09044318363127e18dc26a8969062e0c54153885b02021154297808f09521ecc42e83c708e2217c32085d30aca08fc429837d031625622e9c85f0a7e1fb42b48953167e0e3405180ab0795090630488570f1a182c12085530ab6217c3f685810c760754563871f0ec21884534833d0952202442d81ab1591090610e88590c1214fc42e8501078e217c2c082410e362e7c37987ed0aca214a1e3c6090a7e15843f6855f0f1a214c1d4838f13821ecc2398b648483) (q (ReplayFast.packedGroup 6 0x10bc5e488dd0aca16045e887c1167a07241238bad0b812f462b285f70f5e1eec3ba8bd087831594304820b147e0f041254beb8f761dd45f24be992160c5a5f2c5650c1211f45f24be78f761dd42b2860908fa18f43e386410f862f965ea82d71782214c02f8427175a0e2c1e685df00562f825f1c9e50f7d0d56305858106a9046e2fe811a8b7f15944f2411b8982045a08cc34b1559045e2178117023604642df89e8822f11ac25484e90e1e1c4437e88c71306045c5214be187ee0e625edc42f0c0213045ed859d03e223d25efc581177e1c8c38f865b0ec22cb25eec3fb06e92f6e2ce85fd176a1cbc39580ed0ede0c5c1a2898694671b645da473788e213045c885bf96da260a1e2c3a5079d0bce41c831d109d040e2b282ab17ae040c3048461090611f41798a330e6e03fc5b785f705560ddc2308bd7178e27dc5ec895d078a12a419b88390b7e20d25ecc831063a211a39bcb6f06ee0d141ae8939112a221c444863d0e6d2f5e01b803b049528ce1558a3317ad2f4e1058b92946717dc17983370f0a20b449542f38aca182424182ab05e617dc02d8a331062248c51bc33701fd28ce304847d146618242fb847d085e20bc19f87da946717dc304846117b228dc3e687df0fb61bc430086fd066e2f4c07f87e506ae1304519831697b30aac19d8bd781fe248e1ab837685e70bcc3e785f7067e2082179c5650c1211f4241846102060aac18e85f7105e20c43e6842f01e61814064819315621bc437d88cd0dfa1974363811f097a130401f8839049607c431b834506ba0c3c17380fe8207040c46385650c1217dc230848308fa1ebc3df87bd085e0bca3aec363062a0df410383fa82071d743e387bb0eea0aac2b286ff02061f0c304846108fa1ef42178bd510a6248c3e0860117a52f561b285af0c69248e5e0805f124628425e9c3630c6e0c5c25e8a3282071d743e381030f821eec3ba82ab0aca17dc3d78bd194362f045e7c33f16de1ea2081c1030392159430485f708c2120c23e87af0f7e1ef45df842f17931c8c32d82f385e627a25dfc58116792ece2618628967b14042a0851a8ebb0aac2b2860908c2120c23e87bf0f7a10bc26085f70f5e12a4305863d0b7e1f0c2ecc75d05de17621e2c37706fe29840bd808f054a0aa412583c50bb9248e4ad821885ff17f426086fd0ed2260c17f89648ebb1c3c3ad84e70c42103c2bc85de8bb317f456189230e8d040e1558565175a091c5d981030bb21f0c304848308fa1efc3de85c10f8e12a42df45c18f7600ec5ae8bc08b7f190430584c1167a2ce42e085bf0eb92cf63b6877111a61c5431085c309cd252e2c0860b129525be2fd8a8e8bb3040c5d98565055609341238bad13ce1efc2b2860908fa0f143de87bb00761774153842f09522f042ef857917761f1c305863d09821884561875a82072ecc2b282ab049a091c01d8bad020617dc304848308fa0f142ec8835105a20bc41885df0bba15e41538bc11072182c31e8b288bb300ec18e896f144617745e782a713ee211c5e0884f0c7a17624b7c88f179e212a2ecc60b0c462ca42bc85d91722166459e86f08e6f17f430584c10952259448a876d0236231c5214103977e2ecc2fb86230aca0aac1268059048e2eb431d860b0c12120c23e896f17960c745e48bcf02061cda5e7c03b040e2f36516808f157e0df25e4c63b11122f244434bcb906220bc2c08b2892df07c4101820512dd27de422831d105d25be30589f7063a17fc4188833095225ba4fbc60b108e212425485fb12df16742c08bb513ee1882081cbc70c1607c418e884709522f24422847d020608242c08849129718842fd896e820700ec10c808f0206252a5e4c60b0c462e4459486f10b7e2cf25e3c82d063a210a5dfcbb30aca0aac126803f048e2eb401d85650c1217dc241847d177e2d745e2cbc11787103420586329783023c4ae837d02fa18da5dfc8951072229c44f80cd063a2e4442786fb145a0c5c32e837d01da062c08f4bbd90960c7441a4bbb8bbe17741538bb98ae216e24b7c59d0eb61c9c5da472f898216745da872f0e561c143b7896f08912ede173834b061d2ed628085410a4d2ece2b284610c112ec65d8847108ce225a5d8c7bf08c61ef25d7c06104992eb62b28bab80be09322b7c8730b8215ba5d4c17f0215138e3b186e70eb61da42a0859d01d6138c3124ba7841e0c625d2c06702712e8e09a801f0271008e0118398973b12cc521445588e6154422a4a41914e18ec4514a378fb61ea45c887cc83db001400781ec80b7156c1058a410bee263429a8319062a00f41548185011e2e7c5ce80f90202016c1d3824b091224d451b813a973f091c0528248973b156c10585f7131a0c5429a82a9148200f418c8185011e18243ecc03d0632114c3ec89090492092c002800f059607ba3ecc3c1074d00c63ec8030920f241c2734b71873a17f423484c116e217a42f78aa496a317ac57b849a9397272c1854b2d93c61882587c36306ed296e21f85ef0a31128e25184bf09d129562818b0e8b6716cc1b28634941304ec0bc813693270a2c27684e9013605cc3264989851a0a242934959839e1922496c1d50a410fee0d383fa90cf0b5c12343fb8336023a03cc15d02b60fec03c485394a219ec4c44809812a025c2e5478d86c60de41bb8abf0dbd19ee2d586330312) (ReplayFast.packedGroup 6 0x3aa484c2ef12110e9e01e83a693af02040328930823b28b453b808e8237047408d4225964210ea08dcbbb0c7e275c5e38bc9044a118423e811b105d08964eb8bbb178e2f243f48ab3163618fc1aa84a9044a252a559cbbb13ae2f1c5e487e90c7e13742dd86230c1612a45e58ab31066252c1128354979313742dd862306422f243fe855911fa1fe423e8ab2979316742fd8bc90e4e1da45da81f10c7e182c4d88a9c97931c6c1788bbe978f1fcc190882893af2eec088810313ae20a25dec1d90b062cf24ebc111020618fc3058471019a12a42c08bbd0c4221fc3ad87610ab6082c3b486f513ae0c5421e8599068a17943134bbd895218fc1788bde977704445b88bb9020604745e34bb9906e0c744264b7786ee0de416183fa96e32b14410831f0fd12b1618e83210fd5047623a863f0c16047254ac5470b3a18fc5b849bb819226ea53ac2050a69288e2a18a9493bb003c4ee4a1f897a2452503c10508bd275e1058534937f150c28089d6931f105c1dd4301860214a246cc5010a860e3c5b18b770a3922fe18c81850629114e51f820b007a2b141d343c18c1618f431243118ac2182423082d717ae09fc08185f706220f0423c845305e62f6431e860b117e20842ff882914460dfc1bb844f068a0aa42cc83fb0c4e1f343b680c9118e26ea45fc4a9063a033442089b5071e20fe37a8b170e2615e42ef840f140e0dfa229c5610bee0b5c5eb8a230f5e0cdc5e780ff12720dda228c34506ed113e2eb85dd07e602ac21543c1820609fc188856105ae2f5c511860909160f044ca88d906fd0f0616b83c1048e092c0108065010222fc21485b90ae2177a1e0c2d7177613cc214837d054a0864003806512b50c462b082d717ae288c30483c108f229d41d38a2d147e0c442148bbb06310f062b082d717ae288c304848b0782113c2298311020e28fc1be83151776081c055808e86230b5c5eb8a2306be28b4188824b0a72029c2ef8bb90bb9113e18c8bd308bd0f062b082d717ae288c3048451089e0c5c18c8a3f145a2eec055837e84ff09fc2b082d717ae2f0c41f427f8bee287c4df83c102062ef4451879f111e220441a836308ea093418b8315127e18dc0c3820b0b6a0e3c04788a90aea15c44c782d50a861404379851d06fa162c0e4809f04fe206a50fc5f7137e0f045e48bbd0f3e223c1b1824d062a29d450f823f0c112f262b082d717ae17065e185c0978f210418e88289783112c382868697630dfc1bb836507f52dde3828722952f16645bb4a1f86c618dc20584ef09a2287c54549bf8bee0f0408189bf0f2620a418e884113ef1e3449f49bf978617dc4df878511ba0ddc1bf836506ba0fec07f89e586761f324dfc38f078211cc2c0898f05e226fa4c7c3c1019a0c745e185f70e46196c22184a9067a263c1bb837f06c60d945ec878911b1263e164878111b914b62968632919727fc2d58a97074d20fe2b088dd161e2f541bf8bc10156028c2ee824b12b616ac10c45c191ba0ddc465837e878317dc3d787bb0eea23741bb8bcf12b90dbe31a863303120eaa177c03900760c62126c20706de0c5208bc2470042092a028c2cb00a20794126410387820bbc2b281030b822794304836308fa045a2e0c5bf114d040e2b286090782040c17785c1112a1e9c19f892b0fc9170623e84dd07820d8c08bc5650c6e2f0c1898315062e18d45ae820b030e023c1c5810b0756017c00283db07ca0e642da84270799040e17785f70aca1e14416883913ca20c45f285f70aca040c5d8882e820717dc41a864102060f04177883908e20d8c31b8315097a082c08b860110650f0617781030bee15945e382f30b821824230847d13ee20fc03e808100be0b545f2824b177a07c45e488210782190425485810c0a03cc25e8637068a0d7407f82e70c220c3c4c7862097930c7446d833f0f9d20fe08185f705de0bcc2b2860908fa27dc23085c1178e20fc5eb895d06ed20fe5e382d705922ef45e487850782257441f4bc9863a0cf440343c190421904302811685df182c08185f707820bbc5e489f711fb11ac47e4bc98aca2ec623e8608975b0cdc19c88049753103c01f83cc87831594304847d078203fc508c357062e2664482c0bb175123f631e811a87831594304847d05de188c08185f70c7a0f0426e8623066e2f2c41a48f586761e6619b87cc8bb3017c51643c18aca0b5c5eb8a2307820c545088a2c87830b5c1e0856514462f5c1038bbb084e2f32177c5c10bee159417789e510621e6444488a100b605fc51b45c1820617dc2b289e517b10bbe08185f70b7e0bbc418417f86ae0c5c18a820717ba0b54047817f13310bbe2fd8501019a22243cc85650c1211f444b842f05de1d1c3788a43096624ac3ee43558bf616742c0854106aa171c1a2873b062a1c9c0f88bb4820715945f181030b821f1c2ec88fd0c161f0c5f384dd0aca24143e0820b131a14d41d285990f7a2ec42fe84c1085e23d2482c5410b3a160425485c7120a188247ec5d90f8617043e38be7020615943d885ff0952182c2c086210eb61d8c3b48bad0dce11f451787c10a8223f2517c3a513d628bc22b45d98bee1ebc2e087c717ce159430584a905ae1824230847d0f7a130421785d8975b1ef42e087c717ce13745d8860b05fd17065f587c30bee1ebc3dd87750aca1824230847d0f7a)))) (q (q (ReplayFast.packedGroup 6 0x10242068b6b1116154c2994b6b8af22daa5e9c1d5063608ca4a4c501073a252436b4b6b96d620b25e8c4a90e421b5a5b5c8950c160f7c1f083d70dd61c7c3b082d1067e00c45b588890c7a2f0e254862094af0c6c52b48959786225248bc9170fed2f3e204840d0a65245e4478bcf080e103448b482d8bee20b25e7c56111252f365b7893916ed2f2e2418479074d2f260b78120954b2a9459e4bc78582163c1404b4f8952165a186c54f03ae0e545a74305861a179c18243d3890615641e94bbd87322e0a5ddc31b1099237e46f800d04b60ca41bf48df801a0fec1ac88de925f033425484710c421d9c3b086ad0dea24ba5adcb5b116229063208a40976f17f44174b9b8be2178c18349d18e4e1da44e88ad7073629e25c9c8ed0de52e4606687c497171ffc0ea8834970f16044574b8387a60f2c2ac838a96f3182c4b24b6385be276a5afcb5f16c315142a788a896bf1ffc2a087fc96b718f45204b518a9e15444404b4f8b0214825a1c48109120e9a4f9c04913e51de61a587789373032c4dc4b238182284a590c35d06552ad61ac832e954b167455a483b949a2084421883b034e1e2459089391549175e2ee83f30bad2c8641d87891086066c4c5837690772cdc41d82db06fd2b66254844290771e244218b21107624e456c832c96430ce44034ad99272050c56c4aed949a2082573c5f710412af631482970c492ace0ca804502492ab61bf837905b62572552c33710752a4e2438608950b231c4698b2c94e3231c4974a6385ae0dfa526c5f7109928f612c827a946b15cc195406d834e01b40b04a29806e0dfc1bc829b014a28d2229c4530c111ede2a887b6834b0c6c0ea850105be180c0fc830b0d621ad438e86590db2069428e45298a8a14a2503c55f0c1114a6280860303f21bcc55e852893bf07c454949dd84ba16342d485768937051c24d41a9810206a24ebc46313ad274e1c289d28e5f18fc39744e38bf6138a4a5c40d1685044e31e81129187153459143838706230a2cbc63b129502d606080b48b2700ec01e853687ff164c1ee859685632b9c158427787fe09da0d4c03d0351275e31f8bda93970c7c4e549d38bde2d6a4c9c31f14991cbe300872e89c718fc271498595da264a0d2c54b0349044e2318112876f18041db49798bca2d4217fc46305fd24ce2028b9a90e70ffc439464b8066192a498c38516f124a63028b82924317fc5b044038806298a482c5fd154923662018a288adf0c742b7411b8c02046a461c403156521a623688d88b7b15244c245478a8e16f23b5c77b0ed521861778932904f00344ee47558a82274a3a5c46516c50dc61b88abe8e0711c45c846f38636277a05ac2eb01690b0e18f82c2855f0b2c15746d78a861bca249c5ff176d100630a8492806b00d420046bb80fe1d2a339c9d7100118b642b88688c57224c413461f807a2e4a1c5c03d07150ea601e83a8802705840ae8073028a1c2a004c8950012004a2e1c1c5042915be16f80cd0eaa0c2a2b3c9db09d71ae433a444b84b20caa1dbc465073a10bc2808543071e147438d87230dfa1b6c32d844b076e10fc1fec0ed007e02fc09b43b98d2e08ba1b4c61f0da9019e0518066864b0974198410d830a0432178c0f308d62d7a161c1f90a961c0a009c8950026004438542778b8615ba0d4c5b50752109427e84f50352230a127c5010a86146a123c06f000a00ac010827104ee0cb405783fd02a6052a08dc6fd0e4e2e2c22540519776046c4eb880100a22c8208bc2d5175501460888247075a10542a68051097a130444e8117041617644308333103a0b24260889d02220eb420a854d097a045c10589c911261e8c12787410dca25e451680a306fd093e10588930f460abc51e411791261e8c2dd88ab0752159c4948a07058620741648117040624c43a04051848e18fc02884750ee21c54275819301771f8c44987a31255014617882470a9a105423a83ad11261e8c31f85bb0c5a2074164805110c2185c1708ad71156082c05d8345145a18ac5568599113a2724157874103ba25e429e81c7007e0274051839b049e0ee436986d70d761c4c19284e7066a04f424e815f0fc502ee31f85bb075a0144430861715ae273445540518592224c3d1835706ea05e44cc832b06d202ec12d808f0e82014418a820b0acd18b6123854d082a24a4455820b066e21842ecc35706290bc631f895710c2185c18c81f1041622ac2fd859d170e2ed2157c1e51509091e31f8883055e0bc4455859d0a82176438d8bbd103a091c44e862d0632044431f82f1115616742a085fb0bb21c6c5de881d048e241444e85011332218430b82e116721db4217866c8c5b11ac31f85fb0b3a15040f8862d0e5e1cac076876f0c4a185c4ab8860848f22ac2fd82470c5a1cac3b783c08bb31c9c3b4862d136218aa178c8930f46082c2ae8315145a017c16a824a855f220c44887a10982130c44e858105e2091c40e82af124222aa157c63f0b3a15045de89290e361c7c20d87270e7e2744157867285e307c410588ab0bf616745da87290e3a0bc459e42478592224c3d189c9048e1d0402c8a70848f1b942ec8978822f045c12381dd0e812c8608d88369243082c2ae89209567130425f8b4e855f160c15785c693af0c8441b493180a20472161c931040e0b0c4eb8021048d24a62c18bbd1252) (q (ReplayFast.packedGroup 6 0xc434448f780622552160c03105812186018886091b700c44c548958062236a447c03112e9222e01889388e9b00c43a6408f8062023a1e2c5e50bc212a4045439780b20e5c1e248898f9e180c3ef48138312061422d47ed867a207a3ecc1d5102517e60668856881701d413d8a73004e05821efc7cf0c0a1f6a0bfc2ed0bf217fc0bf83df0bfa21140668479108e17942f0840a881b232428c417f881a17ec3ec87fd006217ec19f83370fbe1734177817e8fb300c41ef811105da1fb42ad820b131a14d41778315117e1f6453e47ed806210342fe87f9067e0cdc19e87c90fda1f9c2ec835705de08441fd8b0287bf10342ff85fb07be212444587ea881718f42548b190dea0cfc3b087cf0c4220ec2c0884a87bf10342fd85e50bc6102c3fe83df14ca22a42c085bf0c1221fc29f8473111d0f7e2fd840d08161ff444483df0c1122262fd840b114203342f285e10c7e12a42c0882781062c62205c88b081a102c59f87fe88170bb408885fd081a209c444840b0ea6224e2ad8452815b029c056824a8ea716ec2f285e30fe611cc2a68753111f0f841c789ec91132224445c55b0c1122262dd840d0bca17843fd80cd0c7e12a458c87530105209e01887f9147e156c1058827007a0e9c4848a4b062a22fc00282a9011e2e7c02f81ef0596092a443c55b0ab21fca43cc03b0a711036066840d0642215e2f185e703aa153c17b86a91192204e2c0851a8f77179c54180cd0bca204a206c40d0bfa17ec3dd88991152115443f884388fa281a3ddc5fd081a0c8410d82ed0bca179c3dd889b019a2e2c22a82f711021aac205865b1632228a3ddc40d0bfa154c30487bb0fee11e4416c1d5064217942f380cd08aa0bdc43e88138d56196c58c47f788aa21ea3ddc3210bca179c23e89e7112e03340ea8b190e6f23b417b466188aa220222cc5e308b118b62a7851a88b3160c2a78aba881b03342ff884d06420bb42f285e7066e0cfc19e85cd0fc620741ab82e514da18ac2068459114a2c6437d86ad12fd1166018807511be06ac25b816102be02e40a1874100061a7a206c5ff109a11641ab8a6d05ca18ac03a80cd0bca17842f3840d114a2c6431e86fb0dea1ab43b08a5d05ed1036018835714da0b94315807511be06ac25b816102be02e43a08003004e007c206445980620d5c53682e50c5601d446f849d095222940d5816102be02e40a187410006009c00f869f081b0a141f980af12e9102e2ac84790c1110264e2851c880f11cc44143e1871e26aa1efc8ab0ac222a21ebc4c116f500c64498031112a0f7c4448661110e16fc43c83d70c5a16043aa88cf0dad0f7e305862d07ae167432083df110e2ce43b887150e0a1db44638a9510f200c4203842f08c612a4089843b0f760e3450043df8812102c22b860b07ae18b423e88790c8216045e843d780621024206888b0ab614ca018c0310fed0f4e1ce8446818f120422c40318062224a046c1f9151d00c6018882c81170e3c2c0843b010725ec31040318c5a2254018832106361eec4218813018e2224443863f130e1304231842f10ad00c644a862d07be0f841eb8083068a022c3dd8813018e2224443863f098202344c3887908c610bc20a838f120e12ac01881a306f1023644a808b0f76031c44385fd0c5a204c444863f01060d14421891710f2253c29f8559111614042ce81f90a4e1cc41bb869705562e82045c89507a6022c04688890906223a046c8430bfe0234025887908fa221c0798736811b210c2ff82df0c5a16ec204840d011a03cc47b888b179e15645a881d5122607c429e48f781e60b7c23081f9019a1aba046c8f7110d022e0458a2b110d022e1e9811101060d1410d844508120234045840d0c0e0c5c18a853315c10f4e0418345112a1024205892108ae221c18b85fd01da1cdc1e988889243225442182df0812102c22b88871242222c5e78559111d244e185891304652486079862d0a02248252fc1c50425020e04180c70f7628ae204840b08ae23de23e888f88aa21e2063c4090816120422b4083911e225431688870106222426080c70f7623dc4218463085e261c42bc879082a215a4c3c62d129e15644eb888a91ef2254316891710f2253c2ac888b14ae23dc4c34917898218b420a8469085e215e1c784a9120d031e4438083111211ac44a84c10bfa223c0638843122e1dc43828857110e255c0768982922f2de444340c789820b7c16c4083910e0f7c1f0840708160f5c40987bb01060f4c42189db01e61ac435b88bd0cfe245c43c848309fa06ac01880c70de5245e40987bb08da012c066812287a70f4c42bc33710ad0f4e1ef83e107ae0d5c19f803103560de2041c7bb043602340458083080e0f5c17082df0b9a210c2ec8357062e042c002800f00c608541cc845507a621e2447c8950c7618b2409c48714bd1986204840b145518b64478893081a101c48b85d50ac21fdc2af88790c5a1eec22a882c8c5b223c449840d080e245c2ea85610fee176c168881303a6154c44582ab0b1618b44218b6b105918b6447840d080e245c2ed82d10c5a204a026c04d0cc219325efc1f906092f6e0f182fa8ef30b9c3bc461d8982259430e84e88c5b0f7c1f083d706820ce4018862d03462f661ab8378922f245c4494a5f8362297a48bc3e107ae245c2ca4b6b863627d248bc917111e) (ReplayFast.packedGroup 6 0x18221e2c17f0bce172423c848108fa1efc3e389270f7218f425483c512d21f0c37b85531192114c3d58a6b113117262f386090ab6154c4ff87530a62172442585ff11611726304853f10b2213c401831b0fb2215c39280cf0d2e1f940d185c890b327fc304853f0bc217fc31d89670fd6160442387d903621c7c3b08621093a0cf427c837f100e133c34f475382fe249c19b833d067e03fc3d687a91112248a2f3c17f0bc6252c42c85e7090e12245a18897147e1d4c177893500fe06b44fb888510060e3c25481d50aa2147449bc93712d127de2fe889b11b60dfa3a9c5bb0ea5179e0bf88591296182429f855b0aa6156417789350bce22c42fe889a8bcf05fc42c81ad0bca178c3a985e70c76227c44288030b020e3c23287d913de28ac39145e782fe21640d685e50bc617842f385fd110a160423289ef011602fc50b45e792962f642f34753912e29044fb87530bfa0f1443d49678bc212a43f587218b021c843ec48a78202255a44bc8a70bfa225a2c6c81d0b1e163431547c18f62180c3e0487f8f6218143de473590fe210224dc64107890b4e24b849a855f0abc16589670e81068616981a10e692976107853894a711e4266810108b528ae32d80bf0876285e09d849d014e13fa4fdc3450b3212f431c43c588de0f124fcc899110127de231846f10f5268e02e808e92d317941c7846f087521264fd85fb0bfe21224a5c9f90bfe17f442249278f8e17fc3d848ff8ab615941d448998bc615445514531934614c44e048598f8e17f43de43bd959217ec2fe889883531f1c2fd87c082ff06a41de82ed177205fc47f88b289a7134c31b45c194fe1d021dec3bd02fe06a445985c110b20cfc0d587e290b30cdc19e85cd103a0b2452945e7866e21621dec3bd0352179c455860311fe21322f3c1a9077a033445287a30b8217942f3833f16320cdc19e87e30df6173440e86ad06ba285c59582c905ee1d040e4807304f609641fd8a5291ff1e8c4fb47bb913a180445545c1835220043dd83bd0b8222b61ae888f866e17322e0c1a90b8225a444e45c183520334302884d0c0222ac42b85c091130b3c4474879881e176a416c41d09cd1f662f187d88f7706a445280cd0f75170645785ab127d0ef60d4817f116506a60bf81110bca0ef40d485c1062209fc08188b1110a16045bb45c182fe06a419085c083530ef445681a9105a0ea443c8925124e271243cc1a9115a0ef455d88ff078e0cfc19b887911121734043803091ff2aec1de882d075206a422e845713fe061c4c388fe924f093443c48ff835222b443c836506ed20b60d485650b7e182423e8aba835322b41de81a907522a0c49281a9150622b41de892711fe0f1c41687fd94561ff2493c82d0ff523fe0d48a8313fe0ef41d4845d115a04442f285e7019a2c6437d833f066e1ab42e682f7124e1d444c8895d11fd06a645681a908fa120c1ef41a9915a0ef45628a5d13fe25a4266890708ae18cc212894b035129761de8a5d13ce033442b88a8958b2aec4ff8ac50ff6033442b8a0711452b1645683bd0bca179c0668b190df60cfc19b86ad0b9a0bdc1ae8b210ea2264431a857504b20fec34485b495770f7c456c3bd02fe22b2413c4a90c82209a541c3bd150527fe01c803d08b9164e1d48456877b0ef42c9855b0c1211f40bf89ff132a0b5c5eb88cb067e298c1fd87e493ff0ef42c9855b0c1211f423c846102fe1d4c50d8879866e17341ae8b2106ee18d42ba82c911ba003413147539162229c5ad83c51109164e1de817f0b260c84562880315ea17e61e386088b270ef42fc87530c0e11f42c98abb13fd1d4e30485530ab2164e2c98ae28bf30ef40bf85f908fa2b6a296c925099a14b22fccb0311090ef60bf8111077a1d4c13f85f88ea70ef4190817f0b832b143c68802877b05fc1de85f90ab618241ef8bcb10f217022fcc7a713f224ac02d43bd96f60ef42fc87ff0ea62b741ef45f996f60ef41ef8add0b2717e433043df8f1a0f7a1dec5530b5627fc33d86090c660e9c1de8483075629442ea83db07ca16542c982c096f705fc2f3889f10062c0c0ea80cd110a215c17b88b10d56279c32d8703114d0f7e19b833f0b9a0f7c1ae832d0c6e051c0a183aa915b1e9c45687ed067e180c3f2884f0ba7174c4aa4b77915a2ce636b893707c12c0e22a88028f1b24fc177878c95c71d4c3ff4a8395062972570c16f02492b264568601113d21fe301887e957700f446548a19142180c4234aad8382084a547c5ab0a690f8623983e09507115453e4a2b8c061faa4e2c9c5145529f643f860110f529b653687f30a861ff2536c5510a8a21fa454c8a90c02226a52ec7fd0c021fe2516c8a10c02225a4e2c603138928ae4248605113128a642586051135289e4258603115127b640a8601103127163008844932307640ea87e68213042422b403180622f3246fc03111bd26360188bc6931700c451449878062289a4bfc031176125ee0188aac92eb00c45ee495f80622dda08ec031023924ae018892a8ebb00c43ae45d38062174a46ec03111b9214e0188852843b00c410e495d80622e621fdc03107f525560188ac8927300c44af493580622642162c031058924860188b02922f00c457140118062004234fc0310d3d0ca601883288eb300c43ac4913806228b2484c0311269241e018895c8d13))) (q (ReplayFast.packedGroup 6 0x129c44b4949897a0b620fdc6051291011e02f83cc8087011c02181fa8aeb26845a48a9a854715d415185b4937b059c5e4491196da0f4a0ddcac1168a06ec33642c5858a15842ef43b98a8a0fac0e983b90e49178e24c89108377178c0dd830a93030e1c28e42018402071a4b4c2950c4d24a647d83870a3a2d9c28c467791be1c5a0fec56303f9034e33b80d291f7129458442cd8016000c3a141fd80c20b320fdc307061207f40fd89ac88d711ac47d43d781e611ac26083d6914315044b443d787ae276c450892892a300a417d494981e6252243fc5ff10fd252646686fd170a276a1c4c02b071113ae28084eb134122b62c4851890e71604239808b096225420b2c1650cd217b4184416d8ed223342d081f50f8105ae3b488cd02da05ac4c08308848f0f6c12345e5856a17921efc46f07bd17262a185c88ff718044a446798c061fea2b3c55d0cf10ece57f83b285c705fc171424780fe091a180c601060111a63028566880b101443943af88d20eba1aac63b06a917962a288ac8b8717942e149218626248249dc34f12750e1e1c38a548a63120429849498a862522009c8df00251fee2a287fa8e6b181439a41dd801a077233cc47f0cf126de0ea8b6a811b17ec04641a58a9606922b7c17f0add0f4e30083d2935318044df49a38c7a2de23a7c17f0e9d0a7e14f8a5e92f300e4083808e92d32a742808aca92cf12c42c486208bc30e7437e8a050bc12546239838f0a9a296c28c80c10196295249bc465136d249e0258234924b158c1628bab011d178639385e091e707a40f0874087a710bc23283d291db160436b48bd87ca299a456c1d30b062a92454c1e71001229e07c831690ff23343b4887f0ef1228e46087e28ea720743a987e2914323cc4c0482d819622823a9c8df11811bbe1c781ff83fe1882352ca1d156e048a331c55107bd149e1f7839900c6029c1e443e9819a11c425486290e2206543a986a48767194c46c86ef1059025e1498526809f11c422184ed024e025c1f483b3083a013c33186ee91430104093489988661d1a44bc39308851ed64bc843c8c5322f453846158c2a12fc3144385870a0e044d587b49113037417d4887943a1b341d04301873a150c280866d17821ca418045e78a02179a43fc9df0c4d07fe3b0871f0dea2dfc21d41b9837207fa43ec0d1072a21f4476844290fb03445a946818b02153c3108681125921261958849066121ce43985a70dc21ce4209865290c3072459e43698a9a0e3c1b483b490b3031450948578de210ea424c1810295211e06f8ae48ffb051419280108ff707e454647d983f21de2146c289051a1f065a383068f7f07844a847bb87de00ac1e7472183ae1c823a9c09709d91cd60fc89be838314e429981c11661103637b85e908191c861ca851c8db30e3c40745fd806e04da2fac815101e2a5440d42cb82020b2c5d383c487d714042a28b348597040409b81350146218215ec4bf07d507760ee8245057a0b2c04745e78db217d22f0c31903e2288a2e1c5eb15ee117a223c4c1085e0e742e184468b9314041c78b690a39170e1c78b728b630c6455783168a5b0a7c2e144d5873a1f52269c0371345126e0e6864888a7136422f43df871e1c74463875713690f1606b80df0e810ebe217876d0ee2231c38283ae878705140ad41e783be079c3a043bf804200ac1e643bd95a222ca11fc17f176e20e20d4c3c30c6d05fe0bf81a90f8a0efc0bf81a90f8a1e8c1e288b3047e16cc10e423f83520f14459817f0f8a1e8c1ef8445047e246423d8883114a126c1de423f83520f1445987a3047e0ef64bd88ae872f109c528423f83520f1445988ad07be06a41e288b30b62134c315823f114a133454483f109f908fe0d483c5116616c41ef84d30c5605fc3e2823f09360ef44418801074a1574030839707dd0f7e0d483c5116622743028b1f10990f160d4817f0f8a17fc2fe884d113a229c44743c389aa023a1dfc7bb115617ec30188b3047e21321dec17f03521f145dd854f0fb2215c39283370d2e17344de835d135108fe1b189b2803b0074099421d835a067404741a982fe0f140d483bd0786121c54981b1043a2714266892509fa0efc1d4421d890e06c4549836314a62a2c1778317127e0c5411f821d053a03f42b485b5042a023c21283dd000e01745de43c3877a05fc1e281a9078612044e28a2d06c612042448a7d138a0c5c01c812d01fa126c1be88db11510f0e1de817f078a06a430483c3114212a41ef8735093625a451386f70ac223243fe81d511310f7e29f85e112c6157c3fe8721144d0f0e1b182ef062e24fc18a8637020203f415383ab011e0f940d685b5159a0df21dec17f078a1f043c681a983520ef442484810202182417783171382244c1e183a8878b0f142e483df0902182429685c907be120430485590aa6156c176875308a61ffc5c588a313f212a449b4453878a17241ef84810c121d4c1c7855b0a7e114c2f185810a321c94356849b108e1fec37980cf0bce068c3ee47538ab2154c29f85e110fa220444384a90e43190439043df8b920f141ef81b10bcf0cdc1bc835d01fd0f7e1ef83c48b930f140bf85c90bce181c2d989ff066e0cfc07f87a906ba0fec1bc45e78bca1784304846108f211f454c87bf0f7216ac25487c30c82022a2e4c17f078a1e3443f445395ea) (q (ReplayFast.packedGroup 6 0xc2b2847d07dd114e3d1803d0076156c29c404387721e7c20f877d0a9a00340058003071e00ec01b80b90a02010c36b851d0b06072448e86c880870bbc006800300161e8c229808707ba0ee42da885d10a20b9c05c86030f3e107c3be854d071e19543a48415022209fc238878f0f2a1c6c39188cd0db60eec579804288a719541ed8085007a00e422946558f46195423c89fe8cab107c3be83b90f3e1e5c3d182ef0f2a00b400685bf08c2120c2438793059a17f621c8785063a033400b89368b7f00343d182ef006e00e44a085bf0c120b343c9855b0172151c43480bf019a072417d8784883f1e8c32a841f0eea03a424484810e1a1e4a074c7a3006e000c01c800b027217f42fb81a301d11c363d18039006e25041ed808507561e5c006800300161d241dc879f0c6e0d74428842f08c6190425486110115107e1dc879f0a9e20643c987a3006e22ac3cb870d08ce120c20f85f717061e141c68b648e1b0bbc40c879311561e5c3d1800d0006002c3a484e10e1922ae3d1847d13fd21761ae863490331e8c2fb84550f0919561dc879f07ba021c01e803b09b6195429e879a8cab111c3d340c78f4e1e8c042803d006e00340018039001625043a484d9152a031c3cb444785de07e44b787290e3a1e8c2de870c884314fc01e803b0a9614e43cd43b98f4600f401d83b90f36154c29c43b98f460ee429184470f2610e43c28655017e033421087748cab20cc3be824f05dd111e1ee855f0ca910e62fb87a288431e9c419877d05de002c3d1800d000617fc01b8039128217f43a484610902111c3cb43b98f4600f4419877d172e02e41dc8793084210e4386c5f70f0910e61778037001a000c01c800b0f12093a210c00d0006002c40c874907721e4c419877d007a1e8c5cb80b9059a0bbc18f8795005a0034001800b129a10e438681c903a61b2416889a4877320cc3be82ef007a1e8c5cb80b903f200342af852b08420b342ef831f05560b441dc878090671e8c2b0803b006e246a40cc7a30f161e5c40c803d172e02e43d182ef006e003401c894113ce0b343c982c314ca1df240cc78b0f2e1e8c177803b006e00342438483059a1e4c40c80b905861df416b8561049520663d1803d172d1e2e3d1803d00721e2a360c6490d811fc60258a808fbf065427646c18d820d0a3c4c0bf019e04cc0d1870c8a4b27f454b852485df0bbc3c445b9855216e233bc41b056f0adc2e5460f8eca1c8c4fb45938cb6278a05cc0b90b2620cc3cd833f066e0cf43ef885d10321ce40a98a12817302e42c988330f360cfc19b833d0fbe217440c860f052605840bb81a70d3e222c1bb460f91be1e6c307457b89821bf43b48449134603b41a283168a5b17641ab852d0655039e326890d094e15ea072c4a70dc502e633b859301ca20cc3cd8337067a217440c80b9052601c4039888b1656039a05cc0e5029e02e40a1815501ce1a7c0138a7b06f5053e0a78a128e730dfc1bc82cf111519de2c98833066e0cf419f885d10321f7c06a80db0ced1c5e1ab832a8d1b222c22588e68bc7197c0d383fb1116178a32fc37906fe0b6c44541a1834606844458b3a8353241c0d4460f80e201cc4458b2b0e2d0a061fd8a1304b2054414044a18c1e128431045878b0e1fc20b6c34f02d9169e01080ae895b185c48744058b4e1ce425f84c3080a1b8425684ed032a194a0c6c0f1031a04822f1c2c706ed12ae25589468b630dfc1bc8361130d07ee37a81fa8b2717dc455414b862e25e453b898706ea06cc3728a7f13320cac45e814b0bc6098c1ed859313f20a1207cc00f01f216c2227c71f046d0a4e509815e82630b5c3a688e9132e0df404781b1026225f422742378b02153428c41b9832a0114276809b046d005e07980cd05be05fc37886fb119a1bf4356865d16c60c2c50e82f7024604844de82931396005c049865f00f60e7434681b885c305fc17086170e8d270607d845c937f0dfc1bb81ad1115266e5d18ba486270d8c189812d159a2a2c5ea821c825b0c4c3048317025a03f446d837c8b3f0e742ba452b8abe253a1d8c1ad06fd093e18d83b0844326a4467824e81eb0c2c183816f01e904a609480b7169506e611081b883ef167c0fb852a924f185c585444d8a0207e42264675896618843b280c90cb6110a204c501071e1544204899a837718f40dd4439809611c44cd86910aa226e438e88c70cc62a4406084388723032c1c8465588422df2235c54b124d113633a86b9061507ee389846a823703cc37e81fb023627ec22643b18de61aa446486590aa20754280852913360ec428e43d7890218242a9855f07522702178c9bf05e106ee25485ff0c16130421783d701e619543638351069e065438386ff0cd61ae44638b19019606ea35fc6bf068527564ea86208c1b18342be862094570cac1518634944f109c2ee444b86b2112a377c58b0ddd288e4458a34942f0974194828094270fec12c8ab485e30324178462d8be218b2502c3db07ca165207bc005001e03dc0f780d7026526c6393876912de2a740f889b08bfb00e42fe498182ce2b824acc6110b99129e0ed895881c3038406c870a8873129c24f8439130127e6492859091cf239c047495392a6146a4fbc6210bd218b24efc5990cf1164e2488592938b103c2e249bf8cfa231c4d3c0c91739268621389a6912f) (ReplayFast.packedGroup 6 0xcfc19e87e111be206a1ffc26707fd01b6036875c8d7725a43a745b180fa010c35d83748007000c2d8414f8006053a39cc0030e71174e00185d28d1b000c34645e38006178a32fc0030cbd068600181a08353000c0d4428180060a020a5c00302950a4e00182928263000c09847898006285a3aec00314451d660018a128713000c1c44749800626fa162c00305891d0e0018924843b000c10e473380062632018c00300611cb600189868e13000c4bf46df800625ea34fc00312e91a26001895e8cab000c32a411d80060472334c003178918ce001892a8b73000c3ae45b7800623722b5c0030c6514f6001895c87f7000c1fd452780062552292c00312711386001856a888f000c48b443980061a7a1f1c00307c510b6001893c8653000c19443d980060f62206c0030eb10bbe00189128583000c48442478006241a0f7c0030d11046e00188f68213000c16040e980061b7a063c00311b5023e001889480fb000c4454047800614f2021c003011d00f600183f107f201cc0a181530d3e102c14288bb04b2091c047403b8f9e20ec4254039898619a427440378ac6109c023402d82121172006c5af06ca18e2005c4a90c8215341c78581081a17ac2f789d48007002c001800d0f4600b43a480370b7200e401d85650b6e00f43a1804302361e2a021c7a30c0e00ea01ec00d0006002c0168749006e16e43d1803b0aca16dc20a80390a0214fc177860301d21184240872d152a0e741c7842f0a4a1c2a01dc1ef006d00e601b87a3007a00ec29c83a8806f0034001800b018e1d0c384800d0006002c02185b70f4603a4240872d0f3e0bbc01b800d000600e40058789172624da021c7a30086000c244839900f9031e001800d00161c24063872d001a002c00187a300860e6429387a308fa01f2063c00d0006002c1778709005a1d243d184e10f3d01f601687a3008601f401e80370c120f2c2af842c805b1e8c006800b0006031c2438743090616dc23c872d085e11841778795005a10e4399831d002e0f82063c447018e16e2223c00d0006002c3c5800d0006002c3d18447002a279c2db8039006e25043a1870905de0b0c3d3478b93fe1cb2223c00d0016000c3d18039006e25043a18709088e149e2db85f708aa1cca223c7a3007200dc4a08003001a002c3848043007a1e2c38584470a66149a3cfc5f70e651e2e006800b00061e8c01c803712821d0c38482ef007a1e2c2fb872d0e6603cc0ea83ef0ade07e429945b990661e7a291c5230b7114b6291852c8297148c0a540f98a4603e2098c52302610a8e29182a290a3148c51540b9951e02e240cc87f01711e9e59f80b88f3729d405c41c1838202e2165c2cb01711e5e4e680b88f27148c536478f8a4627b21cbc397017114c629880b88f0b297405c45678ace02e23c0c96b01711df652580b88eeb224c05c474d8a462d82397c52316bd1c364ee80b88d9325b405c467b945e02e22d9c5b30171195646580b880b7016c05c461f8a46187a319c853017117f64f580b88b972a9c05c45bf947e02e22dac67b017116b65cb80b88b572b0c05c45a9966602e22b5c935017115a658680b88abb265405c455b943602e22acca0d0171083610680b88423084405c4209841202e2102c2050171083e10780b8874b0e9405c45578b5a02e2297c52f017115562d480b88417082c05c45538a4615a229ec5230e9914ee2ab80b88a73156c05c45378aba02e229ac5230ad514ce2ac80b888a7155405c43e78a460f9a10bc523042d085629182148843148c2da42198a46086220fc53d01710fde29b80b8877314d405c43a98a7202e21c5c53301710dbe2d580b8859b148c1c540878a460ea2042c5530171010e0218833010e1df2021c0430f2602143d182ef0f2a00b4006836f08c2121c23c82cd0bfa1e5a1b7c79f010a021c3be80c793fe16fc3cb4087810a1e8c0068039006e2504166804310321e4a021c08500860fcc1fb87a3007a00dc24183ca810b010c1f983f707ba0f6c3d182ef010e021401e8037001a000c0058749018e0dbc3c983cb079a118423e85650abe15643cb83ab0efa1e7c05c85b501e607e439786330e15046e2a68641082a11d408887a305de0034001800b05862a541ce877d0e1609fc08d436f818e0034001800b0e92010c2bc836f0f3e20cc2c7877d03d61e040e9845509521e145ab80bf05f50dbe063800d0006002c3a48043071e15342dd8579007600dc32088c3081a0ffc3be85eb123e2c5c0668784818f0034001800b0e921e8c3ba80c70efa0ee4240879706de1e4c217841f0f3e10840218579081b0e3c23786410952022c206843a883f11bc21080430af2163c3c084a9071e074c5aa843a877303a43ba436f80860fcc1fb87a3007a00dc24483ca818f010c1f983f70f4628043c988330f3e0f741ed8087007a00ec06387a310660f741ed808701d2114c24085b506dd010e20f877d0f46010c3c9856503df00ec01b87a304960b24124800d000617dc0f740438caa0f6c042804307561e5c20f877d001a000c005874907720f74043853b08a616d4319411b8b02114c05c82ef0c0a00ec01b811b0e361cec5df81c9171a172a29dc79f0f46021c01e803b0f4e136c54a853a818f136c063853b8a761e6a021c41f0efa1e8c22986c90f26010c3ba848101d11b263d1803d006e))))) (q (q (q (ReplayFast.packedGroup 6 0x38449a88390f8e11c417982e5109e0b7c0bf887507b621f45318b3b10060d1403e81d5012218a435888da84e325543ac88df04e2238c03e8947065e09cc0ad80e1107224d43e384d910a6002226cc8e300fa251c164880305a222c425b835b8c82164a138c9550eb2127446f81c904e225741a2807d06b60d5c4598071109e056c05f80e1004e20e438580d5016e1f1c17989c30d461aac466865b09ba227c4b48009096e0fc426c80af13e2257a4b4c49d096a125422d847d12bf26d44424955828e2554004495d84e20a041bd495591be051401e870a928f237c142807316561c2a497c4710952033449785ed0e6e278a2c9c32108e212a406681d50b02059c2c9892e92830bbc51d811c927b108c4f049398bee22ca49ac0db01aa1c2a498c4cd08f2115a495c59d15ae171427ac4bd081e13d2494c07d0655249e0cf84cf09f923be11788ef135124962b2891d89061822408c5531021246e17781b3000516460cf81b30872091c1bb42a1850a09f404f817b05410f6e1ed83e50b21128e2518644912b0d5c39c8377112a10e2084c1090bb5245e0cf81b30085043e099813b08f60de41ab810e89e707e4025854b08d61f4c0e882ad056622ea135c42909e609aa489cadf0429243e5668a8a85430a84021490d899a18da484c4870c11241e0d8837891fb1ce41bb81b300f91fc616485dd0bae10ac0558a628cf7120c23c83a6812b176404a89568c1f069c58a413980fe19ea080c101036204e402e82ef1365178624c84d88047108c2298477074a065c3f884ff07a228c401141978366067c2f040938126065a072c60f01c90c76307831c880b183c20240e78c1e039a0ddc60f0375005e30780168c8b183c32248f78c1e24a2462c60f118921ce3078872870f183c1c343538c1e0d4a15cc60f057123a63078aa08c97183c32548e78c1e24c246ec60f1699065e307819691b7183c4c948cb8c1e2bc2461c60f121922fe3078afc87ab183c1ea464f8c1e193a365c60f0d951ba630786e88cd7183c335407b8c1e01ea406c60f10191b8e30786e28c9b183c326486b8c1e21aa45dc60f1359100e574842f07da100a455c1b305dd1ece3bc830b150e1eca136c26d088d0f2e21283ca912301c403e460f8c1e2242452c19f008520ae21281b309f91b960ef82030dca22fc177872d00be09123f8c3a508ee0f223ebc4f9015613d2307c7d70bee20aa1b4c3690bde2a7a2f0c043018e155c2ee44058c7a1012294c6010bc10c762a28528837723f40dd4017863a005a226c603089913ae30184ea82cf1604307416582ce05922a5c54b0fe105b62ff816c82d717fc0b541f78a9207da44ac17b157d186e23f861a8e9b17fc49344ad8bfe12b226ec31d16c5124626e8490891b137424641b589ba06d225cc4dd0971122e26e848a8857137421544d989ba13621d5c4dd075513f627e874c89ef13dc3a644fb89f61d3227cc4f90e9913d627a874c89ff13fc3a641af835e1d320d9c1b30e99067e0cf874c899313243a644b5896a1d320d8c1b10e9913be277874c88f711ec3a6447788ee1d32242c4850e9913c6278874c89e713cc3a6442988521d32212c4250e99108e211874c899f133c3a644d189a21d32265c4cb0e991336266874c896f12dc3a64487890e1d3223cc4790e9906ae0d5874c83df07bc5ea83fa91270b5c1bd488d874a0ea243bc53308fa21da241c4830e99222e04285ad1686182242dc533129d204629783148faf0cfc19b833d0fae1734445881090a7051c196481986962062418c9bd17650ca6194827a8fbb066c1fd843914791d36418885b0e9a214c44587dc84e309c4194488b8e72066c1fd843906b20dda43fc2d10dbd21de1d285a98b52003c01648698dee17a4464823690a70cfc4294441871e11042f7823690bf0b241bb4849874a2e52418c849066e20c23a6c74d10a720c4424c5f7114920ee10a83149067077c102853b10cd205e003800f01c60bea098c2d7175e04c236fc6df06ee06b4123456b818e15aa3d1c2991559186630c843a8f3f14cc304479785de1e5a3aec60916860ea23a6c33d102d1b46194843904e6050c14946938c76274233dc0fd1335179e21785e70e6919be18f87d88cb3178c2e640838966020c4d3465383a621da136c26d033b0674063461b874a270228ec07d065909b6223837706be0872135c2ef06f905be123863681eb09b413585c681a3106401a40c58ed211f44e885330cf502a61048042812b0d5c4918379053205e40548042809b0cdc3ae885e80930bb45c587ff111a1e743a6804908aa14a2024c7ff0e9a140418d82ed171622343ce80491386093c35186a9119a19644648721009901263ff874d05da2e2c446879d018a02540fc850106360b7c0bf81a5071e102428e80490e361c9446687270d2e295c39a899d02de0a2c33780f4812b03443ff874d0a020b7c1768b8b02fe22343ce80950cb2232402686eb148e1ac430d866c812b03443ff874d0a020b7c1768b8b02fe22343ce86b5009a1a3c348871d0dd6291c30d8746809b07e418d82df02fe0c2c52b816f133a2f4c1458095009914a60fc850106360b7c0bf80cd0ade270c294869301e603c435186a9073e1c9c32c86d113122f4c02286528f2b119c50e425f8e721d240ce84388403097c100478b801e096c46f88488ebb) (q (ReplayFast.packedGroup 6 0x406080881d0406182410387e70b0214e447f80730bee20140668b390dae151c2f5871b102a24c4349881e841717dc40e4203903a11e440a842f0906203c230810100e61dfc2c082030fce082c40385f7100a088600b83e08417207423c8815085e120c407867b00e616fc59c8130840720742418203101d040640e881b0202205423c8609103a205423c8a650fce157c4078207903a080e03985f708aa2012080c81b103a01cc3bf81010fce0b5c2b08609124a1184407842f0406081c2fb8775100a201c36c80171355081e40e860908c201cc300839d143a1d2c0768807062e09ac1b182f2840701cc37f88c7134e1f2c0a7c1ab14c5040640e8101026317dc40241019036207403981310abe0402098c81d00e61824241810188aa203a05dc3631516031c268863680e71eb403987e7103a02ec2dd8131090e153c2c081b10202182429985f70db22014496871f0ec2053c40f860b0c76188424e837f06f213fc14d82dc829f20742fb81b1015d040628080bb0b021eb403987e70a9e207409884870b761dfc0d886090aa6053c40381010bee20543c78805085e16f438d871f0ed21cfc101881f0c1618ec2ce82e10561080e1b18906829f2074046881f0bee02ba046c1f90b02153c305863b011a165c393872b093a1cec3b7892a826302ec3d6881d0016203c244879f0f5a02ec254858100e61f9c40e8131100e17dc40289b7066e0aac3a485cc8263160432085f7100a1bac38f87610c42182c3c6881e81771eb4039881d103602ec0988807090e12a42408815085e118424486d908761bc44078b430bee20140bf89910b9216b42bd881e826320743d680bb0912120440a848709522d0c230881b00e61f9c098842f101e1b6438087348263205421784a9103a02142d686d9103e10ec305863d098216ac37840bb90361eb403987e7103a17dc40289910f4e1eb405d88070c1217dc402831b0abe203c12781a507fa102205dc3d7102a18242958085076e203a039c81d017601cc40f40bb8262207405d85010aca158440d88ff0a7e16740a781b10db21604305863b158e228415589ce829f206c2ce85fb101e10542fa863f090216043058a79120502ee40e80bb026201cc40f84a9029e206c295880f0db222e42378815085e1304488843a829f12a4305863d001616042cb880f0c4207c4030876104921c7c4304131903a04c44b1880e829710bc23184c10b5504c640e8539017612a4005881b1116207c31e80030c1222e44a58b43102a0e2c2608599075e0f0205dc909103901ce4b1880f00e614e444586091036002c243407392c6203c0438073102a24c445c800b0ac2206a039c5f7100a258c4078465085e01cc40d85610c12121c25485c9039204c2039c5430a02002c2c0848713de0bd41db4065817620040a581e3103a01941038073122e082c19c831882972004032807307aa02ec10182990f8a053c44e814b06c217320a7c8b30c16053c17d88af170e09c404188a280e702ec4008065040601cc14c82e504420d8450885cc8443227416681f10392078c11d823d103a162c1108883091a1eea172c14b0b9a02ec400806504060d840f182e4829702ec400894100ca081c105807305320d5c34f8a7f06ea22a404f814a87ab082c58743618676228c17d4329830e2c0205dc0bb10010c661ba83570b9902ee41b833f01750c1e18388a506f901960328315106e0d5c447430783660df2179c5dd0bbe15c42914065900201940f1881d0bb20aba032c80104160a64122806505f6230400f80e313922ae2095c4bd09f90196400820b0532001c12286e50bb201942e6812b05cb0ce440e412b96de04aa105c0731002082c459872d16020d84485420b85ae22bc155835480e70a64400820b103a01cc157c3390b99082e3cb820b06320b944e482af0146262a172c0730b9a082c55c8bdb066e20da169c3e5075500a6014813a8533000c400402b806e00ac3a142938c62235a08dc5010a862a8a001c003035a046a147c9190df2220a08dc2ef023509c631d88b284bb109402141e9840a22320c0c181018d079619b87ae83bb065c27d41bd890a29ba0bbc4230ba90266274809909cd04e617781b1090e0df409c804305320c520a9c1b106f9053e16b891b06ed04ae5ed81e3102e080c4a1812b01fa0772049c1210126048a087c34f0c4d03862d9821c815f0dfc1bc824706ba0b3c5d685cc80e7082c2ec4009866e0cfc3f6886300121f92036c8d30c1a1c74009858907aa1b8c4628699004206f40f98253051e0c1a010c649070e073417481f3037d004e3068aef0c4217a428c872107262312004c8df00120f741f2825d0ffa276438580730652009c010801300da02bc3e384b9021d02be46f800907ba0f943fe870b04ba01cc19481e5100607a441c8789039215c438b884f0f4a1154442831d11661df42258aac80db054c3ac401391be00241ee83e50ffa1c2c12e807306521e24013806c801303843688013029e02bc004814705260546038851c815f237c03a815f028a050c38580270816007c142825907e602bc021401381c2237c00981a30eb206ac0bb83fb02a21f1c0a2814704b21f7438580090e6607a40f288b110720d6c40140e192aa1d6413883f90012125407082d31122056a070c27107f2002417284b512aa1d6424e88df017e) (ReplayFast.packedGroup 6 0x20bc411863b01560ce425980730ba61f3210fc08d075a20841c780970362182429f82a7106a160418785390fd20d4c1aa882307321acc38f85210ca601cc0578839133e266c0768493043e25da1ccc58103620e44057883887231dbc3b085ff069618ec51c8621097a127427c43558fd220d42c081b104be01cc329871f0ec21cfc05788390c7618842c3849d081e13fa1a9c581071e17a42f5860b0c2208dc41c85cd0e461c7c1ae865b0e7e18d41be890d0b320aac41785c708ca1862187c8350b0206c41d680870aa61b5c38d830f0c16184441c85cd06ba18dc1be84d10e590c3e3018501061e208c1738747085e20bc49888390c76082a187c25f006201cc1a087cc854f023404b81b10cbe2084304808514ca1fa404683ad010e208c30882e7054e20bc498818508b90a9e30185e681571194217838f087621a4045402987a20fbc1e780ab005102364148a0701190a96263846708062b04335416f905605ba10ac5810a9e10bc233864100261ac437f88b710ca0e842f682e90d9a2b0441340138952231c38e88d316461284009418f81822312046c215104220a43048b1b031e20bc30485650fd214fc41a808d085e20e4152829b0b990a9628081f90c061844173866d0d621ca45da8b410b321ebc31a8345048e0c3c0d6805d171d063e3048b1b1052140410a88210aca1fa40fc86030a7e20d43c18581011a20e40c7864109520a6c411861105ce18843ad87610e4e1d1c38f8aef061a274a14dc35d10a102360fc8b4f0119085641a88290c122c6c2b287e90b0208543c688390c1618ec2f289d100e61d6c2e9862109661f3210ac8350c1215943f4882f059a0a6c41c8363127e2c0431b8315054e061c02182150842003c00383dd07ca042c1cc83ab09a60f2a14dc63b0bca0d544eb80730556174c47e817b93ca208a084c5f7075a025c04384570c12133c2a980c706ee02ce1af891706fd02461a287af009611cc2a8838f075a20943c182fd063e17fc0488501010e0b0c204882f03ae0404016845d016203b45ef86b1118e1c741244091868a1ebc4128783010a02cc080809105520a941dc4101812e11e2059c31f009611cc2a8838f075a20943c1882f074e10bc07983a9165e07c406580c1060a1ac4463871d087612c447b409185fa0d1402584730aa2086c1c785a9073621bc05980911026010a059c6d30daa2334463871d137209ac46d843f0be202cc1244097801620d41d681010fd229942b08097075e122c32a829b078e2082080c10907e61ebc08083910f9904262a8800b106a11bc254838f104a1e0c41c83530c1618f441085ff07fa01cc168837f06ee062c1a2817b122a102c25f89b5087617bc219810903ae073412486510e3e1d84158410987fa01cc31e860b0aa211bc2548663148e1c443b6871f09da189c3b0840f0b3218842bc810887fb18f4305846f0952074c37743f380160fcc41a43af801620d41d682d714ca158404b8655008f2f5402389970cd10e460058835075a04441c887e905ae29942b080970b72122c32a829b10410e4600588350bc6208c1c88bd507f602ba1c8c04b0aa2002c41a846f09520e3c412878310720d4c41085ff06962eb4168837f0316102c1c8843b04d61c6c39188cd0db6263c4734353812e1fa4005883504da1ebc08087cd0bc6174c5d6882282030ff44a640979072002c41a846f09520eb43c182d714ca0ebc21287af0622122c17e8775128214042a185fb012204042e987cd032603244dd833b0de21bec20587270cba025c4de8352884b20e441085ff075e1ebc00588350ac20b5c23784a9075a298c1bb818b068a102c4dd87cd0bc60fec41182a90fe22eb2205c63d0c161bc437a87690ec21c4c313862109da16642bc8878875f20e431e860b001620d42b082d708de12a41c78003117220bc4a5842f098210ec1d786f50e2618721fec00b106a086c19d83410b9a01cc12f82d10f5e248c5b843f397aa0874057429b8f5e118423c847d1052002c41a8bd503520b6c14d827f0e121f340c980c913761bec37b865d1192049c08d803f11d50a6e17e87e916e2253404787cc830b0de41bf8a61030a0a6c021420b91ea053419b83390f3201cc164820b0b0218441f9875b17850fce41c859d0ed226c441c874d15d90f862db870887af1f8c2fb879887ab12fc5c443c1893e10ea1b0c4311189025e14b8096826f1dd45734067826a019c09b431985da19cc3e242f585da0bce5dc87c485cb019442642e18c2e206216ec64b06150ae614f832a831f11dc266890d1056091a078c18f06a203c212ec91709f213fc268825c81e303c40b584c302e9060e0c185e08563183431085890dd109ae2f78433049322b447b424385d21b0207bc72d048603da04dc5c70136171211ec2eb1131082e0d5837e840f031c1bd419f86f2067c1bb417982f2010a0cfc19f018d026e04d82b884071cb418341e98a6e07a2098c1f90b7a233c4b74101975a248c2e6401788e2005a039c20b100a01cc40d8337067e19643e54017802e1c0a039c2030fce04043208073103a164c09842038406203c40e85650c1211f440a82070f960404039880b0efe18cc3448b6f100e091c0dd881e840f207419f81308407002c080c81d00e61dfc10186090202203c2b285330fce17dc4028991063a201c19b80950b99))) (q (ReplayFast.packedGroup 6 0x220c101803d00e607c447988b30b9a0d2c17385ff02f61d040e3888d04ae22741d4839b03da1f1410e8b3683db10bc07989db08ce1fd20bdc5cd05ce211c3e2816f01e6276c35b870507520e6c3ca40d9942a1d0201ec07304be1f1438682d1007a108c2ef858f0c5605443f18023096603240bd889c807b22cc0f8803300e6097c3e28871037605ba013c2d100ea269401381ed01b20f0a013c2d1134a01d446f87410712009c5ac803d02b5080e2a788af06821f8c2f182ae831f1554315417b81e6119c4e38a4282df223444e4151835612d40a3815102bd053e265816e8173053c0fc81f10a7e153c05c88ae829f15442a781f90452089c29f81f105fa053c2fb855907522234046839b113628a40bd885b0f8505ee07980cd02a7119c352414f81722202056c5f70119029e2ee85d7085602b404080a70213256c10c40c5818a17dc3d740c5867e1ea41f087c70c1618f40bf84a902121f0c2c0800b0c421ee43ad87650ed21c5419e8073059204dc06287bc826f118c30e41098bc628da080c3d907c612e2059c08d106d025e55e80990cd502462ff83511196192c42a408d801a20e441287830c1602cc3d780911052023423e8483105e18f40dd8b29104216042c5883500e60b442e9892302f5024605987af075a025c04887e9021220d4532856105ae0c44080867b105e053c3e689a70de223340a981370aba0ea4079830703e20d1418241538dfa10bc239874b0a5220820a7c0910fd2025c084814f1069042604887e9001a20e404b80b30f5e11cc1c783ad0c161e0c31d85810cea1f340188823041604dc29c8609020219ec41783a9030e03cc0f886b1092502460068839012e02cc3d78473071e182c3c185510096024430381010cf620bc11f8109093a12cc3e681ab02a620d431d81870e521b543b6875507760e2c207859911f213ea0a9c097021212cc3e681ab0bc6208c1bf82d117590496065818e8213003441c8091020220bc04b867b0c0e02cc3d7804b0aa211cc412878302d2040c045840f0d221b5441a886f073a065c1d481f106fe0aac168823103a601ca048c0b30f5e012c10d800d1072025c23988250f0618240a981690206103c33e86d510de0e6c101882f124e1174076808b106a031c042810910422dc40488a4f0249022e1c7860b0c76160404586210bde113c3b0420381661ebc239800d1072182c217839d010a20d431d808a82071544239838f118e1c744dc810282d3012c2a88473071e08941dd86d5118e1c744dc826a82a7012c2a88473071e20943c1849d096212cc3e681ab09fe103c1dd86d5118e1c744dc826b15f223da081c26b087502ee300839d0dfa1c9c58e83d2801b00343d780b38166054c24480971051003605d808d012e040c41780bb011a003441a84cd08e618dc12381b30fae13f424e840f12620e6c2a6838f0b020da2081c0bb040605a4410808d08da003441a87830c12025c29c81870fd22dc43588102840705a441080bb011a11b400688350f061d2c0c386fe82d302ec046800d106a0d8c3048315127e16040f887fb0a5d02ee0b4882106c618dc05d84ef015d05a605d8479105e120c41484610222003441a878305fa061c358816904fe2dc20c3c38f085e231c38e8937087623ec11b80cb018212c41c34169817611e441784831052003441a81690e961bfc38e88ec82d302ec23c882f01e61814161848310521184006883502d2040c3f441698a7218dc2ad84d10405040e1c7854d0c0a03cc21788250f06012c59780cb018203243e681ab02061bc437d86f70dfa197434588c9089204941dd823702d210642f882dc82070e3c217843b093a12c447b871b0e461bf436d8449077612f420784fa8177025c414847d105e02ec3c68821030e04440818300830f20840068835104a1e0c3f48b71042902ee04b882908fa20bc088800d0176040c1808821049a0d8c46a893f062e10840c382d286030bc41f087cc817720bc300800d0fd202ec2cc82a3060220845b880f303f20bc43e6830f0b9a0d744ec832f0c6e12641d5430f801a20d4173830b14661ad2180c36311aa0ca41d583e508422d7418a40bb8fd220bc217885d104602ec18f80f305ce184422642c3868a0d7418482e7104502ee49f8820801b0034532800d01661ebc04683ad0fd218240428087012e2f544988917105e02ec1618820801b0c3c414835306aa0c041878445091600343f482d717aa0c1a006c355061e11142458829054e0e74300838f0f5e11841618b7310420f4c05d84bd001a245a1aac30f06aa20a2180c30f10520c043d78355812e121a180c36310420d7441182e70c220d141878829054e11841808353820220ba180c501085e0c04234430f854e140423e852b0abe20bc3d7842f17aa0c3c33484270bba0d4c31b834506c60d7441088230c220b9c1aa846902061fa21aac21b16e213aa1a9c63106ed0c3e15382d105b6031c16b8073048e1fa42c586370c6a061c2cc831711a22082153c08517aa16d42b58654843f0b440394153890e02ca068c04b0a9a11cc43780d1077504e630587610e7e1dbc31085c50c4a127427a40b3843e182404683ad0006025c0d880b306c624fc05d88108167087c04683ad012e000c09c860910720a9c2a982db0166054a153c60b0006023404b86090a7e02142988355106a) (q (ReplayFast.packedGroup 6 0x188c2dd8669084e177c2bc86eb0e361c9c1e3803a8177157c241825d029e24f2053c21b011e0dbc2cc8047014e21ec05d884103f219e439880cf0d721ee418f80f308a20c12067c08f008e0a4c0cb40bb86c6065c08540a7808e03840838840811f2f54023885d127e18d42e6834506ce091c06380cf1082029c21485dd0ac2021402387f305ce023c19440a78c6a091c1b380c7019e24fc02380bb0fe6158405382a68177011c49f8635048e0d9c06380cf1082086c05d80e105b9033e2af8a26817718d42fb800d127e011c42080bb0f721e4418e408f8636086c02380e10aea21ec19a808f09a902ee1b380c70dbd011e19483ad01760e9c02381d50aa216b4067810902460c4c422412382361c8c36d871b0dfa0e3c1ce83b708ca10bc1e98487076a137c2e441098212033c05d80470436042c3d841098176115402340cf875a02ec1d380470b5a042406787f70f79033e05d8047075a0e9c2d68109049e02fc0d280ed0636075420480cf007e25843ed410983f20c6c16f855103aa167c477834505560dda05dc3ad054e021c05d8bd503520b6c07086230b7600ec49840bb85ae15841538bd5035217e405c80a314c502e6084824a80ff0cfc3d44047875a02e416b8a650ac20a9c5ea86690176011c03f8543075a122c3de8429024615e416240bb97aa2994088848b122e298a05cc0b90fd6042c05c87eb06c602ec566812c81730eb41d385ad0f2614043fc81ef0f5602ec10f81d90172046a0f7c77b08da10bc11040bb8ff20eb41d385ad032e0d9423283ad0f2602ec259808f0f91038636f85f7001a0a9c42181ef01c21e443f9831d83aa0c72070c45501c107be3d581ef0f710a9e04282a70c1107be12780cf0f5207bc44743298bee00320cbcbd5032d0b762d68397074d038619f83370f9207bc07f403b807603840048363020e24fc08585af025a087448741079602041c0638b0e821709041b183a7127e16b42d782dd16022fa408542dd801e20ea120c3630a56281c18b863704820a9c194831517aa244a070c03b0012012653282d700060d8c1538a8b17aa09042dc861f06e206d4245802b80fe268401b802b17c100ee19f803a806318f432088b10062212c11f8835067e1f8419e82dc8063190431e88b1047e20d40188049079e038405743cf8062012417e879d07961f0c00b866110ee226a188c31100c90f2e01887fe818710cc061843c83f707ec52143c78abe109c1cb89df0bb909ee0ca88ca84cf0894050827a817710bc280838f0176215a081c38f009611cc3488695118e1c7408189b90cfe23ec5778b110962089c46240d98906281a068c38f01a101ce06c8072804f009c039415182a201ca07bc26701ed0f0e2c88072877323f403943af8c1e01ca1d5c89500e50a86150807284bf097c0394399908e01ca1c5c78b00e50e2643f8072870b217c03943838d1a01ca140c28100e50df6386807286d31ce403943558f1201ca1a9c44b00e50c961338a0480f3099c03c430f864a01ca0fec1fd00e50c1e47980728603237c03942ef97b601ca16ec53d00e50b4e293807285a32cec03942cf8a4a01ca164c92100e50b0e21c8072857f29cc03942bb881a01ca159c26714310a5e52c8072852b25140394285923e01ca038c07100e501be037807284eb09d4039427384e601ca141c2bf00e509e613c807284ff099c2ca425b84b601ca13ec2c900e507ae13381ea84c7099c131427b850601ca03ac07500e509be13e807284b30a1403942578b1e01ca0f0c1e100e5078e0f18072849b0b3c039423f8bee22ba11bc4a9118e1c743ab8ad88463011413741d183f2012c2a584f308d61f4c0e88bdf05660ab432489810c9908a60488304844f030450142258f7e01ca018c8af044a0cfc3f08031111d08962fb883484470d741bb421984b201ca10ac295052e1d3a105c27b00e501363098b04802b013400a42038f5203cc3ed41f78362068659b8072832f08741be407b80f60aea0bdc3a50b9505d61d283a90bfa07c42cc87c082e30ad45ba416f85de0dda0b5c2e70e8d048e280812282cb108c229819682471b5c05cc0bb0e3501ae46988c7072628844b340638a92167420a841b0822130426188dd0a0e23641c181f6807b1da446684c306a205c40b5816502e900ce0798ac1110d006e56086cc800b0014056803d019a018c113822313861aa446486ab0cb619fc01e8111045207d4019847115aa049c0918897070a2c1c512819301de22fc335864b0a0619941ca851f003615fc0354063807a088c11380cd13861aac33f803d000a08a4113855100c6118424184791202048a031c0050a7e182201ec0050a7e182405c81f103f214fc002875d0f8e1184305853f0eba15441d483b90f720e6c1d2867b0b321ef431e84c1085e2412002c0b9044e14fc0fc81f11166153c2a888af1106080c0398005106e00f43e28073067e1f8c19b81a10b9900f641b82d108a2223444e82df13b61acc3b78337134623f42e640058a9e22bc05c820300e615444418229044e14fc0fc81f1043600f40bd80630f8a00140b74063966e08742ab83b8800b001445985cd0c2e0d2c17382d10bfe0bf408889db0d661dbc10583f70b3218bc25e84c10846065c1bd84fb14c20fd403183cc841717fc1cd81ec82f702e40fc853f044e08a42a788af0aa2) (ReplayFast.packedGroup 6 0x7242ff81d70c7a182c1c784a908de0f7c0ff86d50e221db42be8589007204dc44e80fb017a060c22f839b10de27cc01f81330316087415e8287118500c601880dd002e0a6410d833b0b9a14b407e4027890a009a029c161002d00c601884e1049a0ec2018c29904360bec07c8306804f01740d7813a803b00c401387c5003a005c2a788af0077011c015c33b0b99007601d8031004e1f140d1854f115e09b401581a1003a0dfc0c08378803b17340d18333016603740c2815b003a01e201dc0310a9e178c4574027843600c42a788af0a8a075c01d80b302620204063837d004e05440a380530a39009e10f858d0c560a040134053829a1d4c18081a7075e0a5c03a80530201031e00480310436153c457803b0c1614fc0eb85450262031c426831f0bfe162c0a7889d004612a431e86210eb623343b48174829f21343d08871001206ec06740818062086c29f800903ae15142a788af007604c4063884d063e0202093c51115b21bec37a865d0e26064425184aa8113064c23880c90cea2a141c6867d0e22049c5d484aa8103005c42680b30222033c178889d074a05e40408359029d0206067814f0102022416381b506e905e655581c105f5053e109888c818f02cc0ec835712ae1764254863d0422083c0638017032603240fd889d074a25e42e0842700a60efc4a883cc818f0d5c34f836b018d04c6018854f115e15142e68131109a0cec00b844707f6069c1af8178826300c42a78131095211c42e685450012001418f87790d621adc35988c711a61c543b7813f0886144431e8b2c827f234c46386bd06960b9c2ff84710c2e1e8443880c9019603040a7866d086a18f4505834d0e9a183409f82910809059631e82b0829f17bc28285030a121944474843a826300242e686170062153c45785450f4221c40eb83ad02ca008c1de889d085e111c426800505ce0d2c18f81ed08d204c400dc3a10a0a006a098c467085e04443d984690d62231c0a7403b8062153c457854503ae05fc01d816500462274101884d111e0d5c19e82d0807700c42a788af0a7e00240eb81d50222086c18c863d066e0cf419f892f0b9a005c2bc803a806300342a781310446075c10d872f0bee02cc11584711716033419080090a7e182c0188337067a0cfc49785cd002e15e4288838315b201c43788355029605ec44d422b8a7e2472111c54f0f85088602587c4842b0aa414e837484070b7c0028321019a03cc233856f04561aba0f7c28f01ae03ec52281830179079623b84c909f9076622388ab033d075e5a8800d0aa2220a033c0fb00cd05d60ba888d068a0ae20e8c28504fa099410541b3866e173419f85e3002d06b600685df0bb614d42ab41ab801a0c6419081aa82f30c5418b821102f106ae1888bb88353140c2bf851a802312d425b8010834b0f2c00587f2833b20040cbc00d079504fe30582e706961a8430a813f0d0a0ac20b9c5f71001053e2f78509087d0126254804882730a2c2e34131817604b612f808e8247068c00b411b84d2130c13b409b82e6026a085c1951012049a004c939001220e2084c71d118e12a411b843b03ae09aa083c1ab002f005c3f140ff842a171c144828b0e9d033e067819e81fb0d5c2ec895709c2229c108820f01fa0cac0d688bd04c60aea070c1b1059d037e29b806103d2186c216405581be015409d40d98d8a1ba2056c04b063e089c0e8405b8c76179200bc0ad01b21e3402d87c901c21ea419080d9001a1f842c087510f9e005c53489f50556088a00bc0e101fe1f543e785330c12005c24140ff80b61f2422a87a881b3038406c80ff012a29a206cc00d0fc21f9402d87c90262036453440ff8f5203fc3ea87e500b61f2400687e10c76164c00687e10c761ea4066817f0f9e016c3e4848310ee080c3a8856f0a9e1bcc2c081f10d4e1df42cc813881ff016c22a87c880b70f5c3e8805b017609f41dc405b80b61f54006800b0fc1016e2b280ff00b61f3c00bc5f7011a1ddc4a786090f5211f400b87da81ff00342b287e107ae1f442fb808d095203fc14d87e481ff0cf42cb827d06a607c450785b080eb0514187815b00e201d403e84970c55038619e825f14d1036629687ce814f1afc46540858e3a231c4dc822711ed01fe27f84fb0992123a01dc21f0502177c168842700f900ae16d81a714c20dea006c00d014e00ac2fb80ff011a178c03f400d810a003406c803b015a0e3c254863d0c16033419e89b5162e087c37b85791192046c0e4837f05420dda042c00d01b218f401d84750c1602142fb808d019a0cf4254838f136a087c41f40d98056067c07f80cf80fa06cc32f400d801a17dc004808c807716ec053800d019e210c06c80e10f4a1f1c44f85f7011a005c01d40e1819e036425488430c7a02b407080cd005603fc19f85e30fb607ec0c5865e81c30bb405381e5067e03fc2f187a8819f02bc3ea85e3011d02ee2fb833d011902be2fb833f0119029e023808f80561732024c46f0ddd011e023874905b601f2023c379033a1d22015c5f7066e0232006c02b043e17dc19e800c80572f542fb802b122e02ba015c0470056029c3f985f717aa19a42b0808f06de012405c80a3015d00ae053808f06de2f5429580bb0bee00344218669059a00ac3bd82410f561fe400b87ea814f029c2fb800d17aa02ec2af808f06de)))) (q (q (ReplayFast.packedGroup 6 0x1942c586d71106158c157806111520514196851d00be02e2030c563001a0bec433811711460714494401d86fe0ddc0b8807c8007068411f8341001a00240d0812301ba0bec0e4858b0c1618f4001817317860ff43ad876111061c7c1f584530296227410383a50381000e004863d0c16162c006800305ae224c4e78bc300921d6c44187690ac601844b280b90039002604f8179001203a42fb806f0206190408c84af032603f442680f9062e03b417d81c900e6059c082865b134e2272076c0f9062e03b42a786410b0217dc3d08871017e11c4009867d0e221cf408f8121170208b425e81e70b8d03f603781790232040c074809f063e064c2a786410b0216ec2fb87a110e20324238800b05e2004c441889d0cfa1c4409088e101da12f419d85cd01fa0cac09e82a30d91040e08180e9001217dc457821f06ee03f40154103801203a42fb8103115d027e00480e9013e05ca0bcc009041603a20a4c38f02110466004811906f205e416183768207087c0a440a391a61c744a9409f83c609f41c2837f01fa040c040809f014600a42b981d0842709f40c2411982320b0c0a440e981d202ca004c009055d05261bb837f02e2040a074c88f001303f40a4800906f20ddc0be80e8841f02cc17282f31722270a05cc9710171081e23f82ca826f2134006884a8263252444e406f80de0d04037802b01fa04c448b81368267216c3d5406f826601bc1574133820e081a06fc54f113a119c3d081111106123c025838f01be1bfc36a86c7077612f4099420d82de1ec2105c5f7000e1f120f3c5990279057617d815d028a079a0dec0dd05f5051e09180dd0379050e18285f1000a2cd209dc1d3045e1a3c34888cd0e3a2e6c59a4133881e13f2052c71d118e17bc2198721049101c60a1872c80df041c07e8378802f01c40378017014a04ec09984810ebd01be0388053002e051c0a284b9057e01bc105410182460dd41618143065e096c139801702be036c06a81008417096c080420786fe0de408c82c2840702fc0ae413780120dec09b82c283fb11dc0a7414981fa05220fcc2d31156068a0fbc4fb033e176a08ac0a701a6192c08a822881a7192c03d8234814f28944f4886b014e239a03dc0d300f507be0a18107040d07b6229817483c314740a1804282df0b4c0bc8171058605ba0d1c37706f20a0c48b41318262068a0dac19f07fd06be457854d110501be03783f907e2169c12c41a384320caa0d0c33d0165067e1fc819f0b9e06841fc800d0c56068c0bd41ab801a16ec203803e8347033c01541a187ca06aa0c3c00d0b76061a0cfc19f019e068c2ee82af043d067e0cf83f90ae209fa0cfc1a10552067a0d0c917034106ae25d81a7820e0dfa081c1190206010a0d1c5d109e20dfa0cdc00d1002003418f81d91099066600685bb113a119c01f418790e21e84441880102d200fa0c2c12306fd060e25e80ed0d9105de2298176813716743ad87630e4e1da437388b515ae026c54e415b88e6012c58989ae80af015c06d813a829b0d3c1a8865d0125038e0a680e280ef053403b401782b6005a0afc15f002d05760ae8016830312dc00b417b896a005a0bcc19b002d01c6038801682b3056400b40db81b6005a0abc157002d05c60d3801681ab035400b40dd81ba005a0a3c147002d05560aa80168287050c00b4145828a005a0b0c62306e5054631184da829f188c26b40098c6e00220a4c635001104f631c8008826f1344004413186da002208cc3670011040e1b2800881fb0d7400440f986c60022056c473015903de18f8102812f00e404b40338c0a00ca070c611072100f62ff803c812700bc04940638bf6018a06fc465030d035e07b827c81a70d3c146406b896201aa063c60503d902c62a78170815310c41e0409988e212aa014c1e30051020616082a080f300342c6407585da06aa039c5f7060d001e2fb800680db08e43d1406791060034440405d8f4200343ce403f8f8a00343e1403b90e20034436403191520bea014c27d0415007644e81e9074a14dc1e280611232159c504802901be02a459340198c9608ba003c019000e004601d88ae800f001c00c88af0062213400880d705f62e1c0e481e3177e200438d871f03f21c9c3b0896f0012038412f8959178500461cc8031000e006418387411112005c19d85cd003a0e2c13e83db0449001e00383c5003222bc01882ed05f60e645c381c903c60c1c400825f0b9a184419d8017007600fc008856d03820e9c23d80668023068c17d861b004e121409a81990ebe010c0ae815b042a004413a82790aed00fe2a780b10f4221c4088800b09522f0c44181670ec2186c32d871f113a0c34577842f08c6190c069843c8077190413883c3059d001e0f08889002e006401581e1000e003c12d8073041a0e2c198814907b6099c021401980320784444803b002d007612d8353042e071a00cc03f03fa20041d683c50b7600c442687a110e207dc1c4821f07320bec004801d0e8207242ff80b10c7a182c254805d113a118c260842f00ea260c07680bd027a01e43878711119a1da417f8401118e08dc08c806d003210f203cc42f0982182c31e813709ce02643b688d300d6195c306864480eb1bf4478870f0ede04da02ec44503dd00fe1e28031109a1e84438888303ee0e2410f82ef07320bec00488010e82) (q (ReplayFast.packedGroup 6 0x45c1f38059005209bc2bc807904ae2f0c54280770ec21db40ab815502b21bd44e787b4805b14041e580250f8a11c400482e50bfe1e84438863d0c162e4403a82df005a16942d18033162e2b642c486f100621d1c11e843101c900ce254847105be21f400485ff0c7a182c1c98031039e145c5e1875b0e8e08f41b0403188e212a431e860b07d218a433e87110eda20c41d9402d8012182c31e82df004e140423881bb0bfe00c458b8ad90afa1624378802d0ed208f41ea80e480630024305863d05be009c254847110fa14040dd85ff072600b40e7851717862a143ad87610cfa1c443b6823d0dea013c313864704f500b6254847110fa140417b892f05c61aac2be86e30cb62b52013c471004e2c5c56c85130e6d009e28a8511125d009600480030222001c059860b0c7a00940ce88010fde1dec2dd858109522f0c0d2875b0ec21d8c3b2803510b61da437a871f0dce1c54075859d09c62a7456b8bbf0b8e139442c84a713090096001800701660cfc109400f8a02002431e860b000616042a0809b1785000e0d085f7001e220c00185bb035e1e8443880090b06182c31d800b067a02cc012821b00b60ad432983390ada1c6c391871f0b9a0d043b486db0ec21cfc08385850c42161c0588ad3093a129420784190b3224cc37186cb02c61b3c013802d109a17641ab856904220dd445180430142014a016c5ff119628e2013c009097a131c27b889d0746118423d822110dd00961a088010006003c44180090c760cf4059800b020e00dc01287c508e6022c24e82af02ba0be445182050402071c0f082d506ea0914193809d02bd0096005810710020cf405980dd037a077c02a82af113a057424e80aa801f0d04007401d88ce10bc00489db05b2031c23486b1098a0e8428188c70d9a0fb4365400f8012000c00e800f124a120c012805b0f3d00960b981a0801f068419c85cd001e0254526400f801200740d08031043621c43d080030672173401387c50a9e0ad40e9805b020e18ec30583ad0b06003c44e831f005a16842cd803305f600943ad87670ec21bf434b86f50d8e08c40e582a4806703cc18f85ff0f4221c431d860b017e228c0db80410eb61d9c3b086fd0d2e1bd436382310549009e2428026801f0bf40d08003001200c419c85cd0a9e0ad402d821b003a11dc01387c5063e019c0074027820e037402b802705f607ac0e18928805b000c2a782b5016200cc3a286970395003e23b83a5005a107c007814505660cc2012c0f3001217fc001833903a6016c10d863b0c16160c2c28621093a1294029802503d606dc01985a10b360494020403381e6119c00180b100da1cec37e80328083119c15a85850c42129436586e90d9a199c34d83a104aa28740a98707008a010434e806880db00242ff80030a9e0ad42c180b1159e05343a24067843607c414f8a49027500c600481a1003a041c00185bb100201940a380370a6e0ce42e6804700ce00c40a280bd021a0cb2033c8a305f208143cd820104c20542023c53708ee0e94424888d05f608ec3dd40378012000c31d860b0672173401b8769153a0d144e78071065900de00185410012167431d871b0e7600da00ec0bb003900de07a8bbe803b000c00487a110e218ec305858309522f0c3ad87610ec61d943b4871f0dce1c5400e81d30a9e161c22c8b3515de19dc05881a9082217bc2d088d914720d1401b87c508e2209c5608096806f048c1bc401d8012068400185830c76182c5e187650e2a1d8437a875b0ed21bf43d0887110020b9403280370a6e011c3e28113113a0e940f488a305f60ea42fe806d0b3200743a685cc808f200409180dd037a061406b8030806f00242ff87630dce1d8438f875b0ed21c9c001863b0c16160c2ce85010a822efc56b88b50b8e17141ea811a806b153c2a081331001000e01b83410342000c023809300ce04440d5809f071e017401d800d0b1607640838073033604dc0b981d303ae012c29080f70f6e1f4c38d87250e4608c415686fd0cba1b6c1dd886f081e00d422286c7091e04aa01ac3a3006a1b34560815a813f017401d858b0a861b5c1a0871b0e4a076403988cd0cba1a5c09b80ad02e5024e1a080030846011c088800d034200240ec8107026e17fc03981730336027c2298023113a066407980b503ba12f436387070dfe197435c871d12ee173404981430611024e0838345069e0d440f78203012502d6001800d036a06040bd818f02ed027e0e980030846162c00488d113ea166415585db06f607dc0cf8325031207f427f407385ae069a023c00d0f8a011c1574055878a11ec09a805501f61d02037c61702d501863b488cd095a060c4bb405f8c9e231434181410169012617e81ec806f08fc0d04003834208fc1a0803704360684004863d0c16162c0068003007e2f0c1fe875b0ec21d9444186fd0dea1c7c38a83eb0226114c44e83a5009204dc3c288a305f60ea40f58211077e109c08e4049801a002401b83fd1106162c31e860b17861d8438f83eb0dea000c01f875b0dfa1d9438a8113113a114c3b488cd04360bf418f85ff02ea0aba01bc1a1001218f4305858b001a000c01f805d0076067417284a908e22f0c0dd875b0ec222743b4871f00be20cc29d88a305f607240ff80490aba0e3444185fd074a166401b874d03c2173202fc00d05ae) (ReplayFast.packedGroup 6 0x1ac09f8025978618341a185110d8602a43274021801217fc3bc80490b990006007831f002211c400480030032008c000870f0e321c44466865d0041008e007831f002211c400480030ee61db432e86b90043231c4dc80a68003006400085890afa003c18f8009002206ec2ff8471095218f430580030072008c46388d313722c8c58c8ad502ca17cc36586e3118a1b14366802106860e7c19182510e9a15d43704023863e00242ff801100061ac433e8a2507660d1c1a783430c2a036200cc001001e0c7c00485ff002211c431e860b0006032c06080190e1e1c643888715119a1da432e869701e2231c08481150a16145c21b804515661a1c1818232803303040658001001e0c7c00485ff002211c4254863d0c16000c00c87730eda1dbc35c86970212142c28b8437037219c443582428033030406580090bfe0044238800f095218f43058039004614140e682e9003219b438e8a468047030406585890afa004423884a9001218f43058ac1118a12fc04b40198d221ac418f80090bfe004400181b900f60062000c00f063e00242ff801108e212a431e860b0006004c5e186b10cfa1a44388876d0ec200e437a8b230036032c000811508261f7a00dc011001218f43058bc30ec21bd4007831f08e2000c58b8395014d00060078011001218f43058bc30ec21c7c577847109521bd459180130eda17fc38880390eb61a4433e86b1063e000c06588f7022a000421b81b90d86143c0378342801f003c00840078006001c01180b28023004401480030036009c05785f7020e05bc0128b710f5500a60138003002217dc046801b06360c8419f820c804f000c0968011804e00a4172802d002200aa016c02f0053009c3e2801b00060c7c0fc884c804f000c00380b3067e000c01382131001009e00180070166006c5dd833f02dd008e12f888e8037000c00d802303620da2011c0030036001c01485cc8037000c016801b020e0da200dc08f00350076004860b0c76160431087670ec21ab438f862d05ed006e00d884d000607e200dc02d020e000c1b487c5001200b408380030b9a0d2c173801b003a067c03c8023084613ec0f281308047173400d8003003a01e40cf8033005a041c0d5807f081e008a00dc01b005100762e680330012000c10f801d0846009c2ef873108a61ae43ec401d805a041c001821f06f600cc10d82fd0356008c20785db0bbe007429a818102f6063a00ec00900fe13ec00e8189029d008e3e2888300960e3c0eb821b0f4221c40c383bb09621b7436a865d010900760048003043e13ec0d684cf02c1006e01987a110e21f14004860b047e2e1c31d8aa9006a0eb400d889d004600dc3ad88e480370b9c004834b085e0074063801b08d100de11f80350066153c004863b170e0b9c1a585ff10e21f140168107004611dc38d873b09fe0384186840f0d660adc46d403585ce0024019860b0c7624ec554854f043617fc3d088710f8a00b408388830ada037c1c78473088a022c252803501a20d2435888c70e3a02944394035801218ec55482e10da500ce016802f820e000c400802584fa0dfa008c2fd09660024305800310021f1413e80c9067e02cc1a980cf004a004448b83cb010618844e7889d0eb61d843b486f50e3e2a742208047110500b6001802b0772068c160836880472334001820b001219bc011823f0c760182014c3370165009600185790049009e21185db0bbe166433c8452804b078c13e838501020dfa00fc30b060a0bac048400f80120094305863d001e06740b987ef0ef61eac2c080b3178611c402880cd02fe1d6c3b38763125e2c5c41387690cba1b9c0ed81cf0a2a0e4c21884331062042c462876b009a0a2c569400f804a003c2fb8197016605fc2c085f7001218f430580c5178611c402880cd0eb61d9c3b08763125e2c5c41387690cba1c7c373851507020e4c2188433005e20c4085893301ce04e4313400f8012000c13e863d0c16009443887a105ca01943e284a90bfe06ec238889d003e1604005800f1786220c3ad8765074a1da438a8039004e02cc17780bf06fe114441381290b85009e3e2858117861d9438a8b2508e212a43b086f516461d8c373871f0eb623343d0887117220b7c17a889715aa009c07f80e6803f1e840048871004a1f1417281bb113a11c42ff84a9000609f431e860b079600a429d802d01660bbc0f1883310ce0a544518209003e064c07180b700661244097845b139e287a019c74313e205f40c48374805b0f2c01287c505ca1e844388b9100ea00cc1c7802c806712a401287c508e20b9416f887d001218f43d08871066e182c19f8b9105da17fc0328b1715b215f42c486f10df61ab4078820f039e1434575805e805b12a423882df10fa00242ff863d0c1600b40e785170a1e2f0c542875b0ece1d84358867d0e221db411e80f10dea013c2538647032a193446586ba805b11c400485ff095218f4305892f0c5215f428586b10eda00cc1a786ba80531e840048871004a1f1417281bb113a0194001850100520eb40438491005a02cc5ca82ee805b0e3c00482e50bfe12a401287c500ca1e84438863d0c160bb45c882df136a2c5c37886fb0afa162411e87470d5a10c4072820e80530f2c01287c508e212a40328009000609f431e860b1106158c01680b305de078c4338295017e))) (q (q (ReplayFast.packedGroup 4 0x242ff80c9005a0044238800f095218f430580030032231c46989b90212004c0618ab115aa183415883870a2e17cc462869b03e606fc1298291021d00660078011063e253400485ff019200b40c984710c7a000c358867d0d221c440c8818d024220b404c807b01de203420e822f09361bb2002c011001218f43058b87178600443b3875b000e1f1423880090eca1c54007831f095218f401e85ff0ec21bd459187630dce1c7c46687a110e222bc5c3854f02da0c3433b8aef0c9622ec00f4001800605bc00880070f8a11c43d08871001e086c25480090c7a21340dd831f113a006c2dd81b30002075c0028545004a00a44388011000e1f14238884d001e0c7c10d801b03661e842dd8001004a151400281d7001206ec44e84a90c7a182c00180210d621adc46388d30e2a009a000c00f063e00242ff801108e212a431e8003003200040118149009605a420b86b10cfa1a44015401b801e001c3e2831f001217fc00884710f4221c4254863d0c1622bc5c3835b0a9e004c5e186b10cfa1c443b6875b0ec2006c01c8b2502da1c7c06580c10c9a2bbc324402d8022002431e860b0b1225ca015cb07044e01ec57d80d28053008435888c7150a14442214025801e001400884a9001218f430580030ee61db435c88c711a601ac3bc8024804f) (ReplayFast.packedGroup 3 0x1a009c001000617dc04682bb111d001e00780010bee02340ea8009002212a431e860b026e1e1c00585810a9e2104051885b0e521cf43b680eb00c62b5a002c0010246003c00185f7011a0754006801109520cdc2e68101057601f400b80bf01b6035400e80148003000c002800106760eac2e64005800e1f1400880090c7a000406484a9032607ec44e87a110e2003c426831f129a220c00285bb0032006c19d80128037003c008894d019200b40c984710952002431e860b0a7e15141d280890afa049a00cc00f00222534064802d08e212a4004863d0ee61db43b8865d118e234c38a819115aa183432280988027)) (q (ReplayFast.packedGroup 2 0xc455e84c1097e226c365864509da062c003813706ae0b22003c8cb03ea1d3a002c00f000217dc04681d5001a004425480090c7a182c19f8005007e088c00585810d021ee45e180a3071a1d6c3b0873d0e3e16f4299814b0f7a11f43c083a50b3227141e44005800217dc046800f0246001418d8013107a) (ReplayFast.packedGroup 1 0x480110006182c31e84a9001e000400685f7011a05fc0ea8005066e11c41ad80cd064211541f4892f0b9a18a401d805d005a15f435887110eda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2264376 : (runProg 6 (evenMask 217) (s2264376,get4 s2264376 0) p2264376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h32 h42 h50 h60 h62 h92 h96 h122 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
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
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2264376 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3996 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z944,(R u37 (R u7 Z1971 7) 37),(R u57 Z3013 57)⟩,⟨⟨(R u71 Z321 71),Z4110,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1126 u94 94),Z2259,Z3439⟩,⟨Z529,Z1349,(R u57 (R u50 Z2490 50) 57),Z3719⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1666 1) 37),(R u62 (R u50 Z2764 50) 62),Z3902⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,Z973,Z2049,(R u62 (R Z3179 u58 58) 62)⟩,⟨⟨(R u71 Z363 71),Z4148,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1169 71),(R u62 Z2332 62),Z3550⟩,⟨Z569,Z1408,(R (R u50 Z2567 50) u58 58),Z3780⟩,⟨Z795,Z1788,Z2815,(R Z3933 u60 60)⟩⟩,⟨⟨⟨Z155,Z4038,Z155,Z155⟩,Z1006,(R (R u42 Z2142 42) u58 58),(R u62 Z3278 62)⟩,⟨(R u42 Z444 42),Z1212,Z2388,Z3601⟩,⟨(R Z623 u5 5),(R u62 (R u30 Z1520 30) 62),(R u50 Z2648 50),Z3829⟩,⟨(R u65 Z840 65),Z1853,Z2869,Z3955⟩⟩,⟨⟨⟨Z187,(R Z4062 u60 60),Z187,Z187⟩,Z1067,Z2223,Z3353⟩,⟨Z483,(R u57 Z1242 57),Z2439,Z3663⟩,⟨(R Z704 u94 94),(R u96 Z1585 96),Z2691,Z3876⟩,⟨Z895,(R u101 Z1896 101),(R u57 Z2919 57),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4001,(R u65 Z23 65),(R u65 Z23 65)⟩,Z950,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨(R u71 Z330 71),Z4119,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1135 7),Z2269,Z3469⟩,⟨Z540,Z1364,(R u50 Z2544 50),Z3733⟩,⟨(R u71 Z751 71),(R u101 (R u65 Z1692 65) 101),(R u62 (R u50 Z2770 50) 62),Z3906⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4022,(R u65 Z70 65),(R u65 Z70 65)⟩,Z980,Z2057,Z3234⟩,⟨⟨(R u71 Z368 71),Z4158,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1175 71),(R u62 (R u42 Z2341 42) 62),Z3568⟩,⟨Z573,(R (R Z1494 u89 89) u94 94),Z2618,Z3786⟩,⟨Z799,Z1814,Z2833,Z3939⟩⟩,⟨⟨⟨Z160,Z4045,Z160,Z160⟩,(R Z1020 u92 92),Z2193,Z3321⟩,⟨(R u42 Z453 42),(R u96 Z1219 96),Z2409,Z3613⟩,⟨Z641,Z1565,Z2654,Z3835⟩,⟨Z864,Z1865,Z2884,Z3960⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4090,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1077,Z2228,Z3382⟩,⟨(R Z491 u106 106),(R u57 Z1250 57),Z2458,Z3670⟩,⟨(R u7 Z714 7),Z1590,(R Z2696 u114 114),Z3880⟩,⟨Z907,(R u37 Z1906 37),(R u57 Z2923 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4006,(R u65 Z32 65),(R u65 Z32 65)⟩,Z961,Z2025,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z334,(R Z4126 u60 60),Z334,Z334⟩,(R u7 Z1145 7),(R Z2275 u106 106),Z3509⟩,⟨Z546,Z1384,(R u50 Z2553 50),Z3759⟩,⟨Z769,(R u42 Z1727 42),(R (R Z2800 u114 114) u126 126),Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4027,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z993,(R u57 (R u42 Z2070 42) 57),Z3257⟩,⟨⟨Z387,Z4164,Z387,Z387⟩,Z1189,(R u62 (R u42 Z2346 42) 62),Z3574⟩,⟨Z590,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2630,Z3792⟩,⟨(R u96 Z803 96),Z1822,Z2843,Z3943⟩⟩,⟨⟨⟨Z179,Z4052,Z179,Z179⟩,Z1034,Z2203,Z3327⟩,⟨(R u42 Z460 42),(R u96 Z1223 96),Z2418,Z3651⟩,⟨Z680,Z1572,(R u50 Z2663 50),Z3841⟩,⟨Z876,Z1869,Z2901,Z3964⟩⟩,⟨⟨⟨Z287,(R Z4097 u60 60),Z287,Z287⟩,Z1103,(R u42 Z2236 42),Z3388⟩,⟨Z499,(R u30 Z1299 30),Z2476,Z3707⟩,⟨(R u7 Z723 7),Z1598,(R u101 Z2729 101),Z3885⟩,⟨Z917,(R u101 Z1933 101),(R u57 Z2927 57),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4012,(R u1 Z44 1),(R u1 Z44 1)⟩,Z969,Z2030,(R u62 Z3161 62)⟩,⟨⟨(R u7 Z343 7),Z4142,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1161 71),(R u101 Z2317 101),Z3524⟩,⟨Z552,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R u50 Z2562 50) u58 58),Z3764⟩,⟨Z785,(R (R Z1763 u106 106) u114 114),Z2806,Z3926⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4033,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z997,(R u42 Z2135 42),(R (R Z3262 u123 123) u128 128)⟩,⟨(R u65 Z418 65),(R Z1203 u32 32),(R (R Z2376 u106 106) u126 126),Z3579⟩,⟨(R Z597 u92 92),(R u62 (R u30 Z1509 30) 62),(R (R Z2644 u113 113) u123 123),Z3825⟩,⟨(R u1 Z814 1),Z1843,Z2858,Z3948⟩⟩,⟨⟨⟨Z183,Z4057,Z183,Z183⟩,Z1051,(R Z2218 u105 105),Z3335⟩,⟨Z472,Z1227,Z2432,Z3656⟩,⟨Z696,(R u96 Z1581 96),Z2681,Z3868⟩,⟨(R u50 Z882 50),(R u101 Z1890 101),Z2908,Z3970⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4104,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1121,Z2255,Z3427⟩,⟨Z522,(R u122 Z1334 122),(R Z2484 u128 128),Z3713⟩,⟨(R u71 Z736 71),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z2753,Z3898⟩,⟨Z926,(R u101 Z1939 101),(R (R u122 (R (R Z2998 u106 106) u114 114) 122) u126 126),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3998,(R u65 Z19 65),(R u65 Z19 65)⟩,Z945,(R u37 (R u7 Z1973 7) 37),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z322 71),(R Z4111 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1127 u94 94),Z2266,Z3446⟩,⟨Z532,Z1355,(R u57 (R u50 Z2493 50) 57),Z3721⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1672 1) 37),(R u50 Z2766 50),Z3903⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4018,(R u65 Z65 65),(R u65 Z65 65)⟩,Z974,Z2054,Z3211⟩,⟨⟨(R u71 Z365 71),Z4149,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1171 71),Z2333,Z3563⟩,⟨Z570,(R u30 Z1449 30),Z2594,Z3782⟩,⟨(R u96 Z796 96),Z1791,Z2817,(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z156,Z4040,Z156,Z156⟩,Z1008,(R (R u42 Z2143 42) u58 58),Z3317⟩,⟨(R u42 Z447 42),(R u96 Z1213 96),Z2392,Z3602⟩,⟨Z628,(R (R u30 Z1521 30) u32 32),(R u50 Z2650 50),Z3830⟩,⟨(R u65 Z843 65),Z1854,Z2875,Z3956⟩⟩,⟨⟨⟨Z188,Z4064,Z188,Z188⟩,(R Z1072 u69 69),(R u42 Z2224 42),Z3359⟩,⟨(R Z488 u106 106),(R u57 Z1244 57),Z2440,Z3665⟩,⟨Z705,(R u96 Z1586 96),Z2692,Z3877⟩,⟨Z901,(R u101 Z1898 101),(R u57 Z2920 57),(R Z3977 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4003,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,(R u101 (R u71 Z1999 71) 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u71 Z331 71),Z4123,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1137 7),(R Z2271 u106 106),Z3479⟩,⟨Z541,Z1365,(R u50 Z2547 50),Z3735⟩,⟨Z758,(R u101 (R u65 Z1698 65) 101),(R u62 (R u50 Z2771 50) 62),Z3907⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4023,(R u65 Z71 65),(R u65 Z71 65)⟩,Z986,Z2059,Z3235⟩,⟨⟨(R u71 Z369 71),(R Z4159 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1182,(R u42 Z2342 42),Z3569⟩,⟨Z574,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2619,Z3787⟩,⟨(R u96 Z800 96),Z1817,Z2837,Z3940⟩⟩,⟨⟨⟨Z161,Z4046,Z161,Z161⟩,(R Z1021 u92 92),Z2194,Z3322⟩,⟨(R u42 Z455 42),Z1220,Z2411,Z3620⟩,⟨(R Z647 u69 69),Z1566,Z2657,Z3837⟩,⟨Z865,Z1866,Z2885,Z3961⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4094,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u30 Z1087 30),Z2230,Z3384⟩,⟨(R Z492 u106 106),(R u57 Z1251 57),Z2460,Z3689⟩,⟨(R u7 Z716 7),Z1591,(R Z2697 u114 114),Z3881⟩,⟨(R Z913 u114 114),(R u37 Z1907 37),(R u57 Z2924 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4007,(R u65 Z33 65),(R u65 Z33 65)⟩,Z964,Z2026,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z339 7),(R Z4127 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1146 7),Z2299,Z3512⟩,⟨Z547,(R (R Z1388 u89 89) u92 92),(R u50 Z2554 50),Z3760⟩,⟨Z771,(R u50 (R u42 Z1729 42) 50),(R (R Z2801 u114 114) u126 126),Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4029,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z994,(R u57 (R u42 Z2074 42) 57),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z395 1),(R Z4166 u60 60),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1194,(R u62 (R u42 Z2348 42) 62),Z3575⟩,⟨(R Z593 u92 92),(R u30 Z1505 30),(R (R Z2641 u113 113) u123 123),Z3801⟩,⟨(R u96 Z804 96),Z1831,Z2850,Z3944⟩⟩,⟨⟨⟨Z180,Z4053,Z180,Z180⟩,(R Z1047 u5 5),Z2205,Z3328⟩,⟨Z461,Z1224,Z2420,Z3652⟩,⟨Z682,(R Z1574 u32 32),Z2678,Z3854⟩,⟨(R u50 Z877 50),Z1870,Z2904,Z3967⟩⟩,⟨⟨⟨Z290,(R Z4098 u60 60),Z290,Z290⟩,Z1105,(R u42 Z2238 42),Z3390⟩,⟨Z503,(R u30 Z1300 30),Z2479,Z3708⟩,⟨(R u7 Z725 7),Z1605,(R u101 Z2736 101),Z3886⟩,⟨Z919,(R u101 Z1934 101),(R u57 Z2928 57),Z3987⟩⟩⟩,⟨⟨⟨⟨Z61,Z4013,Z61,Z61⟩,Z970,Z2031,(R u62 (R u30 Z3167 30) 62)⟩,⟨⟨(R u7 Z344 7),Z4143,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1163 71),(R (R Z2325 u105 105) u125 125),Z3525⟩,⟨Z558,Z1396,(R (R u50 Z2563 50) u58 58),Z3775⟩,⟨(R u96 Z787 96),Z1765,Z2808,Z3930⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4034,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z999,(R (R u42 Z2138 42) u58 58),(R u62 Z3266 62)⟩,⟨(R u65 Z424 65),(R Z1206 u32 32),(R (R Z2380 u106 106) u126 126),Z3589⟩,⟨(R Z598 u92 92),(R u62 (R u30 Z1510 30) 62),(R Z2645 u123 123),Z3826⟩,⟨(R u1 Z827 1),Z1844,Z2859,Z3950⟩⟩,⟨⟨⟨Z184,Z4058,Z184,Z184⟩,Z1054,(R (R Z2219 u105 105) u123 123),Z3337⟩,⟨Z477,(R u96 Z1228 96),Z2434,Z3658⟩,⟨(R Z699 u94 94),(R u96 Z1582 96),Z2682,Z3873⟩,⟨(R u50 Z884 50),(R u101 Z1891 101),(R Z2909 u128 128),Z3972⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4106,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1123 u94 94),Z2256,Z3432⟩,⟨Z523,(R (R (R Z1335 u89 89) u92 92) u94 94),(R Z2485 u128 128),Z3715⟩,⟨(R u71 Z739 71),(R (R u96 (R Z1656 u94 94) 96) u128 128),(R u50 Z2754 50),Z3899⟩,⟨Z932,(R u101 Z1940 101),(R u57 Z3010 57),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3999,(R u65 Z21 65),(R u65 Z21 65)⟩,Z947,(R u37 (R u7 Z1974 7) 37),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z327 71),Z4113,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1128 u94 94),Z2267,Z3449⟩,⟨Z535,Z1362,(R u57 (R u50 Z2497 50) 57),Z3722⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1677 1) 37),(R u62 Z2767 62),Z3904⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4020,(R u65 Z67 65),(R u65 Z67 65)⟩,Z975,Z2055,Z3232⟩,⟨⟨(R u71 Z366 71),(R Z4150 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1172 71),(R u62 (R u42 Z2335 42) 62),Z3564⟩,⟨Z571,Z1473,Z2615,Z3783⟩,⟨Z797,Z1799,Z2824,Z3937⟩⟩,⟨⟨⟨Z158,Z4042,Z158,Z158⟩,(R Z1017 u92 92),Z2170,Z3318⟩,⟨(R u42 Z450 42),Z1215,Z2394,Z3604⟩,⟨Z631,Z1553,(R u50 Z2651 50),Z3832⟩,⟨(R u65 Z849 65),Z1862,Z2880,(R Z3957 u60 60)⟩⟩,⟨⟨⟨Z189,Z4080,Z189,Z189⟩,(R Z1075 u69 69),(R u42 Z2225 42),Z3373⟩,⟨(R Z489 u106 106),(R u57 Z1245 57),Z2444,Z3666⟩,⟨(R u7 Z710 7),(R u96 Z1588 96),Z2693,Z3878⟩,⟨Z902,(R u101 Z1901 101),(R u57 Z2921 57),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R u65 Z26 65),(R u65 Z26 65)⟩,Z956,(R u101 (R u71 Z2000 71) 101),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R u71 Z332 71),Z4124,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1139 7),(R Z2272 u106 106),Z3505⟩,⟨Z544,Z1366,(R u50 Z2548 50),Z3756⟩,⟨Z759,Z1712,Z2783,Z3908⟩⟩,⟨⟨⟨Z88,Z4024,Z88,Z88⟩,Z987,Z2061,Z3236⟩,⟨⟨(R u71 Z370 71),Z4161,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1183,(R u62 Z2343 62),Z3570⟩,⟨Z579,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2626,Z3789⟩,⟨(R u96 Z801 96),Z1818,Z2839,Z3941⟩⟩,⟨⟨⟨Z163,(R Z4047 u60 60),Z163,Z163⟩,(R Z1022 u92 92),Z2195,Z3323⟩,⟨(R u42 Z456 42),Z1221,Z2414,Z3644⟩,⟨Z652,Z1569,(R u50 Z2659 50),Z3839⟩,⟨(R u50 Z868 50),Z1867,Z2892,Z3962⟩⟩,⟨⟨⟨Z284,Z4095,Z284,Z284⟩,(R u30 Z1094 30),Z2232,Z3385⟩,⟨Z493,Z1288,Z2461,Z3691⟩,⟨(R u7 Z720 7),Z1594,(R Z2699 u114 114),Z3882⟩,⟨(R Z914 u114 114),(R u37 Z1910 37),(R u57 Z2925 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4009,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z966,Z2028,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z340 7),Z4131,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1148 7),(R u101 Z2304 101),Z3514⟩,⟨Z548,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u50 Z2557 50),Z3762⟩,⟨Z776,(R u50 (R u42 Z1732 42) 50),(R (R Z2804 u114 114) u126 126),Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4030,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z995,(R u42 Z2124 42),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z410,Z1195,Z2359,Z3577⟩,⟨(R Z595 u92 92),(R u30 Z1506 30),(R (R Z2642 u113 113) u123 123),Z3820⟩,⟨Z806,Z1839,Z2855,Z3946⟩⟩,⟨⟨⟨Z181,Z4054,Z181,Z181⟩,(R Z1049 u5 5),Z2214,Z3333⟩,⟨Z467,(R u96 Z1225 96),Z2427,Z3653⟩,⟨Z683,(R Z1577 u32 32),Z2679,Z3861⟩,⟨(R u50 Z879 50),(R u37 (R Z1888 u5 5) 37),(R Z2906 u128 128),Z3968⟩⟩,⟨⟨⟨Z293,Z4101,Z293,Z293⟩,Z1108,Z2241,Z3401⟩,⟨Z515,(R u30 Z1305 30),(R Z2482 u128 128),Z3710⟩,⟨Z728,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u101 Z2742 101),Z3896⟩,⟨Z922,(R u101 Z1936 101),(R (R u57 Z2929 57) u58 58),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z4014 u60 60),(R u65 Z62 65),(R u65 Z62 65)⟩,Z971,Z2034,(R u62 (R u30 Z3168 30) 62)⟩,⟨⟨(R u71 Z361 71),(R Z4144 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1165 71),Z2329,Z3534⟩,⟨Z560,Z1397,(R (R u50 Z2565 50) u58 58),Z3776⟩,⟨(R u96 Z790 96),Z1773,Z2811,Z3931⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4036,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1000,(R (R u42 Z2140 42) u58 58),(R u62 Z3267 62)⟩,⟨(R (R Z436 u89 89) u105 105),Z1209,Z2382,Z3591⟩,⟨Z599,(R u62 (R u30 Z1518 30) 62),(R (R Z2646 u113 113) u123 123),Z3827⟩,⟨(R u1 Z828 1),Z1849,Z2862,Z3952⟩⟩,⟨⟨⟨Z185,Z4060,Z185,Z185⟩,Z1058,(R (R Z2220 u105 105) u123 123),Z3339⟩,⟨Z478,Z1231,Z2435,Z3660⟩,⟨(R Z701 u94 94),(R u96 Z1583 96),Z2683,Z3874⟩,⟨Z891,(R u101 Z1892 101),(R Z2910 u128 128),Z3973⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4107,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1124 u94 94),Z2257,Z3433⟩,⟨Z525,Z1341,(R Z2486 u128 128),Z3716⟩,⟨(R u71 Z740 71),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R u62 (R u50 Z2758 50) 62),Z3900⟩,⟨Z935,Z1957,(R u57 Z3011 57),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4000,(R u65 Z22 65),(R u65 Z22 65)⟩,Z948,(R u101 (R u71 Z1988 71) 101),(R u122 Z3092 122)⟩,⟨⟨(R u71 Z328 71),Z4117,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1129,Z2268,Z3467⟩,⟨Z538,Z1363,(R u57 Z2499 57),Z3724⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1678 1) 37),(R u62 Z2768 62),Z3905⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4021,(R u65 Z69 65),(R u65 Z69 65)⟩,Z979,Z2056,Z3233⟩,⟨⟨(R u71 Z367 71),Z4152,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1174 71),(R u42 Z2340 42),Z3566⟩,⟨Z572,Z1487,Z2616,Z3784⟩,⟨(R u96 Z798 96),Z1813,Z2829,Z3938⟩⟩,⟨⟨⟨Z159,Z4043,Z159,Z159⟩,(R Z1018 u92 92),Z2191,Z3319⟩,⟨Z452,(R u96 Z1217 96),Z2401,Z3610⟩,⟨Z635,Z1564,Z2653,Z3833⟩,⟨(R (R Z859 u89 89) u113 113),Z1863,Z2881,Z3959⟩⟩,⟨⟨⟨Z190,Z4088,Z190,Z190⟩,Z1076,(R u42 Z2227 42),Z3380⟩,⟨(R Z490 u106 106),(R u57 Z1248 57),Z2456,Z3668⟩,⟨(R u7 Z713 7),(R u96 Z1589 96),(R Z2694 u114 114),Z3879⟩,⟨Z904,(R u101 (R Z1904 u69 69) 101),(R u57 Z2922 57),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4005,(R u65 Z31 65),(R u65 Z31 65)⟩,Z958,Z2011,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4125,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1143 7),(R Z2273 u106 106),Z3508⟩,⟨Z545,Z1367,(R u50 Z2551 50),Z3758⟩,⟨Z765,(R u50 (R u42 Z1726 42) 50),Z2795,Z3913⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4026,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z992,(R u57 (R u42 Z2067 42) 57),Z3237⟩,⟨⟨Z386,(R Z4162 u60 60),Z386,Z386⟩,Z1186,(R u62 Z2345 62),Z3572⟩,⟨Z583,(R (R Z1497 u94 94) u125 125),Z2627,Z3791⟩,⟨Z802,Z1819,Z2841,Z3942⟩⟩,⟨⟨⟨Z164,Z4049,Z164,Z164⟩,Z1023,Z2201,Z3324⟩,⟨(R u42 Z459 42),(R u96 Z1222 96),Z2415,Z3645⟩,⟨Z679,Z1571,(R u50 Z2660 50),Z3840⟩,⟨(R u50 Z873 50),Z1868,Z2898,Z3963⟩⟩,⟨⟨⟨Z285,Z4096,Z285,Z285⟩,Z1099,(R u42 Z2234 42),Z3386⟩,⟨Z496,(R u30 Z1289 30),Z2468,Z3696⟩,⟨(R u7 Z722 7),Z1597,Z2722,Z3883⟩,⟨(R Z915 u114 114),(R u101 Z1932 101),(R u57 Z2926 57),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4010,(R u1 Z38 1),(R u1 Z38 1)⟩,Z968,Z2029,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z341 7),Z4140,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1149 7),(R u101 Z2311 101),Z3515⟩,⟨Z549,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u50 Z2560 50),Z3763⟩,⟨(R Z782 u32 32),Z1751,(R (R Z2805 u114 114) u126 126),Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4031 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z996,(R u42 Z2126 42),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u65 Z415 65),Z1201,Z2370,Z3578⟩,⟨(R Z596 u92 92),(R u62 (R u30 Z1507 30) 62),(R Z2643 u113 113),Z3823⟩,⟨Z811,Z1842,Z2856,Z3947⟩⟩,⟨⟨⟨Z182,Z4055,Z182,Z182⟩,Z1050,(R (R Z2217 u105 105) u123 123),Z3334⟩,⟨Z469,(R u96 Z1226 96),Z2430,Z3654⟩,⟨Z689,(R u96 Z1580 96),Z2680,Z3866⟩,⟨(R u50 Z880 50),(R u101 Z1889 101),(R Z2907 u128 128),Z3969⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4102,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1109,Z2254,Z3412⟩,⟨Z520,(R Z1312 u58 58),Z2483,Z3712⟩,⟨(R u71 Z733 71),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R Z2748 u113 113) u125 125),Z3897⟩,⟨Z924,(R u101 Z1937 101),(R u122 (R u121 Z2976 121) 122),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,Z972,Z2048,(R u62 (R u30 Z3174 30) 62)⟩,⟨⟨(R u71 Z362 71),Z4146,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1167 71),(R u42 Z2330 42),Z3545⟩,⟨Z568,Z1402,(R (R u50 Z2566 50) u58 58),Z3778⟩,⟨(R u96 Z794 96),Z1787,Z2813,Z3932⟩⟩,⟨⟨⟨Z141,Z4037,Z141,Z141⟩,Z1003,(R (R u42 Z2141 42) u58 58),Z3272⟩,⟨Z440,(R u96 Z1210 96),Z2385,Z3599⟩,⟨(R Z621 u5 5),(R u62 (R u30 Z1519 30) 62),Z2647,Z3828⟩,⟨Z833,Z1850,Z2863,Z3953⟩⟩,⟨⟨⟨Z186,Z4061,Z186,Z186⟩,Z1060,(R (R Z2222 u105 105) u123 123),Z3351⟩,⟨Z480,(R u57 Z1239 57),Z2437,Z3661⟩,⟨(R Z702 u94 94),(R u96 Z1584 96),Z2690,Z3875⟩,⟨Z892,(R u101 Z1895 101),(R Z2911 u128 128),Z3975⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4109,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1125,Z2258,Z3437⟩,⟨Z526,Z1347,(R Z2487 u128 128),Z3718⟩,⟨(R u71 Z742 71),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R u50 Z2760 50),Z3901⟩,⟨Z940,(R u37 (R u7 Z1962 7) 37),(R u57 Z3012 57),Z3995⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2264376 ok2264376)
