import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2376024 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16913031292) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88859811084653856798556166) (lf 909391) (lf 3408169)) (node (lf 1433745) (lf 62125695688745) (lf 14832853147) (lf 3391845)) (node (lf 100615985488019) (lf 9150449853405433495704) (lf 130857454854342) (lf 100065759117336)) (node (lf 53328528777241) (lf 581699) (lf 1876181) (lf 12080242740))) (node (node (node (lf 4630814725) (lf 917583) (lf 4630814725) (lf 4630814725)) (lf 1333088032240467976) (lf 1008921229322190992) (lf 3359035)) (node (lf 14027071633) (lf 3691421747) (lf 121510733455517) (lf 3441009)) (node (lf 101715094446217) (lf 3959791645) (lf 109412288176133265261609002) (lf 10469629980)) (node (lf 123705863938201) (lf 125908377182341) (lf 1711436586065690716) (lf 117659958689846))) (node (node (node (lf 1122313) (lf 126458199326806) (lf 1122313) (lf 1122313)) (lf 102266259726498) (lf 12618104422856248672278) (lf 3457353)) (node (lf 29138736029701) (lf 11437512784544503578662) (lf 53332690051105) (lf 3506557)) (node (lf 102815008776339) (lf 34638576148527) (lf 62129856897071) (lf 13087604776)) (node (lf 93469629776035) (lf 12101424440460528091144) (lf 3416479) (lf 125356808634426))) (node (node (node (lf 110511187435657) (lf 15435956326) (lf 110511187435657) (lf 110511187435657)) (lf 4228243499) (lf 136903762043033) (lf 3408215)) (node (lf 117108525670533) (lf 136902151184567) (lf 1876069) (lf 1597575)) (node (lf 990878240020267148) (lf 140200551866527) (lf 974931) (lf 13087637548)) (node (lf 99517413531813) (lf 1794253) (lf 3490067) (lf 12885819456)))) (node (node (node (node (lf 1597573) (lf 117661166649416) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 1712209) (lf 3195179)) (node (lf 927837191354318982) (lf 62126769446953) (lf 68725987057755) (lf 3539301)) (node (lf 7895918115861830975622) (lf 105015911211163) (lf 130857387475110) (lf 10201194520)) (node (lf 53330676293657) (lf 1630403) (lf 7986798679) (lf 123157382692916))) (node (node (node (lf 13221666949) (lf 16913129596) (lf 13221666949) (lf 13221666949)) (lf 101716168335497) (lf 1744981) (lf 3375425)) (node (lf 1543675923) (lf 3691405347) (lf 139103322218701) (lf 3359091)) (node (lf 7969822186296669536392) (lf 4362510365) (lf 68727060930661) (lf 123155772080156)) (node (lf 106113677861009) (lf 8412670172895966150788) (lf 17114710206) (lf 12214730806))) (node (node (node (lf 40134926016521) (lf 17047404630) (lf 40134926016521) (lf 40134926016521)) (lf 130304007577771) (lf 14497276054) (lf 3244363)) (node (lf 46732801122309) (lf 93696104730988573316399126) (lf 1585320401323032608) (lf 10470088732)) (node (lf 981886983952621714) (lf 106115691405487) (lf 131407076245678) (lf 117659019165736)) (node (lf 29140078370853) (lf 128107132035271) (lf 3547567) (lf 138550948364346))) (node (node (node (lf 86321394720901) (lf 2031728) (lf 86321394720901) (lf 86321394720901)) (lf 11879702695) (lf 136903762026697) (lf 3539287)) (node (lf 1237015) (lf 106115288703145) (lf 1603336999258325028) (lf 14228185172)) (node (lf 6375612447) (lf 9371810785588483047582) (lf 1007667) (lf 117659287601196)) (node (lf 125905424130181) (lf 6241755205) (lf 3408153) (lf 13422362691)))) (node (node (node (node (lf 1597587) (lf 13422690376) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 62127843385361) (lf 3473717)) (node (lf 5435957257) (lf 106114751783085) (lf 68725987057749) (lf 3506535)) (node (lf 18143619768329) (lf 12550750362) (lf 136904835915945) (lf 138548666662936)) (node (lf 88521357631641) (lf 46734143692805) (lf 16712016057) (lf 16644472884))) (node (node (node (lf 73735) (lf 123159530176596) (lf 73735) (lf 73735)) (lf 8560118005452542083208) (lf 1531274456545771540) (lf 3522881)) (node (lf 10403111059) (lf 1387137825643986964) (lf 139103053652125) (lf 3449251)) (node (lf 32437539397651) (lf 8389140509) (lf 68726792429613) (lf 16644276252)) (node (lf 8265006124671624773776) (lf 98531217785703672605851654) (lf 3162371) (lf 105565599039546))) (node (node (node (lf 79791760605864921497911300) (lf 16644833376) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 792728653582860428) (lf 119311441764553) (lf 3342673)) (node (lf 117108257235091) (lf 104465954168982) (lf 123709823778976) (lf 12080021511)) (node (lf 121506840682651) (lf 106115691372703) (lf 62129856716849) (lf 11275206696)) (node (lf 55528894341157) (lf 128107668906181) (lf 3162383) (lf 109964048269376))) (node (node (node (lf 95118293049477) (lf 2081016) (lf 95118293049477) (lf 95118293049477)) (lf 12819226795) (lf 123709622395033) (lf 3318163)) (node (lf 47832447000599) (lf 136901614280857) (lf 65427854647335) (lf 1106032)) (node (lf 12819112095) (lf 106115691389089) (lf 13651140118577370775602) (lf 138550008840236)) (node (lf 1368103) (lf 14832738501) (lf 3522841) (lf 14362894422)))) (node (node (node (node (lf 1409359877) (lf 14227767375) (lf 1409359877) (lf 1409359877)) (lf 8486322024707295297670) (lf 114912724066449) (lf 3408183)) (node (lf 10805715081) (lf 106114751766673) (lf 68725718556701) (lf 3285391)) (node (lf 1261025489527668744) (lf 8389140539) (lf 128108474212521) (lf 100066027552796)) (node (lf 123705863954585) (lf 117111478853765) (lf 8389615707) (lf 105565330604086))) (node (node (node (lf 1122439) (lf 16644735060) (lf 1122439) (lf 1122439)) (lf 10994736881380318609451) (lf 1761367) (lf 3342663)) (node (lf 46730922074131) (lf 1499191) (lf 12913153249393756454942) (lf 3391869)) (node (lf 102815008792731) (lf 8388976669) (lf 130307430383788) (lf 98967321215016)) (node (lf 2886000675) (lf 8486430125394151096454) (lf 3252619) (lf 13893058618))) (node (node (node (lf 92919001325701) (lf 15301738596) (lf 92919001325701) (lf 92919001325701)) (lf 1062946280693858444) (lf 136904298930391) (lf 3473749)) (node (lf 117108525703317) (lf 101717107974313) (lf 7181475939) (lf 12483354682)) (node (lf 720662262378037388) (lf 105015911309487) (lf 1657386792661942320) (lf 98967589650476)) (node (lf 99517145063587) (lf 8560262138234951729288) (lf 3293455) (lf 117660629778496))) (node (node (lf 253969) (lf 16040583343) (lf 9150593986187843240088) (lf 3490145)) (node (lf 118207768879251) (lf 136901614182553) (lf 13208400242012120989734) (lf 16912539772)) (node (lf 1318945) (lf 106115624206496) (lf 2039989) (lf 105565196386356)) (node (lf 56628003282983) (lf 8707854109071898083468) (lf 3359011) (lf 1597552))))) (node (node (node (node (node (lf 1106053) (lf 2080963) (lf 1106053) (lf 1106053)) (lf 100616656707747) (lf 1712335) (lf 3424553)) (node (lf 1302663) (lf 62126769446959) (lf 14765744282) (lf 3424613)) (node (lf 118209782145171) (lf 9150449853405299277976) (lf 130857454854310) (lf 102264782405656)) (node (lf 53330676293661) (lf 680003) (lf 1876149) (lf 13893009460))) (node (node (node (lf 10000343173) (lf 2031695) (lf 10000343173) (lf 10000343173)) (lf 1333091880732508168) (lf 5839167571) (lf 3326269)) (node (lf 14027202705) (lf 3959857203) (lf 139103053766813) (lf 3457393)) (node (lf 119309428007061) (lf 8389091373) (lf 1941613) (lf 13892812828)) (node (lf 106113677893777) (lf 8412670172896167502018) (lf 16980484317) (lf 123157516910646))) (node (node (node (lf 22541666164741) (lf 14362214486) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 12618104419007622332438) (lf 3490121)) (node (lf 46730922074117) (lf 11437512784544503578646) (lf 1585320401457348688) (lf 3539325)) (node (lf 120409073901723) (lf 34638576148511) (lf 13503516619794991923246) (lf 109962437656616)) (node (lf 1351717) (lf 1477220814650114056) (lf 3449251) (lf 126456320278586))) (node (node (node (lf 110512261177481) (lf 16644882534) (lf 110512261177481) (lf 110512261177481)) (lf 4228243495) (lf 123709622493385) (lf 3424599)) (node (lf 117110136348821) (lf 101717107875993) (lf 59930162274341) (lf 13422878792)) (node (lf 990879889489035404) (lf 140200551833775) (lf 974899) (lf 109962706092076)) (node (lf 95119098552453) (lf 1794243) (lf 3522835) (lf 16644571200)))) (node (node (node (node (lf 1204359) (lf 123158724870216) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 62128917192781) (lf 3375413)) (node (lf 1187857) (lf 62125695639569) (lf 68725718605909) (lf 3359079)) (node (lf 7896026205551422750854) (lf 12752216234) (lf 128108608659657) (lf 126454038577176)) (node (lf 53330676293649) (lf 1613893) (lf 7986798647) (lf 125356405981236))) (node (node (node (lf 13221798021) (lf 2080847) (lf 13221798021) (lf 13221798021)) (lf 6789194545579406164104) (lf 51132995625029) (lf 3408193)) (node (lf 82814444134824463330082835) (lf 3691405331) (lf 123709890863261) (lf 3391859)) (node (lf 7969822190145161576584) (lf 8389140533) (lf 62129722662989) (lf 125354795368476)) (node (lf 123705863905425) (lf 1630279) (lf 2089150) (lf 16644489270))) (node (node (node (lf 40134926082057) (lf 125359358771296) (lf 40134926082057) (lf 40134926082057)) (lf 130303739125925) (lf 118761685827734) (lf 3342667)) (node (lf 83417800140907063963435012) (lf 105015642742935) (lf 123709890961617) (lf 11275395112)) (node (lf 1286173) (lf 106115691405471) (lf 139654017433774) (lf 123156577386536)) (node (lf 55528357437477) (lf 119310502125705) (lf 3178761) (lf 17047175226))) (node (node (node (lf 95117487743109) (lf 16912449648) (lf 95117487743109) (lf 95117487743109)) (lf 12819243183) (lf 119311307448473) (lf 3162463)) (node (lf 17044108140563) (lf 106115288703129) (lf 1603340847750348836) (lf 14362402902)) (node (lf 4228112407) (lf 1581121) (lf 811091) (lf 125355869110316)) (node (lf 99517413499013) (lf 14027432133) (lf 3424537) (lf 13423370312)))) (node (node (node (node (lf 1597603) (lf 16644636744) (lf 1597603) (lf 1597603)) (lf 6715398561535624495238) (lf 62128917192721) (lf 3506485)) (node (lf 10805715085) (lf 106114751783081) (lf 53332555767837) (lf 3539303)) (node (lf 1261025489527685140) (lf 4362559541) (lf 128108608430249) (lf 17046896664)) (node (lf 106113677910173) (lf 55531042086981) (lf 16711884985) (lf 138550545711156))) (node (node (node (lf 188423) (lf 125358553464916) (lf 188423) (lf 188423)) (lf 8560118009301034123400) (lf 1531270608053633044) (lf 3547567)) (node (lf 84672462880915) (lf 101716973625493) (lf 9298167940976811344076) (lf 3187075)) (node (lf 50031738724379) (lf 3557138461) (lf 130307497500845) (lf 138548935098396)) (node (lf 8265006124671624741008) (lf 98531217821735768159698950) (lf 3187075) (lf 13087752250))) (node (node (node (lf 84122371432581) (lf 138553498501216) (lf 84122371432581) (lf 84122371432581)) (lf 1062946280693907620) (lf 136903762043093) (lf 3375445)) (node (lf 99516339626131) (lf 101167352037526) (lf 123709555343520) (lf 12080701492)) (node (lf 121506572230805) (lf 140200686117047) (lf 62129722499121) (lf 16644374568)) (node (lf 55528894275589) (lf 8560262142083443769540) (lf 3211535) (lf 12885549120))) (node (node (node (lf 112710479093893) (lf 17047715964) (lf 112710479093893) (lf 112710479093893)) (lf 16040452267) (lf 136904298930329) (lf 3375457)) (node (lf 47832446984211) (lf 106115288604825) (lf 13208400242012121219142) (lf 2031623)) (node (lf 10671579287) (lf 869299194036617376) (lf 2072825) (lf 17047060524)) (node (lf 30239321546787) (lf 15906480325) (lf 3178785) (lf 15033172035)))) (node (node (node (node (lf 2483101701) (lf 14228774996) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 123709085556881) (lf 3473719)) (node (lf 11879456905) (lf 106114751733905) (lf 123709890978005) (lf 3342703)) (node (lf 101715094462613) (lf 3959857197) (lf 136904835670185) (lf 102265050841116)) (node (lf 123708011454623) (lf 125907571875973) (lf 8389615675) (lf 109963377180726))) (node (node (node (lf 1237127) (lf 138552693194836) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 52232641372183) (lf 3375433)) (node (lf 46732801122323) (lf 65425170161703) (lf 12913148743045081579550) (lf 3416479)) (node (lf 120407194837147) (lf 11658630516849915559964) (lf 1957999) (lf 100066832859176)) (node (lf 87650737709102135901454371) (lf 8486466157489704943750) (lf 3293443) (lf 116560715481146))) (node (node (node (lf 110511187370117) (lf 16644866148) (lf 110511187370117) (lf 110511187370117)) (lf 3288719399) (lf 123709622509721) (lf 3490133)) (node (lf 99516071190661) (lf 101717107974297) (lf 6778806307) (lf 12885426183)) (node (lf 8117288054694580748428) (lf 105015911309471) (lf 1657386792527724592) (lf 100067101294636)) (node (lf 125905424130211) (lf 8560262142083443769480) (lf 3326223) (lf 123158187999296))) (node (node (lf 9961593105864873607174) (lf 8781505959783715651750) (lf 9150562459341049888920) (lf 3514795)) (node (lf 100615985504407) (lf 7084382990303170461848) (lf 131407277777095) (lf 2080903)) (node (lf 35736342749209) (lf 869299194036617376) (lf 2072805) (lf 12080144436)) (node (lf 56628540153895) (lf 663631) (lf 3309861) (lf 2031683))))) (node (node (node (node (node (lf 1204357) (lf 13422420040) (lf 1204357) (lf 1204357)) (lf 127004935774371) (lf 1695943) (lf 3457321)) (node (lf 1433735) (lf 62125695672361) (lf 1810525) (lf 3457381)) (node (lf 118209782210711) (lf 1531963) (lf 127558852591782) (lf 105563317338136)) (node (lf 35736342700049) (lf 811075) (lf 1745077) (lf 116560312827956))) (node (node (node (lf 11074084997) (lf 2031823) (lf 11074084997) (lf 11074084997)) (lf 1333091880732491784) (lf 6107603027) (lf 3277119)) (node (lf 7674638256168252833928) (lf 3557187603) (lf 123709890928845) (lf 3482023)) (node (lf 6789122479188201341064) (lf 8389091357) (lf 62129722712165) (lf 116558702215196)) (node (lf 123705863938193) (lf 8412634141899923931268) (lf 16980476124) (lf 125356540198966))) (node (node (node (lf 40133852209157) (lf 16644751446) (lf 40133852209157) (lf 40133852209157)) (lf 97318390292645) (lf 119311441649815) (lf 3162443)) (node (lf 46732801155093) (lf 11437512780695877238806) (lf 1585320401457348640) (lf 3383707)) (node (lf 120409073868947) (lf 11732417495893935505438) (lf 140203773452463) (lf 11274936360)) (node (lf 55528088969251) (lf 1477224663142154248) (lf 3482023) (lf 12483166266))) (node (node (node (lf 110512261243017) (lf 138553901154406) (lf 110512261243017) (lf 110512261243017)) (lf 7449468967) (lf 136904298930389) (lf 3473751)) (node (lf 7822230218758660702340) (lf 136901614297257) (lf 1603340847750594628) (lf 1105999)) (node (lf 2214846487) (lf 140200551833759) (lf 1007715) (lf 11543371820)) (node (lf 125905692598437) (lf 119860593524930) (lf 3178773) (lf 138551351017536)))) (node (node (node (node (lf 1335431) (lf 125357748158536) (lf 1335431) (lf 1335431)) (lf 127005338427555) (lf 62128917192777) (lf 3391797)) (node (lf 2214731785) (lf 62126769446929) (lf 51133398294557) (lf 3408231)) (node (lf 1253401) (lf 12752216218) (lf 128108608659625) (lf 10201464856)) (node (lf 87046200935750735069642768) (lf 46734412161093) (lf 7986667575) (lf 126455917625396))) (node (node (node (lf 7231862348606289805445) (lf 2080975) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034123428) (lf 46734814781461) (lf 3440961)) (node (lf 10134659219) (lf 1482805) (lf 139103322218653) (lf 3539315)) (node (lf 7969822190145161560200) (lf 4362444829) (lf 62129722662957) (lf 126454307012636)) (node (lf 123708011454617) (lf 56630687899719) (lf 17114710206) (lf 138550679928886))) (node (node (node (lf 79790579942186610048679940) (lf 126458870415456) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 130303739125901) (lf 118761685827734) (lf 3211601)) (node (lf 86321931657363) (lf 855785096552431766) (lf 123709823844560) (lf 11543085063)) (node (lf 88521223397525) (lf 140200686117051) (lf 62129856946257) (lf 125355600674856)) (node (lf 55528894308389) (lf 128106595147913) (lf 3227913) (lf 12885450816))) (node (node (node (lf 95118293082253) (lf 2080880) (lf 95118293082253) (lf 95118293082253)) (lf 16040468655) (lf 136903762026649) (lf 3244383)) (node (lf 30238247673875) (lf 136902151184565) (lf 1062977070777794724) (lf 15033491552)) (node (lf 6375596055) (lf 1441187619047604256) (lf 811059) (lf 11543642156)) (node (lf 125905692565637) (lf 14832771277) (lf 3473689) (lf 14227767363)))) (node (node (node (node (lf 873787397950718084) (lf 138551887888456) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486285992611741450374) (lf 101553310987325458780586000) (lf 3522869)) (node (lf 11879456909) (lf 106114751766697) (lf 68725987057693) (lf 3359083)) (node (lf 1261021641035644936) (lf 4362559533) (lf 136904835899593) (lf 94568469331996)) (node (lf 123705863954589) (lf 55531042021381) (lf 136904768684216) (lf 17047126068))) (node (node (node (lf 319495) (lf 126458065109076) (lf 319495) (lf 319495)) (lf 8560118009301034107016) (lf 1531274456545656852) (lf 3211591)) (node (lf 1220629) (lf 12416622757) (lf 53332690034775) (lf 3219847)) (node (lf 32437673615379) (lf 8389042221) (lf 139104127393965) (lf 17046929436)) (node (lf 1335331) (lf 127008023060679) (lf 3195139) (lf 109963645616186))) (node (node (node (lf 92918464454789) (lf 17047486560) (lf 92918464454789) (lf 92918464454789)) (lf 1062946280693907596) (lf 119311441764505) (lf 3391829)) (node (lf 86321931657349) (lf 104465886920854) (lf 1013430876934635680) (lf 12214919222)) (node (lf 121506572230797) (lf 140200686117039) (lf 1657386792662171728) (lf 138549740404776)) (node (lf 88253503491431971867082756) (lf 7969930299079227113608) (lf 3244303) (lf 13893107776))) (node (node (lf 112711552835717) (lf 12819226791) (lf 136903761928345) (lf 3408225)) (node (lf 47832447049751) (lf 136902151184553) (lf 13208400242012121219110) (lf 2031751)) (node (lf 12819095707) (lf 106115624272048) (lf 2040037) (lf 100067638165556)) (node (lf 56627600613411) (lf 15906611405) (lf 3244321) (lf 15033983072)))) (node (node (node (node (lf 4630585349) (lf 14362001487) (lf 4630585349) (lf 4630585349)) (lf 22542605918217) (lf 123709085524113) (lf 3506487)) (node (lf 14026940553) (lf 864788446912544912) (lf 139103322218715) (lf 3375473)) (node (lf 119307280507029) (lf 3959857181) (lf 1117020816129425608) (lf 105563585773596)) (node (lf 88521223381137) (lf 117111747289221) (lf 8255266875) (lf 12214460470))) (node (node (node (lf 1368199) (lf 17047388244) (lf 1368199) (lf 1368199)) (lf 102815948431523) (lf 65426780905495) (lf 3408201)) (node (lf 29139004497941) (lf 65424633159703) (lf 1843297) (lf 3441021)) (node (lf 102814874558611) (lf 1564735) (lf 62129856929895) (lf 102265856147496)) (node (lf 11208532131) (lf 1646665) (lf 3326211) (lf 117660227125306))) (node (node (node (lf 110512261111941) (lf 138553766936676) (lf 110512261111941) (lf 110512261111941)) (lf 4228259887) (lf 136903762043081) (lf 3539285)) (node (lf 117108257235077) (lf 106115288719529) (lf 7181492323) (lf 12886007872)) (node (lf 990879889489084564) (lf 140200551866551) (lf 1007735) (lf 102266124582956)) (node (lf 99517413499043) (lf 8560262142083443753096) (lf 3358995) (lf 125357211287616))) (node (node (lf 1187975) (lf 1450033) (lf 9150593986187708924056) (lf 3539297)) (node (lf 118208171548823) (lf 9150449853405433594008) (lf 131407277777063) (lf 94568200896536)) (node (lf 53328528793625) (lf 106115221553312) (lf 2072789) (lf 13087703092)) (node (lf 56628540137507) (lf 647239) (lf 3309863) (lf 2031811))))) (node (node (node (node (node (lf 1335429) (lf 116561655005256) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 1958095) (lf 3522857)) (node (lf 1433759) (lf 62126769446957) (lf 53332555817045) (lf 3506533)) (node (lf 6715326495144419672198) (lf 94905178124557991190806554) (lf 1071984270166769830) (lf 13087473688)) (node (lf 53328528744465) (lf 1614019) (lf 1135043460841767092) (lf 117659824472116))) (node (node (node (lf 11074183301) (lf 16912449615) (lf 11074183301) (lf 11074183301)) (lf 128104447402149) (lf 5704933395) (lf 3350935)) (node (lf 1204243) (lf 3959873587) (lf 123709890928797) (lf 3539313)) (node (lf 7969714099905612644488) (lf 4362510381) (lf 68726792478821) (lf 117658213859356)) (node (lf 123708011454621) (lf 8412670170696942895236) (lf 2089198) (lf 126456051843126))) (node (node (node (lf 22541666230281) (lf 138552827412566) (lf 22541666230281) (lf 22541666230281)) (lf 97318390292621) (lf 14497276102) (lf 3195211)) (node (lf 46732801187861) (lf 11437512784544503480342) (lf 1585320401457250336) (lf 10201653272)) (node (lf 981871590655615122) (lf 106115691405495) (lf 139654017630414) (lf 116559507521576)) (node (lf 55528894275619) (lf 1477224663142137864) (lf 3514795) (lf 16644522042))) (node (node (node (lf 7379454317793297612932) (lf 17047535718) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 7449600047) (lf 123709622493337) (lf 3490135)) (node (lf 7822230220957683957892) (lf 136901614297241) (lf 1603340847750594596) (lf 1695879)) (node (lf 4228128799) (lf 7084410014100092207262) (lf 1007699) (lf 116559775957036)) (node (lf 99517145063557) (lf 1679437) (lf 3375385) (lf 17047224384)))) (node (node (node (node (lf 1335443) (lf 126457259802696) (lf 1335443) (lf 1335443)) (lf 127005875298467) (lf 53331750363153) (lf 3424565)) (node (lf 3288473609) (lf 97318524526761) (lf 53332555767885) (lf 3457383)) (node (lf 13745439023113) (lf 104466155389082) (lf 136904835915977) (lf 16644243480)) (node (lf 87046201075363972919820304) (lf 55531042054213) (lf 16712016089) (lf 12080513076))) (node (node (node (lf 1105927) (lf 117661971955796) (lf 1105927) (lf 1105927)) (lf 8560081976655523119240) (lf 1531274456545771588) (lf 3506497)) (node (lf 10403094675) (lf 3557072917) (lf 121510330736797) (lf 3252619)) (node (lf 1269787) (lf 8389140525) (lf 68726792429645) (lf 10469900316)) (node (lf 123708011454609) (lf 98530627489893313900199942) (lf 17114710206) (lf 17047142454))) (node (node (node (lf 79791760533807327459983364) (lf 15033303136) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 130304007577765) (lf 14430027926) (lf 3244369)) (node (lf 99516071190675) (lf 104465954168998) (lf 123709823844512) (lf 11543830572)) (node (lf 88521223397517) (lf 106115691372719) (lf 62129856946225) (lf 126455112319016)) (node (lf 55528088969221) (lf 128107132035269) (lf 3326217) (lf 13087801408))) (node (node (node (lf 112711552868493) (lf 16913465468) (lf 112711552868493) (lf 112711552868493)) (lf 11745452199) (lf 136904298930377) (lf 3277151)) (node (lf 30238650343447) (lf 101716973658265) (lf 1892455) (lf 15301927012)) (node (lf 10805829783) (lf 106115691389105) (lf 679987) (lf 16644407340)) (node (lf 8412526040113556504708) (lf 15906513101) (lf 3490073) (lf 14228676692)))) (node (node (node (node (lf 1089541) (lf 17047289928) (lf 1089541) (lf 1089541)) (lf 8486322024707362447494) (lf 123709085556937) (lf 3359031)) (node (lf 14026940557) (lf 97318390276241) (lf 68725718556749) (lf 3211631)) (node (lf 1261025489527685128) (lf 4362559517) (lf 136904835899561) (lf 98966515908636)) (node (lf 106113677910169) (lf 112713432342661) (lf 8389615723) (lf 102266795671606))) (node (node (node (lf 581639) (lf 14227996756) (lf 581639) (lf 581639)) (lf 1400875) (lf 990910679573102740) (lf 3227975)) (node (lf 29138736029715) (lf 101167217803412) (lf 53332690001951) (lf 3375485)) (node (lf 87421711769747) (lf 8389042205) (lf 138554371768524) (lf 94569274638376)) (node (lf 2617548835) (lf 7896134315035445444742) (lf 3227907) (lf 12482895930))) (node (node (node (lf 110510650499205) (lf 126459138850916) (lf 110510650499205) (lf 110510650499205)) (lf 1062944631225090188) (lf 123709622509769) (lf 3424597)) (node (lf 99516339658901) (lf 106115288719541) (lf 6913040483) (lf 12482723847)) (node (lf 121506572181645) (lf 140200686117023) (lf 1657386792662171696) (lf 17047027752)) (node (lf 95119098552483) (lf 8560226109437932765320) (lf 3260687) (lf 116561118134336))) (node (node (lf 112711552966797) (lf 16040452263) (lf 9150593986187843240136) (lf 3440993)) (node (lf 100615582834835) (lf 136902151184537) (lf 13208400238163494748198) (lf 16912449543)) (node (lf 12819095703) (lf 106115624272032) (lf 2040021) (lf 102266661453876)) (node (lf 30239724216359) (lf 14832738445) (lf 3326241) (lf 15302418532)))) (node (node (node (node (lf 2483200005) (lf 15301640271) (lf 2483200005) (lf 2483200005)) (lf 1333091880732508196) (lf 941365585509941392) (lf 3522871)) (node (lf 11879587985) (lf 864788446912512144) (lf 123709890977949) (lf 3408241)) (node (lf 101715094462601) (lf 8389091381) (lf 1117020815994978472) (lf 13087506460)) (node (lf 106113677893785) (lf 125907840311429) (lf 2072701) (lf 116560447045686))) (node (node (node (lf 1630343) (lf 125358687682646) (lf 1630343) (lf 1630343)) (lf 95669055742114) (lf 12618104422856248672326) (lf 3424585)) (node (lf 46731190542357) (lf 11437260579116744491030) (lf 53332690051153) (lf 3473789)) (node (lf 120409073885339) (lf 35738356211759) (lf 62129856929839) (lf 105564391079976)) (node (lf 11476983971) (lf 1477224663142154308) (lf 3350935) (lf 123157785346106))) (node (node (node (lf 92919001391241) (lf 17047519332) (lf 92919001391241) (lf 92919001391241)) (lf 7449485359) (lf 119311441666201) (lf 3359063)) (node (lf 99516339626117) (lf 106115288719513) (lf 6913024035) (lf 1105987)) (node (lf 990879889489084556) (lf 140200551866543) (lf 974947) (lf 105564659515436)) (node (lf 125905692565667) (lf 12175328519692063703106) (lf 3424531) (lf 126456722931776))) (node (node (lf 1302673) (lf 35737416622121) (lf 6376104027) (lf 3375461)) (node (lf 118209782161559) (lf 9150418326558640242840) (lf 131407143297191) (lf 98966247473176)) (node (lf 53330676293663) (lf 565315) (lf 2072757) (lf 109963242962996)) (node (lf 56628540203047) (lf 778319) (lf 3375401) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21d60ff854109e9 0x21de2c680f10885 0x1eec43cc38f085d 0x22243dc7b50f82) (w 0x95243ec1a5032a 0x1aec306487f8612 0x183e2e1860e9103 0xf7c2db86af0c91)) (q (w 0x1aec32a48838002 0x18c62e48630910b 0x1844443c6a50d09 0x16da445c4e71113) (w 0x174a2dcc0010b72 0x403d85b50d6a 0x223e358862c911b 0x1a2a448c6c50c2d))) (q (q (w 0x225633f88938d8a 0x1ae244bc2e906e9 0x10405248998d76 0x171e2e3865a9137) (w 0x196e0cd81af0111 0x176a10cc1bf0431 0x18e42dfc07b0b7e 0x227603682588bb7)) (q (w 0xc3244fc4850b41 0x1acc2e548a18272 0x14603d80510ba2 0x222354c6a90ae1) (w 0x70c11a48a38356 0x229e2e38612914b 0x17a2454c3530b55 0x45430688ab8d76)))) (q (q (q (w 0x18562e486148c1b 0x22b6255849f07c9 0x22be0b980b1020d 0xb4230fc5c90c3d) (w 0x226434f48b181ee 0x22d635d86749167 0x18bc33cc67b0cf1 0x22e619e85aa916f)) (q (w 0xb3c16981770211 0x174c35a86469177 0x179a45ec07b07be 0x22fe08986170d8a) (w 0x17fa460c6c50d39 0x117c42248c39122 0xbbc3a948c588ea 0x1b6400a48c785e2))) (q (q (w 0x1ac434147b38f66 0x1ba440d80889193 0xbe417987e29037 0x1fbe3f780149197) (w 0xdb2304c6b50c11 0x170634085c10c56 0xa540f082e90455 0x22d645a8654919b)) (q (w 0xed428248cf8992 0x234e0f2822e91a3 0x19da46ac4230865 0xfac1d445c38b86) (w 0x16aa1f5c3db07b2 0x124c46748d7869a 0x236635d8680919f 0x237627588db8d3e))))) (q (q (q (q (w 0x184246fc2930111 0x80c16948e18b8a 0x9ac0b8808891c7 0x1a14352865891cb) (w 0xd2e1a5808891cf 0xf62474c2a10581 0x16a2475c3870712 0x11cc09548ed86a6)) (q (w 0xa8415848ef835a 0x23ce35286be91e3 0x13da47ac4750b29 0xed422548f7912a) (w 0x23ee2d5885491f3 0x8c247ec20b0461 0x9c404448ff83b6 0x240e19e830c9203))) (q (q (w 0x2416193832b0ee1 0x4a2483c23d04a5 0xcac388490981b2 0x243645384329217) (w 0x1652484c46d1211 0x222487c4750a36 0xd1c1684911840e 0x2306460868a9227)) (q (w 0x22248ac4910991 0xddc48bc35506ae 0xc9c189875c9233 0x247620b84d49237) (w 0xb32487c2f9121d 0xc2a48fc20706b2 0xd74168492186be 0x24962bf886e9247)))) (q (q (q (w 0x2402493c28f0111 0x2406186831102e2 0x24a611d83490615 0xc421a5c3490695) (w 0x4e4188492b847a 0x24be0eb822a925b 0x24c61af83610111 0x23ea499c29506f9)) (q (w 0x1f2247dc19902e2 0xd641854935862a 0x24e632383de926f 0x2ca46dc8db0ab5) (w 0xed4227493b827a 0x24de11d8936889f 0x24f609c835b0619 0xc2a49fc9370112))) (q (q (w 0x1ac432b4941847a 0x1f6a4a2c6bd1287 0x216a4a3c19f0342 0xefa4a4c791039a) (w 0x11024a5c3c30122 0x9cc185494d8846 0xeda4a7c54b04f2 0x139a4a8c3bb0a26)) (q (w 0x19141ef495389ae 0x9b404445b38b66 0xed42234645813e 0x255e105850492ab) (w 0x2224acc8910d6d 0x3f4224495b81f6 0x175c34c862481fb 0x2bc24081468c4b)))))) (q (q (q (q (q (w 0x257e1a3830c92bb 0x87a4b0c6c50cbd 0x7ec160496383f6 0x3fc16949658b16) (w 0x25a620683c492cf 0x139a0ccc1991145 0x19ec2f748a38aca 0x9bc0df82408bdf)) (q (w 0x7dc1a082c092d7 0x25be03b825892db 0xb424b8c0c50865 0x25d607f897385c6) (w 0x10d24bbc04b0231 0xe3c46a4979871e 0x13a42b5843292f7 0x31c249897892fb))) (q (q (w 0x26060c4811292ff 0x13aa4c1c0410449 0x13040894985871e 0x261e07f844a8983) (w 0x18024c4c4d709c9 0x2636275898b91b2 0x17b2455c8ab0ca9 0xf7a2f6c6050d4a)) (q (w 0xeac282498f8c92 0x1034264499183e2 0xdb4447863e9327 0x26562068189078e) (w 0x223e1b6888f0c05 0x180a45bc8b70991 0x171430246038d62 0x265e2e9807a8b8b)))) (q (q (q (w 0x17aa2e4c5c90be1 0x23cc34245eb8d62 0x1392342c5a10be3 0xa4404448f38be2) (w 0xeb427b49998532 0x3c42c682c29337 0x18164708604933b 0x2386158856f0861)) (q (w 0xb4a4c4c38f1311 0x734478499f83e2 0x3bc076888c9343 0x26962b384309347) (w 0x220a4d3c4910861 0x139226ec4dd09be 0xe3c21989a991ce 0x165c44149ab8846))) (q (q (w 0xcac3f349ad8b32 0x12841f249af90e6 0x26c6401882d095e 0xb124d9c3290f29) (w 0x262c27349b58542 0xbea4c5c4d712c6 0x8924dbc5950af2 0x192c1ef49b9839a)) (q (w 0x26ee22c84488c97 0x26f6424858d0f5d 0x26fe433858b0f5d 0x170e26285c30cc5) (w 0x198e29d85a70fcd 0x269c2d082af1145 0x124432a86810d72 0x270635785cc8d03))))) (q (q (q (q (w 0x1f8a4e1c3ab0885 0x15524e2c7dd0aea 0x1a0435d869f0cc6 0x1f844e284230a52) (w 0x15e43eb87790fb6 0x1ea4e3c7e30aee 0xeac2e9843f096e 0x143c2da83d30d6a)) (q (w 0x135c26d87df0002 0x155c27382810abe 0x11d4487873f039a 0x2ec064838b0e0a) (w 0x1a0c4d3842f018a 0x1ac432f869f0cae 0x1ae435e86c50d76 0x1f4c3e686db0d6e))) (q (q (w 0x195e24884230a52 0x1ec1d884b7087d 0x894110828103ea 0x1a0435d86610c02) (w 0x13c000890f0e7e 0x2ec06482af0e0a 0x1f4c3e686db018a 0x1a0621187d10a52)) (q (w 0x13d403d825b0aad 0x10fc4a683b102ca 0xb02341c423098a 0xd743cc855704b6) (w 0x12dc2d5807b067a 0x1a2c33a869f0d06 0x1b1435d86170cbe 0x1a044d386530caa)))) (q (q (q (w 0x18dc2db85cd0ba6 0x192432386af0d6a 0x16642cb87e707be 0x1ec42b4855d0aca) (w 0x198c32b831f0b42 0x14a43e987cd0db6 0x1f44209840b0812 0x108c2bc8779081a)) (q (w 0xf7e2bb87d70922 0x16c635985b10001 0x27144e383df0fc5 0x58a1efc7db0fc2) (w 0x5722dbc06d033a 0x8f40e045cd827a 0x75c11e82508ba7 0x191e1ae85aa8c2f))) (q (q (w 0x140a324c6d90111 0x110a104c2090a8a 0x159c21746558846 0x197e02f80a48caf) (w 0x134a331c9170b55 0xd940444681883a 0x3ec168468386c6 0x1ae6165822a8d17)) (q (w 0x1d3246fc29b11bd 0x2224a6c1d10392 0x2224e2c351069e 0x9c07349c782ee) (w 0xb3c07d89109393 0x1014283491185a2 0x108c21849cb880e 0x273e07c8448939b))))))) (q (q (q (q (q (q (w 0x27462b5842d09d1 0x18161588605043d 0x245c044829106f1 0x27561a6837893a7) (w 0xea24ebc33d06f1 0x1b40ac43a9870e 0x276e150896493b3 0x175a4eec1cd0ed5)) (q (w 0x189403d45d78d32 0xa041458345868a 0xa5417f83768503 0xd34416834a8c4b) (w 0x1b8437383e48d33 0x1b8437388ac93bf 0xcdc18f871a8dc3 0x102429d85588dcf))) (q (q (w 0x27861fa8536915b 0x1ec2e886b30be5 0x278e29d85ae8ba3 0x1cd24e8c9d1085d) (w 0xd342d649e591ae 0x27a60e6885893cf 0x2712324c7b90c91 0x27ae1a986fb105a)) (q (w 0xb3601d803d0599 0x260c09649ed8112 0xb524c1c0b5055e 0x9524f7c03b007a) (w 0xb421fbc3f507ee 0x22a43b94105820a 0x27ce11d830a93e3 0xc32354c6c50d51)))) (q (q (q (w 0x40c16849f5827a 0x239604f88e493ef 0x13d2310c6c50c41 0x48405249f98a76) (w 0x27f602a822a93f7 0x78c4ffc24104a1 0x58c05780e5000e 0x16d40004a0182be)) (q (w 0x175e2eb807a8b6b 0x280e21180f10881 0x1342502c4d709e9 0x22b648b85ad115a) (w 0x2572457c03b115d 0xe4033415382a6 0xee61c483b880cf 0xeea1dbc389076d))) (q (q (w 0x101c2a543bb8712 0x151e20385468a97 0xe921d3c387074d 0xe1c1d143a5870e) (w 0x84e01e82128747 0x8522a4c4070a91 0xf410b4215807a 0x8661378218842f)) (q (w 0x42a083c03b020d 0xec084410b8076 0x108620184208213 0x1912201c403083d) (w 0xd742d7441f880e 0x10561fd84148b5f 0xec21d7c037075d 0xdc1d943b1806e))))) (q (q (q (q (w 0x136018804c8767 0x12e2027c031009d 0xffc25d44b987fe 0x150e20085428977) (w 0x23ba100c0350401 0xe244a8464585ee 0x23e622e88f891df 0x16aa43ac58b10e9)) (q (w 0xc4028436586ca 0xfae47583ea80a3 0x1372475c407129d 0xcc4d144dd870a) (w 0x24461718910929f 0x2140c2890501 0x16ec00045bd8b7a 0x16ee2ea807a8003))) (q (q (w 0x2aa03dc5d900f5 0x177c05545d58bc2 0x17762ee80aa8bb3 0x6ea055c5e30155) (w 0x1a5429041bb8bf2 0x177e35585708a43 0x17722b8c6ad0ae1 0x1b140dd45dd8d8a)) (q (w 0x148636285208377 0x1a3a2f0c6a50c81 0x1a9435145e38d4a 0x190633d86428bf3) (w 0x1752321c67b0ccd 0x1aec2ef45d58cf6 0x18fe358863e8bbf 0x181a2ecc6b10bb1)))) (q (q (q (w 0x18cc05546078c66 0x18ce359866a8157 0x24e22dac6b50b69 0x1abc31b46678d6a) (w 0x633880008c6f 0x173a03dc67100f5 0x189c2fb45cf8c4e 0x188e31386228bef)) (q (w 0x522dec6270b79 0xe2400a4387870e 0xf8e1f180148713 0x52313c7eb0029) (w 0x1d0400a466b8ec2 0x19ee40180148ce3 0x52347c7f70029 0x1fc400a46958e3e))) (q (q (w 0x1a963be80148d47 0x52355c7cf0029 0x1c1c00a46ad8ffa 0x1ac640080148d5f) (w 0x52359c7f50029 0x441f240158ff2 0x2600483e48023 0xeba009c01307c9)) (q (w 0xe041d843af8702 0xe061c083b28763 0xec21d7c3fd075d 0xff41c043b187fa) (w 0xece20283b88703 0xeea1dbc405076d 0xf410c43b9880a 0xe2601f83888433)))))) (q (q (q (q (q (w 0x189a1ddc40511dd 0x1b3c33543e58dc6 0x189e3658670880b 0x1a3a335c6fb0cf5) (w 0x1b2434a46718dde 0x1a3e37586a28cf7 0x1a9234ac6e90fdd 0x1b7435546a38da6)) (q (w 0x1aae37a86ac8d4b 0x1ac2356c6c70d5d 0x1bb435946af8df2 0x5637880148d63) (w 0x1a92359c58d1405 0x243ea823d0022 0x5141f146b58faa 0x1aee15082c2828b))) (q (q (w 0xd2c0448139061d 0x1d3429487508d8b 0xa4414c86c48d93 0x1b3e02a80a48523) (w 0x257a374c35d0615 0x92c01646ed827e 0x220430c424d849a 0xdcc34589988e0f)) (q (w 0x27b238fc34705be 0x9423a0c297051e 0x2c4085476180da 0xa1c2ad477d82e6) (w 0xff42ed83808f9f 0x1fae30186a08bb7 0x1fbe2b985790f25 0x1aaa3f8c1f3129d)))) (q (q (q (w 0x12ea3fac0130022 0x22e44ce47f7890e 0x1ff62d587948ff3 0x25a23f8c1f70fe1) (w 0x4433d48018096 0x443d948038026 0xed41ea48ef8026 0x254618b87309273)) (q (w 0xeac226495d8f8e 0x268e20588bc92d3 0x265602582891329 0x1f224f6c52d1309) (w 0x34c3554a038626 0x15fc3c84a0781be 0x1a92505c86f1413 0x283600980110012))) (q (q (w 0x4c00880090d45 0x28462138430941f 0x1772509c459099d 0x89250ac42701da) (w 0x61c08c4a178096 0x1c1c1584a19808e 0x1fd600487f48e0f 0x24661be82991231)) (q (w 0x156a50dc57b10b5 0x244774a1d8812 0x287e1c7897c91df 0x130635984c10861) (w 0x1a82510c57510b9 0x171c2604a238c7e 0x182c30989610bde 0xec2260c0f10846))))) (q (q (q (q (w 0x11c512c5bb0c6e 0xd0c1a081fb0096 0x26741628443022a 0x184c44889610bde) (w 0x3c42c682a70c16 0x12e431985f28683 0x11fc0238169031e 0x10c408a81130d66)) (q (w 0x187444285ef0c86 0x11fe07884230c32 0x12e622e850f0b29 0x17ce2d382790b55) (w 0x192a319c53b0aad 0x289e2de8487091e 0x1522514c38f09d1 0xd4c2d4837b04da))) (q (q (w 0x2ec06488829457 0x28be13a8214945b 0x169a518c9610bcd 0x72c2734a338a76) (w 0x1e0e3c18a0e8397 0x1842507c8d90c79 0x18cc2d44a358bc6 0xcc01881148c67)) (q (w 0x7260e489dc946f 0x2832401c0091005 0x111416947d58faa 0x143c26b87c293bb) (w 0xddc1a88998941b 0x28ee1708a3986fa 0x171c158856f12e1 0x13a434486870c2a)))) (q (q (q (w 0x278e19e89e2947b 0x21e043807f053d 0x28fe21284870861 0x290629284d909cd) (w 0x21c2057c0af01c9 0x29163d58a439152 0x1f92523c33d06e5 0x73450f4a498626)) (q (w 0x7ac15b4a4b818a 0x13ac1c98666949b 0x17440c74a4f9482 0xe0c1bf8432831f) (w 0x10c41f484328ba3 0x265c29f898e87d3 0x88a29fc5b50b72 0x139a528c21f0036))) (q (q (w 0xa243af4a53838a 0xcf42d44a55850a 0x296604a837c94af 0x267a52dc27d06f1) (w 0x44357499f81d2 0x20a641480130012 0x16f421380b90865 0x14ac29284e30c96)) (q (w 0x293c295866694bb 0xd0c161452b9482 0x293e038802c8687 0x10e02181cf0449) (w 0xb0a52fc1850b75 0x13ca3f8c2c10fe2 0x136c5294a618a7a 0x5f4077811694a7)))))))) (q (q (q (q (q (q (q (w 0x298e212842e82fb 0x299618c831f0ef1 0x22141ca81cf12f9 0x83c2814a6791b2) (w 0x263c26d85b894d3 0x29ae2b584f6931f 0xd0e15380ef0685 0x275a4b6c2a712d9)) (q (w 0x5b426249d784fa 0xe041e2416d82ca 0x29be213843294db 0x22b2538c2991139) (w 0x22b63e5891714b6 0x15ac15b80b50865 0x232427584e50386 0x143c3c64a5b9286))) (q (q (w 0x18fc35e4a738efe 0x124420685a1078e 0x29d6294804b071e 0x61e20981871229) (w 0x10ba53bc5e10cb1 0x29e61c784e50ad6 0x10cc53dc8ab0229 0x140413b821294fb)) (q (w 0x14c40e542778a0a 0x14ec52b82c08397 0x14062c581fb09ea 0x15942728a0f078d) (w 0x12c2948a75071e 0x170c3594a57881a 0xaa415585b48b87 0x29d616d82d28d67)))) (q (q (q (w 0xb3c168821112b5 0x186a4adc2df138a 0xca43f2461b8bc6 0x28f60e68a3c94ff) (w 0x15ac486c90d0561 0x28f60e68a3d0ada 0xefa540c4590899 0x224c2f084f30a9a)) (q (w 0x26ac46a86530cb2 0xe3c26b8589075a 0x2a0e22c84468a9b 0x1aba229c453088d) (w 0x2432542c9f51282 0xac2486c01b003a 0x844b84a8783a6 0x17a444088850562))) (q (q (w 0x86060890d0232 0xe3c4bc88e709d5 0x16d431a83ae9513 0x1584211842709ee) (w 0x1ec42bc8a649517 0x2a3e18c8776951b 0x1ee44774a918656 0x2a561448a169527)) (q (w 0x44a348c6430d21 0x31451e4a978302 0x139c50687b4947b 0x239c2174a0d930a) (w 0x152254dc4e51533 0x2a762d585a704f2 0x2a7e06284c11341 0x10fc550c8850cc1))))) (q (q (q (q (w 0x23ba551c4230862 0x23be3dc84a30962 0xdf2552c8a90f95 0x2aa60d18aa78536) (w 0x16ac2d383550a91 0x2ab646084f29557 0x10c2557c18906d9 0x22ac4c04ab1910a)) (q (w 0x2ace29685569157 0x28b255ac40d0ab1 0x1fc2243c487091e 0x254a55bc56f0ac2) (w 0x104c4d14ab9839a 0x2aee2b584f29347 0x18ea55ec27d0455 0x13ce1df84f31126))) (q (q (w 0x10ba55fc423087d 0x22fc35d48b5916a 0x2b0620684c6917f 0x4aa561c99906e9) (w 0x1ec21e6c3cd0352 0x15e45484aa5954a 0x245433c8686958b 0x2456294840d1312)) (q (w 0xf1a558cab10ce9 0x1c44ff4a7794ee 0x79411649ff83c6 0x3144d34ac78a2e) (w 0x73410f4ac98846 0xf52566c2891597 0x2b145524acf8142 0x28f2552c5730f92)))) (q (q (q (w 0x15942d04ad1871e 0x1af456ac4e515a7 0x21ec32c8943110e 0x14a427084290922) (w 0x255a56bc38f077a 0x27145614ad98a22 0x2ae2561c1a30326 0x13f41674adb8a52)) (q (w 0x196256ec35311da 0x12d445e4adf8bc6 0x15d43e04ae1896e 0x2b962bb87ba95c7) (w 0x1f242118ad70f89 0x1f0457287bf0ae6 0x6844564ad78aea 0x1d7424285b70f62))) (q (q (w 0x21ec54886e7016a 0x171c35089a1066a 0x1a2434388c90c2a 0x1ddc29481cd130a) (w 0x1eec2bc84230f8a 0x15d43e08ad70aee 0x15cc3e487b90db2 0x21ee1de8aa50f2e)) (q (w 0x22b61be827d1305 0x67c1be80fd1331 0xcd437387b10eba 0x1ddc3dc86d91522) (w 0x21ec3de84610af2 0x3f638185730f92 0x1ec243dc885085d 0x15cc3e482f71522)))))) (q (q (q (q (q (w 0x3f638180fd05e2 0x1ec43ae819f1265 0xab454883350dce 0x260e28885949267) (w 0xbe42b989330f91 0x139450783be9267 0x15e44998776941f 0x3f638180fd0e7a)) (q (w 0x1ed2499c4610b29 0x2b5e38180fd121e 0x23a4162816b0501 0x28344c5867f1122) (w 0x734294858b03f6 0x1ddc3e287c30542 0x1eec3e085790a1e 0xbdc2bb85750b2a))) (q (q (w 0x15cc3e486d70f6e 0x1ed423a8aa50f2e 0x2b5c39e870301fa 0xa062bc877681fb) (w 0x1f2236bc1cd1315 0x3f43d88573158a 0x156c51183c681fb 0x2e406185b48e07)) (q (w 0x88c46182c68f6f 0x1ddc56887c0941b 0x15dc2bc85750f76 0xeb432a4a2381fa) (w 0x220a56bc58b01e2 0x110a573c527038a 0x11bc4db4ae98ade 0xb142b684f6936f)))) (q (q (q (w 0x19a4332861f0bc6 0x186c27b4aeb8b16 0x110c2b7856b058a 0x162c07883ad15d6) (w 0x186e07489688adf 0x2b8c4d0888915b5 0x3f42b987c9018a 0x2b943e28aa50f2e)) (q (w 0xa8414047c58502 0x2552444caa50f2e 0x221c52587b508ba 0x268430986110b8e) (w 0x1eec3bb87c1018a 0x1ef42bb85790aea 0x1f0c07e8aa50f2e 0x264432a49698f8a))) (q (q (w 0x182c4488961058a 0x1ddc3e080c51342 0x15dc2bc85750f76 0x163444487c50f86) (w 0x1e5c07e896901e2 0x87408a40fd954a 0x7dc0f9888c8f2f 0x143c51187b48f77)) (q (w 0x3f607e87c50f86 0x1652306c60d1341 0x69c1be47b585ea 0x1f1614d86628f87) (w 0x245c55486e70501 0x1ec417a87c506ea 0x1ee436c87cb158a 0x3f439e85730f92))))) (q (q (q (q (w 0x7ec2b684f481fb 0x4ec241428192ca 0x24404684c68277 0x1b6607e87c68123) (w 0x1b9e0d181930111 0x16e239ec1cd09d5 0x96c27a47b9838e 0x5bc09447c784be)) (q (w 0xb8c47e4889825a 0x15141aa85a8911b 0x25a626c898e91fb 0x10ca4c7c1f10455) (w 0x138e2718a5d084a 0x288e219856b09c9 0x73415280b70561 0xa964d285a0816f))) (q (q (w 0x169a3cbc7970589 0x9d40e04a4b880e 0x1c8c401427184e2 0xf2e1e583b684eb) (w 0x1a7c44288d912f9 0x14122acc38f0ab2 0xe260f481db0712 0x7ba391c33714fd)) (q (w 0x8cc002800f052e 0x11141e588bb0462 0x2242ca803f05a6 0x272c01f82d302ee) (w 0x255c167850304f2 0x144410585790aea 0x8b404d82308797 0x23944e4812c845b)))) (q (q (q (w 0x17c1db823308ea 0x8b41e580f701fe 0xfc13c81770112 0x255c28182d3059e) (w 0x82c4e585770af2 0xf7c3f2422d8a22 0x2b4442543cb8fb2 0x111624c89cc87bf)) (q (w 0x200e06080450231 0x56a0b9c1730211 0x1482039c0d500e6 0x1e120adc9a30aa2) (w 0x1312290c5770af2 0x14a44a944c59562 0x22ee1a383748aa3 0xdce1b9827b0dcd))) (q (q (w 0x1ed24abc3f30751 0x13124d1c51b08de 0x8d2262c1830926 0x16824e4c05d03d2) (w 0x14a424885571166 0x2c605881729167 0x5ce18f83230eb1 0xf5a4e5c20b05a5)) (q (w 0x168252ec05d0736 0xa9c2cd82c912b2 0x256614b889c8593 0x1652460c8c10aad) (w 0x29ac2214a7f88ba 0x2a960f1823494d7 0xb4a558c29700aa 0xb2571c03b007a))))))) (q (q (q (q (q (q (w 0x2ab42aa439d873a 0x13ee27d85a6955b 0x169a572c5490b51 0x190c3434aeb8a92) (w 0xdd41aa86e695db 0x27741db4aef86fa 0x277656c820b007e 0x2bc61698177059d)) (q (w 0xe3c56b8aed09d1 0x135c4cd4af389ae 0x2bd609e81609337 0x103e207818b0991) (w 0xdd41bb82930dcd 0x74429689528527 0x2be625885a495ef 0xb3a53bca77085d))) (q (q (w 0xeda57dc20706b2 0x71c27143b7807e 0x2bf6286850489c7 0x2bfe1498aa91389) (w 0xb3a4fec1e313f9 0x82c57e4b01868e 0x224c55d844295fb 0x5440a34abb92c2)) (q (w 0x92c18680a507f2 0x140158025048a 0x18b41b6424b80d6 0x56e2a9815a9607) (w 0x20b400980110cd5 0x17c085812a8aa7 0x7ec2b7410b80fe 0x2a5e0788a968adf)))) (q (q (q (w 0x4a243dc87b0c79 0x10cc0748041016a 0x19042e384430786 0x13a433f868712c2) (w 0xeb421184d7071e 0x13dc56f84328787 0x135c21183ad071e 0x267430f857095bf)) (q (w 0x31438382c4960b 0xa2410f47078542 0x192c1d78a60960f 0x6fc10a4a618c72) (w 0x109c2de8a609613 0x242a94425884a 0x4f43354553905a 0x29860b1815d00e2))) (q (q (w 0x554183823704a9 0xfc1d94155825e 0xee601f83b88767 0x1fd21ddc03f0775) (w 0xdc2ed47f5904a 0x20965628a8c8bb7 0x2722116c2e50459 0x146452e49c98a32)) (q (w 0x27f614b89fc94bb 0xe2250ac2ab1429 0x1c4ff43898a1a 0x2a3616e8afe93ff) (w 0x243255dc5891575 0x162c140490d8192 0x2ade1c18ab68503 0x2b8201ac0350f75))))) (q (q (q (q (w 0x16241e147bb87fe 0x198e52586628787 0x2a2a200c4010a7d 0xfec0ad453f8ad6) (w 0xfee05c8a1482b7 0x15221c1c3830a7d 0x4fc241453f8102 0x268451a84f6942b)) (q (w 0x28d626b858b03f6 0x88a525c61f0d11 0x75c2e9488f911e 0x1e4c5688a209517) (w 0x10445364ae18af2 0x1edc078894f0c6a 0x18fc08c81170186 0x7ec0fb81f30bd6))) (q (q (w 0x12c1b6888f0c5a 0x2b8440a4a6d8512 0x2bfe22d84ce95c3 0x271a585c2df05a1) (w 0xdf41bb826b0136 0x1a40b149c78072 0x4fc18640698346 0x2c3e11d8250961b)) (q (w 0xa9644288990549 0x2c4617b84730b29 0x57a589c07104b1 0xd241874b15827e) (w 0x2c661a6830a962f 0x284258dc5790f55 0x30c5334a118172 0x2c76062843094cf)))) (q (q (q (w 0x31454384e30561 0x57c03689d289c7 0x24ae09f892a93a7 0x6fc10687610d89) (w 0xcac3ca4b1f837a 0x14a44c68a169643 0x1f443f287dd0e7e 0x13aa4c6c7e10e0a)) (q (w 0xcac3c544eb8a52 0x2c8e195878e942f 0xda2592c32b0e71 0x292c4b24b278522) (w 0x9ac5934a4b8542 0x2ca62998012964f 0x4a595c5350025 0x1dc0094b2d9256))) (q (q (w 0xedc2844b2f9256 0x2cce195873e9663 0x2cd63bf832b0fa1 0x2cde3c7832b0fc1) (w 0x2ce60c4890b0dfd 0x1f6a59dc2a11339 0x2cf642987890656 0x1ce259ccb3906d9)) (q (w 0x95a59fc78f0512 0xee20efc1df1652 0x2ca61ee83d50a1e 0x1f743cc8a4b15b5) (w 0x1e22525c7df0ef2 0x2c843f34b418656 0x21c25a1c8731643 0x14a44374b459632)))))) (q (q (q (q (q (w 0x1f725a3c85b10d2 0x27a43c74b498656 0x70c27347518ea2 0x27a612a82510a46) (w 0x3430b8297124d 0x2d2e1488b32924f 0x1e62102c2051515 0xcac3f14a8b8656)) (q (w 0x21ba5a6c86f0f22 0x2d462be8b4f8aee 0x1e441958b450fc5 0x2d1611e85850aee) (w 0x21ba5a9cb1910e5 0x2d162bb857d168a 0x156c11284091135 0x95412885230386))) (q (q (w 0x87c0f881c09137 0x258c46189da96ab 0x2d66062870e96af 0x24e25adc2e712cd) (w 0xe3c4ca493988ba 0x1bfc3bf87850f12 0x24ac2588012932b 0x2b444084b5d8b4a)) (q (w 0x2b443e84b5f8e1a 0x152c2844b618e0a 0x1ba45ad83b716c7 0x221446c89d096cb) (w 0x14ec55a85590d3e 0x12ac429840d0b4e 0x1fc5b28b270026 0x6f40e1826b053e)))) (q (q (q (w 0x954148886f04fa 0x2b44388838f10d6 0x21745a2883b102a 0x1e4c006892b03be) (w 0x95c0eb875503ba 0x12145ae8b2f047a 0x2d96136854a8ab3 0x4a2acc5591281)) (q (w 0x2d141d3855907f2 0x8f4003892b03be 0x9ac4a04559965e 0xa442ac80a3053e) (w 0x95c0eb800d04aa 0x214a2accb2f047a 0x1d544db8711153e 0x229c4d049b78f5a))) (q (q (w 0x2d41c5843316cf 0x26dc23a81271652 0x2d9437487ad0efa 0x26c05184230622) (w 0xed414f8847013e 0x143c281850504da 0x95414881bd0ab2 0x77c42e8b451076)) (q (w 0x1e4c437800d1256 0x75c5ae875503ba 0x9b6597823d04ae 0xc2c3d6833d16ad) (w 0x156643288730dd2 0x2d743c9875504da 0x70c0ee81d704fa 0x8f4597825704aa))))) (q (q (q (q (w 0x26de19e894084db 0x7c410788e90f59 0x139c432855f0382 0x180444888d91572) (w 0x26dc5aa81cd0bfe 0xb025aac23d039a 0x1fba5aec56d0abe 0x2d5613e885d16aa)) (q (w 0x249a5b4c3f502bd 0x93c5aa8755125a 0x9b4595886f0a46 0x24ac11e8b2f03be) (w 0x2d5646c8ab8925b 0x18442e285f91135 0x1ba449887ad1342 0x21ac144885d10e6))) (q (q (w 0xc2c3aa87930fca 0x2cac0ef8163016a 0x185c006892b04da 0x2cbc496825103ba) (w 0x2d6c388489b847a 0x143c40a83b715a2 0x4a5b5c5030a12 0x24b444d8b6d87ee)) (q (w 0x261244dc23d1256 0x140c28788150b82 0x1f94435828910ba 0x17060bc833d0eaa) (w 0x2b8454f8939108d 0x67404c88530e22 0x4c498887d07de 0x1eb42e088eb0a8a)))) (q (q (q (w 0x21bc42e883b0a46 0x1d540ef8b4512ae 0x1e4c0de81c30c2e 0x2cbc496825103ba) (w 0x1c495826d1656 0x8f444d830b001a 0x1ba44758b6a8b83 0x21745a2883b0b82)) (q (w 0x185c3aa886f03be 0x9440ee8793037a 0x2cac11e8b2f125a 0xa242ac892b04da) (w 0x185c3aa886b0fca 0x9440ee87930386 0x2cac11e8b2f125a 0x2c022acc92b04da))) (q (q (w 0x2d4c2ac45c185c2 0x24ac11e826d1656 0x15660ee879484db 0xfe44c284850d09) (w 0x1e1429483a70efe 0x12ac237891c874f 0x140c29d88b3167a 0x1e142cf83a70a1e)) (q (w 0x155c0fb8542874f 0x1a5c44886a10582 0x139c333867f1192 0x15742b285990b2e) (w 0xf9c05183a70ad2 0x4c19e88e51262 0x1e043ba85590616 0x24ac0ef81c30ef6))))))))) (q (q (q (q (q (q (q (q (w 0x9f42778b45000e 0x3459782550522 0x9b429481dd047a 0x1e6451689a0874f) (w 0x1f5c36d87d30f9a 0x139c344832b0c2a 0x14a42b285990b2e 0x2d444f81628ccf)) (q (w 0x232430a86bd1342 0xf2a34bc5290d12 0x1f441fc89390956 0x1a5c27589850716) (w 0x1f5c3cc809b0146 0x2394135832b053e 0x14a40eb859f0616 0x95414883e70cce))) (q (q (w 0x9b40e1800d165e 0xe9c0da823d168a 0x7741368b2d166e 0x2cbc12a800d0522) (w 0xe3c4c643a7847a 0x2d6c19587d70fa2 0x29a4284850f076e 0x9f40eb859f16ca)) (q (w 0x1ba40e181df04aa 0xe9c3748795047a 0x77413682550522 0x34495823d165e) (w 0x23ac28143a7968a 0x2d6c59843e78a1e 0x2a542ab86ff0a76 0x1a2446486070d42)))) (q (q (q (w 0x1e1459f877f130a 0x2d843eb43f98ef2 0xd645b146678656 0xb9c5ad82cf076e) (w 0x17041f383f90cce 0xfe6291823d0dd2 0xa2411287eb0aad 0x4ac26780410796)) (q (w 0x14142c785910a76 0x167c3be83b70a12 0x124454445c18386 0xcac59e87850d2f) (w 0x1a5c3ed47eb8b3e 0x284c59a87eb0fae 0x6740b180b50b82 0x26543bc45c18386))) (q (q (w 0x3940b1887d0cce 0xd7c4988b6d0b82 0x2c841858311067a 0x93c1fc8523001e) (w 0x1c495823d074e 0x70c0ee81d7001a 0x17065978b4504da 0x22cc46c856513d1)) (q (w 0x2cf42ab87850d3e 0x167c1e582890656 0x199e23784d48797 0x9b413c83cb10fa) (w 0x2d1429d81dd165e 0x34495801307ee 0x4c1f78941047a 0x143c2818505076a))))) (q (q (q (q (w 0xe9c12785230b82 0x250c47043cb9256 0x168436186bd0c2a 0x25022e0c0c50922) (w 0x1a5e00686e70692 0xd2a3f5c3f70965 0x226e1bc837d13f6 0x39412a8b2d07de)) (q (w 0x9b42cf87eb02c6 0xa4412881dd1256 0x1c007823d165e 0x1a5e34b800d168a) (w 0x1f0c47585910a05 0xa4434b8b1f1632 0x2c64438823d001a 0xfe439c4697847a))) (q (q (w 0x70c102878b0f1e 0x95410781c103ba 0x23ac28447c3847a 0x77c1f385868fd7) (w 0x1ba4136859f168a 0x83c0e081dd165e 0x2d7a1f3c92b047a 0x1f0c3ab8b4907f2)) (q (w 0x7040e181dd04aa 0x81411e86e9041e 0xfe419587d687f3 0x83c37487ea87f3) (w 0x2d6c1fc47eb847a 0x29a21fcc20f0f86 0xedc1fc851f11d6 0x2cbc0ef83e70fd6)))) (q (q (q (w 0x8141368b451256 0xf9e11e86e90d2e 0x7040ee86e90f29 0x161a1fcc23d041e) (w 0x7741f3824f074e 0x2cbc0ef820f0382 0x167c5a2892b047a 0x77c374885f04da)) (q (w 0x2d2c11e892b165e 0x3411e83e707f2 0x9b2127c20504da 0xf9e34b82051666) (w 0xf2e0de86970795 0xfe6237850f07b9 0x26141fa84b30fa2 0x26c05188d902c6))) (q (q (w 0xa7c30080b5013e 0x7c41348acb0c0a 0x94412b81c112ae 0x8142cf87e30796) (w 0x1e641508b450fae 0x1f841368529049e 0x77c34b87dd07ce 0x1c495823d165e)) (q (w 0x9441e587e28b0f 0x1f743f0858704fa 0x24ac11e8b2f03be 0xe9a2c3c3e70d2e) (w 0x2cbc11e8257037a 0x9b41958586874f 0x161c0e68b488b0f 0x8f459781df07ce)))))) (q (q (q (q (q (w 0xf9e34b826d1256 0x1e2c2c3c57910b5 0x24ac11e8b2f03be 0x17b408a47c387ce) (w 0x288a2f6c04b0446 0x25023f5c88511b2 0x1a5c040807f06d2 0x9a414f4369849e)) (q (w 0x156444fc2510382 0x814597823d06d2 0x1dd21b4c3e70d2e 0x15661f3824f1636) (w 0x1acc02780ed057d 0x193c32689c10b72 0x17d40c648b38062 0x176402781651382))) (q (q (w 0xafa2ecc2ab07f6 0x44415fc2c70ac6 0x17642d885cb009e 0x10542ad869d0d42) (w 0x2d74272842b1166 0xc4318861f06da 0x109c07685d4858f 0x16e4359861d009e)) (q (w 0x193c32688b31382 0xb1c353855b082a 0xe5427540318062 0x17dc0c642c7839e) (w 0x1054200865107f6 0x156c2ab803302ca 0x180c44886a1057e 0xc444782230bfe)))) (q (q (q (w 0x125c2948289058e 0x1052018c4910916 0x88c528855b1166 0x232444886070d42) (w 0xa24018867f0d12 0xc624884970a52 0x1fec3f983f90fd1 0x28c0b180b50062)) (q (w 0x6f4128809f0136 0x22c0da814b03e2 0x1e42018c491090a 0xce1f381dd0796) (w 0x18042ab8a670801 0x88c0b280ed0d42 0x12c2f68a6d14b6 0x208c06b870f0602))) (q (q (w 0xa243c887fb0de6 0x13520b2c0b5071e 0x1e240c6c0e508e6 0xc40b181650af2) (w 0x121424b848b0922 0x14a40da8007001e 0x632018c1f10116 0x54e003800f02a6)) (q (w 0x5960b183f50025 0x236453c418d82a6 0x10342ad869f110a 0x14a4144818d0f12) (w 0x13fc2d3418d8f0a 0x6343bf8a7307ae 0x255c27787850062 0x27c0ef812f000e))))) (q (q (q (q (w 0x8142bc80a30136 0x2d141f3824f0d2e 0x9440e0831106c2 0x24ac13685590066) (w 0xc2c4988b2f0f86 0xce0068369047a 0x6d655782a50c55 0xdb415f81110445)) (q (w 0xa9431586190c02 0x59405a80d70e1e 0xc4409788390062 0x28c4ab81f10ab2) (w 0x95c0e0889f013e 0x2cbc0ef81dd04a2 0x2d14003892b047a 0xf9c1278697040a))) (q (q (w 0x9b43e185290512 0x215c0e6878c8063 0x85c37487568223 0x59611e81c104e2) (w 0x5960b281dd1649 0x1d4a111c0d7056d 0x224415f42718af2 0xf2e2bc886886d3)) (q (w 0xa443ee81cd0ef1 0x262a1fcc1c304a2 0x1e2c3c687750a52 0x1006461896287f7) (w 0x21843d48b570f1d 0x10ae4db8a4a882b 0x10ac144832b07f5 0x8f459781df04da)))) (q (q (q (w 0xa9434643fb9256 0x11d41ea83ab09ee 0x2cf4248818d0efe 0x2d4072879102a6) (w 0x239449881630136 0x167c007830b0622 0x148c10d8251010e 0x95c1f783f512ae)) (q (w 0x1e1426b8b2d0386 0x1dd42c581fb168a 0x9b41fc8a17039a 0x2cbc0ef83fb0222) (w 0x34003892b047a 0xfe450b81cd0f2a 0x8f459781df07f6 0x446136800d1256))) (q (q (w 0x2c9a0a9c4910369 0x21c185826b15d6 0x2cbc08881dd04a2 0x21e10d800d047a) (w 0x199c421856f1021 0x21a40a9884f1426 0x21843d4870d016a 0xfbc0b188370fc2)) (q (w 0x9f419e852307ea 0x77420a411191ca 0x44412b81538386 0x9b45a2823d165e) (w 0x9f419e8087165a 0x21c0a94111801a 0x262a0a9c27d067a 0x21843d480d70ea2))))))) (q (q (q (q (q (q (w 0x148c1fa816310b2 0x2394088815304ae 0x8f459781df04fa 0x86c596800d1256) (w 0x77459b4111810e 0x9b411e8b2f04a2 0x4444a04087810e 0x59439f4087810e)) (q (w 0x4420a9c6170223 0x4464a0826d010e 0x249c12b813916d1 0x54c472811103ae) (w 0x8f459780871282 0x21e596826d001a 0x2940b1812101c9 0xdcc13d86c50dce))) (q (q (w 0xfdc5a28007001e 0x6f4596825507de 0x34148825103ba 0x392088c23d165e) (w 0xd2c0d181631136 0xfbc0ee85470222 0x2c6412a825107ee 0x2cbc00780870522)) (q (w 0x2d140068007047a 0xd1c0884087965a 0x4462bc887081cb 0x9b42a380e51642) (w 0x21e11e80870dd2 0x21a072c16b0225 0xc43f141218f86 0xc2c3a9833d0f22)))) (q (q (q (w 0x21c102869707ce 0xf2c3c74031847a 0xc604383e70062 0xc2019c9b70065) (w 0xcc3bc41538af2 0x4841d381530f1e 0xc404383e70d2e 0xcc2bc87388067)) (q (w 0x21c10283e70062 0x2aa41a582928063 0x101c2d3882c8067 0x54e20688da8243) (w 0x59615580ed0589 0x2622054c0a90589 0x63626b83ad11ee 0x2c4a0dac1cd0441))) (q (q (w 0x62c2df41bd83c6 0x13c4e085ba83bf 0x9ae25685a4809f 0x6ea13dc0f705a5) (w 0x5e41bb42d389b6 0xdce4a285a08697 0xe9e1c78529085e 0x10fa075c0eb0bb9)) (q (w 0x17ec0ea43f9875a 0xe3c4b841d58002 0xcac2be886e87f7 0xb944ee8594880f) (w 0x10ae195886e882b 0x24fc35581e31139 0x13ae090803b0206 0x1ccc25784a11051))))) (q (q (q (q (w 0x29ec58e45479076 0x20da2acc561018a 0x143c46845d595a2 0x2b44302881503e2) (w 0x17660628563039a 0x21bc4298459108d 0x17b619487268bbb 0x1fd22fac39b070d)) (q (w 0x216a2fbc4a9093a 0x16942bd852309ce 0x175440845fb8abe 0x229c15845d590b2) (w 0x184c2e389a68c07 0x2b4415888151016 0x7342b08563018a 0x193624f8a148c2f))) (q (q (w 0xac2327c61710b9 0x158c0e685291116 0xd3c40d46518abe 0xdf41ba81a30326) (w 0x26e405e827d0e4a 0x158c30a86070562 0x143c3a1434f839a 0xe3c4d446678a22)) (q (w 0x1d34364869787f6 0x157c3a387430eaa 0xdcc4d346a78ac2 0x1b1644384e486e7) (w 0x1b62364c0c51301 0xcac38e470d863a 0x13b23a1c7230e66 0xf721cfc1ed073e)))) (q (q (q (w 0x1d1e02b83970832 0x29221cfc533073d 0x1d7a299c6d9104a 0x1d3648287e5066a) (w 0x1f0e3d6858d108d 0x9441fb802702c5 0x31432843f780ee 0x73429484e68fd3)) (q (w 0x58c24081488fe7 0xcd4439448182b2 0x235c36c482d8ee6 0x16343ec488b863e) (w 0x162c396488f8f32 0x162c3ef47198e32 0xcac447472d8f32 0x2a2c3d6489b8f86))) (q (q (w 0x157424883a6913f 0x48443e48b38ac2 0x226090808890fb 0x2402468c121127d) (w 0x48432d48db8242 0x66609081988cb7 0x245a470c1211221 0x48449848e58242)) (q (w 0x1a0e090868291d7 0x1c7a47bc1211389 0x484009471f8242 0xa4609082908027) (w 0x26623a0c1210e81 0x48400849018242 0x2609080088023 0x256a488c1211471)))))) (q (q (q (q (q (w 0x48448c49178242 0x24760908a3a9233 0x1f12373c1210dcd 0x48456147c58242) (w 0x24ae0908a8c924f 0x9b2149c1210525 0x4844e9426d8242 0x24c60908aee925b)) (q (w 0x271a46fc12111bd 0x484127493f8242 0xf9e09083e6849f 0xc2043c121010d) (w 0x48401940318242 0x25340e487368067 0x7262c488648243 0x211a3d0c5890f41))) (q (q (w 0x162c43041c98392 0x163442047a98f52 0x162c3d047a78f4e 0x20fc2c488568f43) (w 0x1d3c2c48748907f 0x4e009868e8e93 0x202640785891011 0x1f7e3ec85890fbd)) (q (w 0x1e923d0c7a10f4d 0x1cea3d2c8570b16 0x14fc341473b8b16 0x1e9e01f85ab0b4e) (w 0x20264048ad1107d 0x20fe3cf858b1069 0x2106432858b0f59 0x20be41a8589105d)))) (q (q (q (w 0x20d6426858b0f45 0xc32407c58b101d 0xd74426c2d10162 0x21862c4884890af) (w 0xd745428ab111a1 0x251637c87430a66 0x1d22430c86110cd 0x1f0a3a4c82f1012)) (q (w 0x20f2404c7e51152 0x20be3ab885f15a2 0x304145817d0069 0x2dc11282210f3e) (w 0x1724303834f0562 0x73427386890c2a 0x1f5c40c87ed1066 0x20ec294855f0ac6))) (q (q (w 0xd2c4bb40b79066 0x197436c85c9069a 0x193c4d387dd063e 0x175405b80c50c2e) (w 0x2de25e85610096 0x3064c488e707f5 0x1cd43d789271239 0x219c41683370b16)) (q (w 0x5f637d87e710e6 0x203440a87e9100d 0x1f5c3f487dc8697 0x2b4441d434f8fca) (w 0x215c299461790ba 0x1944436464f9136 0x1d5c42f883d018a 0x15dc2ba857310e6))))) (q (q (q (q (w 0x14ce32385328f3f 0x1e7c2b982ad05f6 0x222c3e147e9821a 0x1e7c2b987e905c2) (w 0xd3e1a787e08f87 0x133a299c5730a65 0xd3c39f47e990fa 0x1f0c327879e869f)) (q (w 0x20223e1c10d0ae6 0x15cc3f6c36b1116 0x226a3cfc79f0f86 0x1e7c2b982e505ea) (w 0x20262b989ae8f87 0x1f0c2b9810d0c9e 0x26f4495822c8c9f 0x1e7c32787ed0df6))) (q (q (w 0xa242ec422d8ae6 0x21ac42e87e51076 0x15dc2ba85730eaa 0x15cc1a745d9845a) (w 0xcac1a7c5770aea 0x20bc40b45d98bb2 0x1d5430b88148f87 0x203444587c2901b)) (q (w 0x8b42c985d912aa 0x20be2b985750aee 0x1f0a27dc4fb1505 0x8b42bb85750972) (w 0x222c40644b9905e 0x15d42b985950a1e 0x176425c882f0aee 0x2dc1ef88308f87)))) (q (q (q (w 0x15dc35385d50696 0x116422e85730aea 0x17641b584b90f86 0x23aa05bc22d105e) (w 0x70c29185ab12b2 0x185444388f109ca 0xe3c36c865d0cb2 0xc4c48280c507f6)) (q (w 0x21743f2883b102a 0x20242b0855f0df2 0x15dc116859312aa 0xb9444f87430aea) (w 0x1a5a1a5c573016e 0x1f743f087d10a52 0x157c1a5832b0fae 0x8b42c989550ac2))) (q (q (w 0x2da1a5c5750aee 0x289a1a5c34b1306 0x264c0e380ed0a4a 0x19dc47886c909ca) (w 0x250c30a85c9110e 0xe3c010865d0cb2 0x20540c480c507f6 0x1f9441d886b0bba)) (q (w 0x1ffc41386f710ba 0x15cc2b0855f0ac6 0x1f6a010c5770aea 0x1f743f087d11166) (w 0x227c010832b0fae 0x10e42bb85750ae6 0x8b422e841508b2 0x8605b834b0a22)))))))) (q (q (q (q (q (q (q (w 0x21b442a88b3102d 0xd2e439885f107a 0x198c47880991149 0x19743e2861506fa) (w 0x1eb440a80c507f6 0x158437c885d1076 0x10542bb85750ae6 0x8417a859508ba)) (q (w 0xf7e05b8511045a 0xa543e2800d047d 0x1b641a68b1906ea 0xf7c20ac2f5063e) (w 0x15d42b9834b0412 0x165422e84590aee 0x2dc01082f50a22 0x1e9c1ec4021845a))) (q (q (w 0x214c3d38a82816f 0x1644167833d1672 0x13a4020838b016e 0x1714443862d1372) (w 0x1814308860f03e2 0x73406282890562 0x724420883b10d6 0x157c2b1875510ba)) (q (w 0x15dc2b9810d055a 0x22205bc0210aea 0x169c0bb82790a7e 0xcac0e441779376) (w 0x203422e80b6845b 0x15d4010822d0aee 0x20241a7832b0ae6 0xec01f844a816f)))) (q (q (q (w 0x15dc2ba8748845b 0x2514482434f8042 0x2104172859487bf 0x2dc28d80210ae6) (w 0xdca25cc64f08ba 0x31429483738922 0x1f5c3ee87db0fc2 0x15d42b0855d0656)) (q (w 0x12e625c85258aee 0x8425c81770b55 0x193c22e8809045a 0x19742e486c882ef) (w 0x112c1fd885301d2 0x1f9441d88151506 0x15cc2b0885d0392 0x5dc1d985770aea))) (q (q (w 0xcac3ef41c98042 0x149629281c88973 0x7242928a830971 0x5de01081770766) (w 0x21cc42083df0fc9 0x164c05b80210ae6 0x209205bc1770b1e 0xcac39685ab06ba)) (q (w 0x2de01080b71012 0x162c3d782e102f9 0xdac010857310ce 0x22a44204177816e) (w 0x2dc0bb80210ae6 0x726454883e82fb 0x4842d4823b0a91 0x1b64158834d1632))))) (q (q (q (q (w 0x269c32e831f0c2a 0x15842b181c9018a 0x5dc01085770aea 0x213a0e4c17d016e) (w 0x212c3a580c50ca2 0x15dc2ba81c91062 0x14fc2d3417d82fa 0x1e7c11685ab11ca)) (q (w 0x72605b81770042 0x15cc0e4845d0fd9 0x1d3a0e4c0b702ee 0x2a0c0be43df8e76) (w 0x840e483b3069e 0x1b64042803282fb 0xcdc18f84150e32 0x842b988a91082))) (q (q (w 0x2dc0be82f502ee 0x1fd2019c8710043 0x1f8a05bc4a1095e 0x15f401081778856) (w 0x72653287b082fb 0x218a1a7c32b0ea9 0x1fd220ac7ab0b16 0x1cc425cc4b10946)) (q (w 0x14fe2bd886e8a4b 0x176601085d58656 0x1eac15e8acd10d1 0x248c36c42bd8ea6) (w 0x3a415e85dd8626 0x18442f785c50d92 0x216c4a482b10c26 0x214441c80c50bb2)))) (q (q (q (w 0xc0c2b187530fc6 0xcc0868021055a 0x12b42fd42bd82fa 0x221c01083290e62) (w 0x3142b182b10c22 0x15ec4a484071072 0x1f8c3a982bd055a 0x843f1842b0042)) (q (w 0x12140348088857b 0x168409c89ef0d56 0x2d144af89f5126e 0x1cc436c876f0d7a) (w 0xc7c19a80b51192 0x2d1c32884e7066e 0x15742c0885b1292 0x21c41a982ad0abe))) (q (q (w 0x1eac434802110de 0x15f401088450b1a 0xe641c34069857a 0x1684242843713ea) (w 0x1dbc35e834d168a 0xcd439888c90db2 0x2d405e84e7063e 0x216c4a48b470ca2)) (q (w 0xab42af855d0b02 0x21a4010886f10e2 0xaf4228822d0afa 0x20e2181c0211072) (w 0x218a1c3c0210b02 0xeac278853b0a0e 0x884400855503e2 0x232430386410d42)))))) (q (q (q (q (q (w 0x147c27386890d0e 0x157c42d8949168e 0xe1c409840d0096 0x1a4181857d055a) (w 0x21a401088511072 0x234420a40698042 0xe6c2768a710a16 0x168435585230006)) (q (w 0x1cc41a6894113ea 0x157418f83370db2 0xac40e1802110e2 0xcd430a86bd0ede) (w 0x12444d3865d1286 0x15842b1857b10de 0x139a181c0c50042 0xe1e24285a50a46))) (q (q (w 0x221c4d38b1d10de 0xac430986110b8e 0x158c181885b1292 0xaf415685610abe) (w 0x2112181c0c50042 0x20041d5843d089a 0x196407485e110d2 0x21bc24889a70ab2)) (q (w 0x12c568885b0af6 0x314181881308fa 0x158442880690852 0x1fca034c021021a) (w 0xd4c3d543038abe 0xe6e43185ab0b16 0x4a20ac0210a7d 0x2c72009c0090022)))) (q (q (q (w 0x18442e38887070e 0x20f406282b10c26 0x21cc42f81cd0afa 0x10542b0855f0ac6) (w 0x163445487aa870f 0x2554431443d8042 0x1eac409858b08ae 0x16ac41c835315a2)) (q (w 0x216c21e88450afa 0xe1c20a802110de 0x1b62034c069057a 0x10561a68387863e) (w 0xaf4019888b00d1 0xb52034c0210ea6 0x1b641ae830d0162 0x24c0d940b18626))) (q (q (w 0x6ce0ae816102de 0xaf629a8a150fe9 0x58a21ec35d05a9 0x94411d86e7016e) (w 0x1aac07081e300e2 0xd3410289f5052a 0xcd439886d90ede 0x21bc37a8337063e)) (q (w 0xcc01080690afa 0x162443140b782fa 0x841cd444d908a 0x5f6019817d016e) (w 0x1b643b7829513a9 0x1b9c228c31f066a 0x15ec43783370e62 0x143410485d90fc6))))) (q (q (q (q (w 0x82601086f500d2 0x4fc276c5350fe9 0x10f4186829709d6 0x1b641ae820511a2) (w 0xc4c05887310ede 0x82c37a8329064e 0xcac4378069021a 0x228404440b18042)) (q (w 0x2ac411a823104d2 0x13ae0f1851300ba 0x1784364861b077d 0xe3c32e86590b92) (w 0x204c23e840d07f6 0x27d443486ab09d6 0x214441c86f5021a 0x1b6410283290e62))) (q (q (w 0x13ae193876f0626 0x12e457a80ad089d 0x8142898ab10d56 0x13c637a88eb00da) (w 0x70c44e852309c9 0x196430a88870562 0x204c1fd838f0cba 0x13ac475829709e2)) (q (w 0xc4c398876f0db2 0x157c2b18329064e 0x31437a80690ac2 0xcac437820910b6) (w 0x2114156810d05fa 0x1f8c05887ab0b1a 0x84019817d1072 0x24b405781628163)))) (q (q (q (w 0x1b9c25c89ff00da 0xc7418d87310ede 0xd3447288df0db2 0x1bd415685ab06ae) (w 0x5f4058810d11fa 0x82601080690066 0x94411d86e713a9 0xac435581c300e2)) (q (w 0xd3410289f5052a 0x197436c876f0c2a 0x269c18f83350e62 0x158c104886f066e) (w 0x214437a80690ac2 0xcc0be8839018a 0x2272058c0b10042 0x4fc0f187f50a6a))) (q (q (w 0x27d418682970d56 0x1b641ae826d11a2 0xc9c18987310ede 0xcac43786f50652) (w 0x162c3d5803300d2 0x5f601080b110c6 0x1eac0be88a90fc5 0x8405888630b16)) (q (w 0xc7438e40338066 0xcac41d40b18f62 0xcac501417d8fae 0x8140e487e4840b) (w 0x25c50085388393 0x15ec268841b0146 0x816256887d0b4a 0x82619483130e35))))))) (q (q (q (q (q (q (w 0xab40e440b18162 0x9b64d786470393 0x1b6425682bd04d5 0xc9c18987310ede) (w 0xcc01087e30652 0x140a0bbc02102ee 0x1cc2135c5090776 0x1b6410282bd863a)) (q (w 0x16ac47e834d11ca 0x81643886f5055a 0x114419b81a70e61 0x43405b820510de) (w 0xcc010887100d2 0x84438839b02ee 0x16dc468402182ee 0x1a648587048067))) (q (q (w 0x1a9205bc0210e25 0x157c5144177819a 0xbf64048870840b 0xe6e288851b0765) (w 0x21e21ddc2e31395 0x8403444518ac2 0x13ae1448ab480d3 0x4b2030c0610111)) (q (w 0x14cc17e44f180a6 0x216410288108a07 0x15cc0344507906e 0x121404e84d480d3) (w 0x171c05a842f025a 0x135610188fe813b 0x1426571868311c1 0xc4c3b780330db1)))) (q (q (q (w 0x1aaa285c6f5064e 0x1b6406a80cd049e 0xc9c189850b0ede 0x1c3c19487310972) (w 0x142e226824f8042 0x10aa252c4a50fe9 0x140c3f1850b8a16 0x1f8c127842a8a67)) (q (w 0x85421e424f8a06 0x1dbc36c8087126e 0xca419383130e62 0x93c010870f01fe) (w 0x140c3f182fd0a66 0xa5c49786aa810f 0xb8c284421593fa 0x142c07f85dc849f))) (q (q (w 0x10ae010870f05c6 0x142606a80cd0d55 0x21a285c19d024a 0xbf428187e30856) (w 0x10ae2b9889a810f 0x112c003811f07d5 0x11842ca857704ee 0x10ac2ba83b50a1e)) (q (w 0x210208fc08700d2 0x9de396832b0ae6 0xdb208fc087023e 0x7dc02485db02fe) (w 0x2b2c4dc83bf0576 0x1a1c31886070c82 0xa241c782050d12 0x5f2024c40d039a))))) (q (q (q (q (w 0x13bc21c80490aee 0x20542ba885d113e 0xcac21585730eaa 0x106c24f88288577) (w 0x68426988eb15fe 0x118415d88530b56 0x3f42b986f90e86 0xcac034842b0626)) (q (w 0x21c195857310d6 0x5f215dc11f05fa 0x15d43ee85771166 0x127c004441b8fca) (w 0x134c57f86a507da 0x106c3ed8947139e 0x1d0c3a681c907ce 0x1a421584610ae6))) (q (q (w 0xaec3e880870fc2 0x203c3cd4069823e 0xbf40348a9c823f 0x10cc15784e880d3) (w 0x15842af888511b2 0xf9e17c89328577 0xcac21585730e22 0x1a428880870042)) (q (w 0x10ae0ce80888837 0x1c144658933111d 0x21c01085110836 0x162c385406980d2) (w 0x1a413b441b8e02 0x76c3554069810e 0xe3c50741db83d2 0xed4409840d04ef)))) (q (q (q (w 0x157c29184470756 0x14ce06a8a4e8a07 0x1e420787f70121 0x18dc2e7866d009a) (w 0xf1c1c0890d0c72 0x158c31e8675077e 0x169203cc0210ac2 0x140c43440918972)) (q (w 0x20e42bd885b0122 0xca4203886f0e62 0x162c43187e30656 0x21c3d5858d108a) (w 0x17dc57f409180d2 0x1bd42d385450332 0x103e2d382fc880f 0x1fd424f83370e61))) (q (q (w 0x6642698aff07da 0x21bc37a840f0a8a 0x21140488851080e 0x1eac2c588630b1a) (w 0xbf4010870f010e 0x17543f1409180d2 0xaec03c419980d2 0x16342c5840d0092)) (q (w 0x66442d8869071e 0x116c41c881310a2 0x2114048845508be 0x1c3c3f187ab0b1a) (w 0x126010808700d2 0xc0a034c2f70e25 0x1a1a03cc5290d0a 0xe3c18189ab013a)))))) (q (q (q (q (w 0x205c41e87570a52 0x157c1a5884910be 0x1c4c0d488730ac2 0x2b8c48b886d0042) (w 0x15d42ca85110a1e 0x1c4c4de857700d2 0xd2a043c5730042 0x239c22840918aea)) (q (w 0x11cc23a8090813b 0x1c4c2bb8573010e 0x67c45640878042 0x1a2406386070e6a) (w 0x20f43ab83030ca2 0x15cc439857710be 0x2dc436802100d2 0x1a42ba85950a22))) (q (q (w 0x118438940918042 0x21e01080870122 0x2461708add0b29 0x15cc388888b010d) (w 0x1fb404340b78042 0xd3407e41998ae6 0x4b207ec31f06ee 0x2d40208733033e)) (q (w 0x171c4d083c712fe 0x1a2434386150c82 0x10341c781cd09d2 0x214c40a87550f5a) (w 0x157c41d885d10d6 0x2442b985770aea 0x16542878511010e 0x2dc17b819908c2)))) (q (w 0x1cac0cf80fc8577 0xbdc0438575066e 0x1e217ec2bb016e 0x202c40886670922) (w 0xc0e287855d100e 0xcdc07e819f0e49 0x2dc17b80870aee 0x34b8576)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,14631403653),(8,14631403667),(9,119861130395734),(10,89070240825456),(16,7986389017),(24,102815948365981),(25,544750141319921844904694808710),(26,1582191373794258791636246970105860),(33,10920927381589449711621),(36,12885876789),(38,9740061028098951421956),(39,1582206226354241226135316910358532),(40,193140408490553001469529890820),(48,7416374830838089588870),(51,900812294652502148),(52,1144051207503290392),(57,66498483964537087903080581),(60,309521886449677366746887397417),(61,14942214005766452543494),(67,9372067512758213468213),(68,95668115996806),(72,9408961000907176681655),(78,13171511252515788857417),(84,93696104699460626340290579),(85,130869245464505973024653331),(87,7822230220408129495172),(88,105565599793205),(91,9187518986334352891957),(96,267426182052122370021991555097),(114,10330460425648139870228),(117,1022563257273840240219490779155),(126,77078208348277211134926901),(130,968378385838825631),(131,819742003801809042),(132,963857191877664914),(133,4381530368342878032642343640907921),(136,2080949),(143,1035937877672779848),(144,1026915284315185189),(157,120960977199261),(162,8080516166485946712196),(169,13171484234766650777648),(170,427433869561422694720931460888559387893810),(173,37726371512884956802973384372658518878577282498566),(178,11437512780695071825939),(182,1585320401322631191),(185,98967590248507),(187,58034416793731346417614912),(190,1135023667215499317),(195,106390084321065884673318929),(198,292186494068963530444903096358),(199,1947304459941199242945950717706246),(204,9187518997881976447029),(217,554663635604186041877978603668),(218,10920927384338228887560),(221,124825206662251983023669283),(222,8707655931444424056965),(228,138551351525429),(229,13134644785966536302633),(234,1338767792904755849467804898082820),(237,1117018613012013202),(239,1012664271464551554390421651462),(256,10847144907794660253730),(258,13134617764367899893796),(260,102265050898485),(265,819750800968704162),(266,614073876456585538401796759688),(267,1035927981531660455),(268,126456052408487),(273,828761848245624985),(278,14497276039),(293,296760788041313190439944448717391366594693),(294,71636086715060426458071173),(295,1148518521636069520),(309,1071983719269867686),(310,138551351500853),(312,12148080680),(314,119860458913820),(315,32644723813297375142289478),(317,828762947891437715),(320,108210298332287599078989865),(328,58337570675921678262050950),(329,7121298997547499757702),(338,15385147566806989971476),(349,75264155675685147663851573),(350,136349911310389),(351,1396149973036613654),(355,107599010140682712871411717),(356,2535593386950121762498449059921942),(358,104465954168967),(361,124825317342716425280978979),(382,75264155675685147328151605),(385,41376947742239163201066383331945938997),(416,51343196109873635959484802685452058630),(417,11437512782895235981337),(418,193137991266184144307630505990),(421,75264155675685147328020533),(423,1134999469436608552),(434,17114259615),(436,1860020734655774742),(441,37783433354953238615048212),(448,179227241136199),(449,7261357679448126950716917101412356),(451,12483272757),(452,8523427179288354660498),(461,136904835653801),(462,64382863798220936614838405),(463,1044961021390069893),(465,1026937276964864197),(466,1026932878649892996),(467,309521886228262389718572482633),(468,1026937276964839556),(471,179226167279687),(472,179227241021511),(473,15436677319),(475,14362935495),(476,15436792007),(477,1040432130579177622),(481,4381456082568430915963916080717860),(485,1482864),(486,4726336288503675602130811822981265),(495,1035927981128605736),(497,986377388634980484),(498,900808995714924616),(499,1121523864993865881),(500,1531270608053706772),(501,574473094970082794893887996036),(507,61963942288379895728021637),(508,103367511472574634396368969),(509,102762421292397422382063641),(512,11474338714848751591460),(513,114912656949392),(514,774708206148550700),(515,77078356169953623202783385),(522,1148524020670373941),(525,1035927980054863896),(527,1076457628526428294),(528,123159329734800),(530,2194621922925877764432064081780312815494373252957877616644),(533,6420192104062886551686),(542,1148520721598955670),(546,12544348967910376710164),(550,136354878636151),(551,127008023060630),(552,12544321954009664102473),(553,136903627808966),(575,51675685662887813990250139063127580692),(576,56220954281838906400981132),(579,17614238568164229386743450646725435398),(594,1117016417478852821),(605,1576312102422495262),(608,93393098625440303915671572),(610,29319919496391667547873300),(618,70126146975197199200444552),(622,255045572327589054522597621764),(625,3791545930403809003446374208012030985399115782),(629,111225344864155832655814697),(630,1139547061073166509),(632,65288783381669163501232261),(633,292187098531859823111512309828),(637,9408961002007695204567),(640,886458769287655812822064316457),(643,107602810615872688256581668),(644,1116981778567078037),(645,614073876050703118438101033096),(656,16710795316),(658,139104865722396),(661,7971868421698958719153862389284900),(665,59243748473242993885773957),(673,1648378493627318318),(675,1135028610454421532),(676,16040902830),(677,17047609518),(678,34155954888303855178162196),(680,13134644792563942072356),(681,17047437516),(695,3800421132487614603289),(696,15938536383717355175986),(707,15302303844),(727,140203705983159),(728,14351864145614343290884),(729,14352044320389790793794),(730,14499438098204019703812),(731,8117346601489669456017),(732,14647012050793696116740),(733,14610172612439680614406),(734,15089733908562725355524),(735,15089787958356128956422),(736,309521886043776930732528926745),(737,240188780772717486579109855257),(738,3481897),(739,3514709),(740,3547417),(742,8117409653533988520083),(744,186922681524244),(745,842268249215500451),(747,14794640053176776130566),(751,15385134061506068627506),(752,3481929),(753,3481959),(757,3449113),(758,963856087936147509),(759,3514649),(760,3121509),(761,2089135),(762,8449514117596844277894),(764,3481969),(769,1535756613347213332),(770,16020112000496532172603412),(771,3547433),(772,3219755),(774,250080512621206049824081870856),(775,3449141),(778,3547445),(779,623990696393527666154492207129),(783,3547447),(784,3383611),(785,3350845),(786,5030515483991470279207996773105816),(787,756693807639068712),(792,3547457),(793,13577952160616398290992),(795,3252551),(799,3449161),(800,3514697),(801,3514711),(802,9187491964736656031880),(803,17114292407),(804,837765198806908986),(805,15053020595190753755202),(806,123709756498077),(810,12618104419007823659030),(811,1531291499445788740),(813,1013416030708703366),(815,62870636635070971071570060),(821,139648849559684),(824,1026909785281298532),(828,3514721),(829,729668911339962396),(832,1013428676904353937),(833,1148522920622030982),(837,855785096552374425),(839,963859390498111574),(840,2941271),(842,954852191243370580),(844,869299743993495686),(849,810737003167514676),(850,864780198695960640),(852,15237560108916392214578),(853,136350314676356),(854,729666712316706840),(855,1134996176338190460),(856,1008895386771816544),(857,14499438109751106387972),(858,65893984305373307922112576),(860,472948712347018595385354674312),(861,11437512784544503603222),(866,1914089222039158852),(871,62870636635070970534658181),(875,32644797613767974376046633),(876,1523770),(880,123709890470023),(883,869290396399935622),(884,140200283398314),(886,986394433817075869),(897,34156139261161302376448008),(899,292179540974397115527594188822),(902,12482682909),(911,58337570702943275355152518),(913,138551350435869),(926,13134568224770857803817),(928,57430765657770061112615070),(929,138551351279669),(931,8560262140434175893637),(934,138551351410741),(936,1026919682362179621),(944,6494033130150792765585),(958,117659959255191),(961,119860459110452),(971,51513264203524986388969750141889331220),(976,126458199982199),(978,1035953270835568740),(980,126456051982448),(985,837758600931737658),(986,1121523865061171369),(987,118780098020886115820675078),(988,982954919004746136508650536964),(989,2150175607069896720337866078683142),(994,1148524019731210374),(995,13208400238163494576175),(999,13577312604387119996973),(1002,119860459208768),(1012,8302025743846253764742),(1013,15385071001764564074516),(1015,16711122996),(1016,421969742677092898114105378711087295365124),(1018,16644784332),(1020,11438129791437348683801),(1022,12752158772),(1025,10330505473189352775685),(1028,139654688407605),(1037,954858789118541908),(1042,136902084083837),(1044,138553096503420),(1046,139654889570357),(1050,1035951071812313184),(1055,1035944474742546516),(1056,1135033562149388407),(1062,7896062250293575213208),(1072,139653413519479),(1082,13208377720165357772847),(1083,12617964804669589348377),(1085,1481734860644696132),(1086,1013405584475791494),(1087,71333670855769177309012108),(1088,3416373),(1089,2150158270771006118228631549427716),(1090,3416405),(1091,3481957),(1092,7969822189595405746312),(1094,70126220757662197494259848),(1096,3383607),(1097,3383655),(1098,2941285),(1099,869299193835290793),(1100,3416445),(1102,8707655931444088512657),(1105,1603349094557589540),(1107,2793781),(1108,17114341559),(1109,12581116343169574944788),(1111,100065961246871),(1112,855785096552325267),(1113,37783322697008994323177545),(1114,1589821251701588036),(1115,1445708812874547232),(1116,2089023),(1117,869297544769233072),(1118,2150158270771006118235229424582662),(1119,292172589650934328110566522900),(1120,1616854396015837232),(1121,2548009),(1122,119310501748822),(1123,101716973527080),(1124,3449189),(1125,101716168220736),(1126,7121258459103539544200),(1127,12581116354168382291997),(1128,6899906537417474179206),(1129,70126146939162904623366280),(1130,1531271707766587412),(1131,17114341563),(1132,3416421),(1133,842261651340263558),(1134,1661887642906165284),(1135,869292046204256390),(1136,7010586999660439797894),(1137,828762948092846230),(1138,1148524020670529670),(1139,2924885),(1140,11437512784544503603238),(1141,1148522920890466438),(1142,140203706032311),(1143,1139532214243139642),(1144,1387138925356941332),(1145,1715930838434857028),(1146,1121523864054464665),(1147,869299743725060230),(1148,1121523315238314134),(1149,88521357598816),(1150,140203236270255),(1152,869292046472691846),(1153,12550619199),(1154,138550008356917),(1155,8707705472689861066915),(1156,75263491412734719762284680),(1159,136902687924377),(1160,7121271975400248180870),(1161,869297544769233046),(1162,309519165776233378077517357088),(1163,8523265057397478129798),(1164,9408708773486634729606),(1165,102266124640309),(1167,6899911046515867852950),(1168,140200283332778),(1169,1148520721666203798),(1170,16644481148),(1172,106115422871725),(1176,9408708773486836031622),(1178,1135009369000779821),(1179,102816619552941),(1180,75264155635161002522738824),(1181,842259452048605331),(1182,102816619421853),(1183,869295893890916489),(1184,104466155413667),(1185,3449173),(1188,1117018063993380901),(1189,1477220814650114065),(1191,1582191373794443236556237485244420),(1192,136349911359547),(1193,1603340847884836900),(1194,127008090284233),(1198,136351925370945),(1200,3383639),(1201,10920936392637465042980),(1202,11437445230550093021225),(1203,968375087236694169),(1204,2048768509300306193827614299308036),(1205,12483649703),(1206,11437512782895236112425),(1207,8707786537483153735837),(1209,855784545856987286),(1210,968378385771602073),(1212,12544240884268099248148),(1213,12544240881519320178708),(1214,107606942186582415216246804),(1215,102762421346442267177951261),(1218,13134568224771998818340),(1219,972895730301067417),(1220,13134568225872584286281),(1223,6789194545579271716903),(1224,127558851551271),(1225,12987016787981905764384),(1227,14462598659850004201478),(1229,108203214751036999385817126),(1230,11437373172956055093273),(1231,101167350997015),(1232,11363649243207575085076),(1233,1121520015763841193),(1234,1531291499445788692),(1237,32644723813298474989461524),(1238,2535605757282980691381772666060804),(1239,139654889734197),(1240,139652809531549),(1241,139650056855581),(1242,11437512780696078565398),(1244,10920927384338698674184),(1247,139653413257335),(1249,12618469227620205215766),(1252,8449514110450958409861),(1254,1531274456680013844),(1256,881516070392514679996881862677),(1259,106113610014769),(1260,6383294111765882896529),(1261,11437445230550093045801),(1263,14631403655),(1264,138554371768541),(1265,17113669695),(1266,106115422715932),(1267,140203706032315),(1268,107600891978832145730543714),(1269,106115691372688),(1270,107598567364772951415431204),(1272,106115154411564),(1273,104466155430061),(1274,104466155282579),(1275,968378385838825619),(1276,13208945181965079560230),(1278,6789181034780523896965),(1282,13208400242012121243686),(1283,1116992224263118997),(1284,16980574260),(1285,16644014132),(1286,292172589650911815061104410632),(1287,32644723813294625893433412),(1288,1531274456545304595),(1290,120960977428637),(1292,10330613552982870097937),(1293,16980574308),(1294,1657439569421631536),(1295,107606942186582415551791124),(1296,138555176222820),(1297,107606942218116409841975316),(1298,252563344724350988826827685894),(1300,13134536697925339783204),(1301,9408875411621388148896),(1303,1035932928931324066),(1304,2810137),(1305,2089071),(1306,31133566412661804620914708),(1307,153933305774087),(1310,3726625146244608368665),(1311,1531277205727518740),(1312,1603343596932341796),(1313,16644579511),(1314,16644579382),(1315,869295894964731967),(1318,828761848849531013),(1321,1603340847750127651),(1322,864785694038827049),(1323,309519165702428380786294333465),(1324,869295893890867341),(1326,8449545644995675234437),(1327,980472087565787576298069237766),(1328,628940037776913479627451900052),(1329,1531274456948449348),(1330,105565196886075),(1331,15385039467768126316549),(1333,886468435639804847612737404950),(1335,1531270607113715731),(1336,8707732492637753811089),(1337,9187527986383426224180),(1338,824258248752439446),(1339,27808430166968156451012616),(1342,25692699239097478362071048),(1343,1121523864994128056),(1344,1121520016703406230),(1345,136904298913990),(1346,76169337240737896247361660),(1347,11363649242107861958661),(1351,837768495126552628),(1352,102266662002753),(1353,119860459159610),(1355,84628386433217747979804692),(1356,1607835650211070020),(1357,32644723813301223768604740),(1358,2089190),(1359,250093207596888775321025060889),(1360,2810197),(1361,35666780080896418228256788),(1362,70124486732196270763475077),(1363,869295894494970001),(1364,869295894494945425),(1365,17114644673),(1366,292188005484523999757662289990),(1368,8560118007651766509701),(1369,13577312605488040771629),(1371,6287752498754880331020211216056324),(1372,13134568225872584024105),(1373,15237506057473788264470),(1374,6789163018732612681777),(1375,12618104422856248696902),(1376,12987016787982039982112),(1378,136901680930881),(1379,75264081708555525170733222),(1380,102763306790158905553362969),(1381,10920927384338698674214),(1383,65289410742128095838478472),(1384,3726625148993387438105),(1385,1711436585126092892),(1386,114861087508179586625798212),(1387,103366957998189880329822233),(1388,1121523314097316009),(1389,107599010140683813456879657),(1391,292184982837838984368496099348),(1393,12349530247),(1394,140203169136814),(1395,1393944954803470532306562123364968728857985028),(1396,12618104419006816870422),(1397,17114644654),(1398,2924887),(1400,101167352037535),(1401,255046176679849920945535090713),(1402,8117409651884117090444),(1403,13134590743870720876589),(1404,139104060285085),(1405,842274297670394025),(1406,1040457421293019305),(1408,869297544769233062),(1409,1891547581784653856),(1410,2474746155116667824822939088732185),(1411,10920981434130827100196),(1412,1035923583283822759),(1413,869299193969320086),(1414,120409275457693),(1415,6899875013320668119180),(1416,1121523865665151129),(1418,8117553783565672751244),(1419,869297544165146778),(1425,98964436025409),(1428,75263602228335191608819848),(1436,792357794110791564582921420848),(1437,11437373172956055117849),(1439,810740296265924657),(1440,1008905280966885441),(1441,139654889734324),(1443,138555109965933),(1446,138555109671092),(1447,16913178748),(1448,1745020),(1450,15385071002865149321257),(1452,1116976276176281621),(1459,12581134352072405491732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2376024,get4 s2376024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2376024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c07e819f0e51 0x22cc3d1874b1342 0x14a427286890c2a 0xe3c28880910abe) (w 0x165415d83030696 0x15dc17b819908c2 0x24617e8087016e 0x213c28384910139)) (q (w 0xc0c1a580910ea2 0x15d415682bb05fa 0x165428785110aee 0x2dc17b819908c2) (w 0x664230859509f6 0x21e04380b705ee 0x261c47b83cd0765 0x3fc2ca8ae31616))) (q (q (w 0x1c4c43089bf08c2 0x106c454806980d2 0x1ea2048c021010e 0x157448783df00f2) (w 0x47c45987a880f3 0x20d4420849100f2 0x15d445487a5107e 0x21c03485770ae6)) (q (w 0x1e602480910042 0x27617b81ad1455 0x2a0c26983c90765 0x2c440d6809d0f42) (w 0x1a4048807908e6 0x1a60248021010e 0x1e60d481970111 0x494043c09b06f9)))) (q (q (q (w 0x1a44384091816a 0x2de02488a9013b 0x55207ec5ab0139 0x1b42db81590b46) (w 0xc7405a876f0e62 0x188430a82b10636 0x15742b1867f0d12 0xdac46587531292)) (q (w 0x1c3c47e80790af6 0x239419e82ad0042 0x1b641b780690dea 0x12404e80fd069a) (w 0x8144aa8812823f 0x15f441c811f02ab 0x1eac2c6884510b6 0x232c3a98949016e))) (q (q (w 0x84387857b06d6 0x47e15680690092 0x1b642db831b0edd 0x12142d5834d11ca) (w 0x171c4bf84510e62 0x204c41c82050d0e 0x47c09188c508aa 0xab446587531292)) (q (w 0x1bd42bd885b06d6 0x211420388510092 0x27405b87ab0b1a 0x47e03480210e1e) (w 0x4aa0ccc57d1071 0x1a43878049010e 0x221c0aa40878042 0x5562c688450c22))))) (q (q (q (q (w 0xac405a893f0259 0x21c2b1894902aa 0xab40cc80fd11ca 0x216c05b87ab023e) (w 0x27447e80790af6 0x1a437a80210e1e 0x237c1be40878092 0xd5c04381558ea6)) (q (w 0x23f403c811f01fa 0x84387809d0dea 0x552043c04900d2 0x10cc32e86151342) (w 0x1a437a80490ac2 0x3e452c848082ab 0x2d406380910e62 0xd5c1a688e502aa))) (q (q (w 0x2314409838f01fa 0x211408f8199010e 0x216c05b87ab0b1a 0x27447e80790af6) (w 0x1a438786f50092 0x105407e40218042 0x124438802110de 0x162c522402180d2)) (q (w 0x124034802110c6 0x12620483be8043 0x354029819d024d 0x8ec09c808880d3) (w 0xf5a043c30b061a 0x1aaa012c0250056 0x1a52048c1d903ce 0x1a3a04ec0cd01aa)))) (q (q (q (w 0x1aba05bc0cd01aa 0x1e5207ec0cd01aa 0x264a08fc8711012 0x264a093c9430cee) (w 0x36c3554155916a 0x44408f4205819e 0x2a440e48792823f 0x22144e889788577)) (q (w 0x121a17ec38f11b2 0xbf450f84d909b6 0xc543ac430389d2 0x1ce21a5c91b0eee) (w 0xcbc3ac434f869e 0xc0a1e4c9050f26 0xe3c46c8885039a 0x27606c809c8607))) (q (q (w 0x289206cc1c50b71 0x35435141c587fa 0xf5e4fe86a2879b 0xf7e24980c71399) (w 0x101e06780db0d49 0x222207c3290e29 0x1056005813d13b2 0x154a030c03900c1)) (q (w 0x56220dc4a30962 0x9bc58444518322 0x13a2137c30b059e 0x115626b838f1532) (w 0x10aa240ca2f14e9 0x674092442b8322 0x644044448780be 0x16406a8487024a)))))) (q (q (q (q (q (w 0x7640f386a48323 0x1366103822a8973 0x1640c8828f03c6 0x17b43c344fb8006) (w 0xc5c18987168a07 0xa3c14b80888a0f 0x19aa0ebc1d70456 0x14fe06a80cd11c6)) (q (w 0x114209bc1370165 0x37435544518272 0xf6426a85f48ab3 0x135637a885b0a32) (w 0x22322aec0390251 0xe26105850d0712 0x14ca0d8c1b10255 0x15d442f450d83da))) (q (q (w 0x158e1ca84e88a67 0x160632c85650d89 0x77a0bbc0d502ed 0x73c2b1417f82fe) (w 0xfac01583d8839f 0x77e0ee89068057 0x29322b1c1fb1409 0x5d40a345a381b6)) (q (w 0xe3c43d83be82eb 0x1dc418c875c8b73 0xc2c0ba83108b9f 0x16842f8873c82eb) (w 0xa3c58745d58a52 0xa1c0a989ec8bb3 0x29ba0a9c1d10a5a 0x32454345db8176)))) (q (q (q (w 0x177445384348bbb 0x802064c0c9072a 0x10343e741b7836e 0x78411145ed8a5a) (w 0x17d60f082b68be3 0x16922fbc6350761 0x154c2fdc4b10a6a 0x100620089648c37)) (q (w 0x2c1a2fbc5f70ca9 0x102c264462d83f6 0xe4c21a440b891e 0x193e2518b14886b) (w 0x2852328c041045d 0x7fc3c644a38946 0x199e35987f08cc7 0xa3420988b706d9))) (q (q (w 0x8de11b8306851b 0x452183c5eb1605 0x199a209c6551462 0x17fc300889114ce) (w 0x17fe06f86ae8bd7 0x1cc4333c031140d 0x17fc399466d8ede 0x4f40d980b28bff)) (q (w 0x6ce1f9802c8167 0x3ec0df83e3028d 0xb44167830d0616 0xb3415b80d701b6) (w 0x77431341479162 0x10120dfc73703d6 0x6fc0f081d903ce 0x2460488752837f))))) (q (q (q (q (w 0xeb432a869109f1 0x79e21183f883b3 0xb360f581dd0d55 0x4da1e6c0cd0799) (w 0x12ac00841018202 0x1b446d4137893e 0x20a21fcc15d07c7 0x4dc0ae4405961a)) (q (w 0x21f40af44f9827a 0xdfc1c284e48d0b 0x1ccc06985fe86ff 0x1a460bd8a5e8bff) (w 0x88234bc0530149 0x17ae01a89970bd6 0x9fc2f580d90d21 0x5ec0c28035141a))) (q (q (w 0x5ee121853881b3 0x11426d80b903a9 0x26141e384e51446 0x22142714045871e) (w 0x264422141859102 0x75621180f1057e 0x1aaa13fc5830f21 0x6fa221c16300e2)) (q (w 0x17c20a3c1471162 0x173c38d81bf85de 0x138e1b583190576 0x14e63b7866d0be9) (w 0xaea2f5c6b30585 0x35c1e642bb86d6 0x17c601088e8879b 0x266a348c0210d75)))) (q (q (q (w 0xdc0e246a78b12 0x79e2c481e6838b 0x2b7a35dc0210e0d 0x340eb46c58b12) (w 0x646001819083af 0x2982364c021117d 0xe144b447018062 0x7662c481d8870b)) (q (w 0x2c12271c33109c5 0x1fc12547078b1a 0x10962b084248497 0x1c2e1f683ef0b49) (w 0x6322b1c58b0ac5 0xcbc271418d8b12 0x62e0c5828c89c7 0x1092125c3e10495))) (q (q (w 0x1424221428d8846 0x110e081893a884b 0x8da093c493024d 0x14bc272412f825e) (w 0x124e1cd8446846f 0x1562278c0dd09e1 0x126c25240d181a2 0x1296574899c8937)) (q (w 0x58a183c307022d 0x258425240e181c2 0x1a12252c0f11122 0xcac13f452f80ee) (w 0x1566457848284ff 0x253a342c2030d55 0xb0416181ff03fa 0x2c00186ac83fb))))))) (q (q (q (q (q (q (w 0x122e2458a628e33 0x32a392c3290f25 0xcbc49a40cb8bca 0xcc439245cf8b9e) (w 0xfe61fc81608bcb 0x34c57a83e309f1 0x2b9c27243e38016 0x13a6245838509d2)) (q (w 0x1bd43b780870e61 0x15e418040878af2 0x9341f987f48603 0xc2c355889d00aa) (w 0x27d415a8031161a 0x14e43b78731052e 0xb4a043c579010e 0x15e433642398472))) (q (q (w 0x16ac0884087810e 0xb4e18082b6849b 0x1b62180c8b90221 0x2afc40e44f98632) (w 0x59c072453987fa 0x59e1ff853881cb 0x1d040f181b312dd 0x6ce036805505ca)) (q (w 0x1d040de83ef0d9d 0x2d0a29cc06f05ca 0xdac2cf83011172 0x159c2b5815a8603) (w 0x2b04028801d0866 0x4642e884bb098e 0x762eb866f147e 0x46639984ab10a5)))) (q (q (q (w 0x720adc2730a91 0x17bc30580c50512 0x62430986790b8e 0x14e40a681b2803b) (w 0x9ce49c8ae48367 0x1dcc3e58b0d0c35 0xca419383130e6a 0x21cc19e857f0f2a)) (q (w 0x57a180c8b90602 0x21f434044bb826e 0x14e61ae82ce898f 0xf8e09e813707c5) (w 0x12920b8c17106cd 0x123c21a43678b1a 0x111605f8444886b 0x1e42247c5e9110a))) (q (q (w 0x15cc3d644a58fde 0x288443745d18f56 0x186e2b98a1a8baf 0x1fbc49245d78bae) (w 0x15fc42344a5894a 0x160c42d466d8f0e 0x13bc2a4466f8af2 0x1a0645589cc8a93)) (q (w 0x15602a81e30059 0x30c314803506d1 0x1c96141805086d3 0xda625b80b906d1) (w 0xa92394c8a30b41 0x23ac05a889d0a46 0x7f2395c9f51276 0x1cac35180170d66))))) (q (q (q (q (w 0x162c48a878b03ca 0x1dec3c086d30da2 0x1e2a359c4910062 0x1cac05a81e512f2) (w 0x221424886d31276 0xf041c6864a8e57 0x168408785970b32 0x1a8c0de8523054a)) (q (w 0x18dc35983810e56 0x3bc2dd85bf132e 0x1dec3c086d101d2 0x103424884390062) (w 0x145c469410f9132 0x1e2c2948044871b 0x45c0f88041071a 0x9f4141810f057e))) (q (q (w 0x221446c863f1672 0x19dc44886310b92 0x264c339867d0cea 0x90c15d810d081a) (w 0x1c5c3bd86d10792 0x6241a785e50656 0x11618084910316 0x27d4008835f0a5d)) (q (w 0x1342087c13d026e 0x96429b83ef0956 0x78c03885d910fa 0x45c3928b38826f) (w 0x62408685e70c52 0x23c42ee87b88317 0xa84141801d0b76 0xc0436480ed01de)))) (q (q (q (w 0x20a200ec189018a 0x2c34542830d0366 0x1be41ae88d1127a 0x10641cb827281db) (w 0x2c34542882900ae 0x9ce1ae893711a2 0x96418489e102c1 0x23ac03682970ec2)) (q (w 0x1bd42c181e1010e 0x1b64197876f0cce 0x129419887310632 0x932043c579055a) (w 0x2264394416186ba 0xa241b6862b11b2 0x12140c48869168e 0xb341f180b310a2))) (q (q (w 0x21c3a982d30386 0x19bc2c18301021a 0xc6436c81610cce 0xcc419787310ede) (w 0x15e41b582ad094a 0xd840878106810f 0x11642d5864d0892 0x1dfc3c780450f12)) (q (w 0x1e441e482bb021a 0x86c2f287170da6 0x116043832b0eea 0x4e43c187470111) (w 0x2c3418686a30476 0xc436989f50616 0x41e43e84d28167 0x8620b0c45d098d)))))) (q (q (q (q (q (w 0xa5c3b0822f12aa 0xed4575421980c6 0x23ac03182190056 0x146c22e80b306be) (w 0x1c5c3698429008a 0x15d41e482bb0bca 0x11619580870f22 0xc3435181b30f05)) (q (w 0x234449e89f5161a 0x1b4c3c8804506ba 0x179419587170062 0x11604383c90576) (w 0x1e242048459020d 0x2cfc2948a570e06 0xe3c2d5835f0f1e 0x1e2c369877f0096))) (q (q (w 0x143c57241078656 0x2ce18580b30476 0x294c2d0840b1359 0x226453386791422) (w 0x18ac317888511b2 0x1e3c59f85291672 0x5843c481890922 0x1174059835f11d6)) (q (w 0xaec180810d020e 0x1e0436986d10792 0x1e2c2f287170ef6 0x1141a7832b0aea) (w 0x116043832b0f22 0xfcc367814d00a9 0x22414b81bd07de 0x8ec3c1813900e2)))) (q (q (q (w 0xc2c586830d0d46 0x2ce01886d313ea 0x4dc351813d0975 0x41e01886d310fa) (w 0x1e240c4849102a9 0x1dfc1c7878f020e 0x108c3c885750f16 0x1b41af80450f0e)) (q (w 0x1c5c05988eb052e 0xaec19586d30bca 0x265a0aac0870792 0xafc2f581d50cc6) (w 0x30c0c5889112c2 0x12442e18681096e 0x1e3c08387890312 0x3c40aa83bd0a36))) (q (q (w 0x1b4418087750b1a 0x1e442ba877b0f02 0xd7c10d80450f0e 0x23ac14b806d0116) (w 0x1b4c2f287170166 0x21c1e482bb0656 0xf2415d80b306ba 0x21c2f2832b0e2e)) (q (w 0x36459f83068167 0xe3c53e80b90186 0x1b44180877f0096 0x1634211877b0f02) (w 0xcac3c3877501e2 0x1b4c23784c681b3 0x1a041b48b38820f 0x1e240c484910b86))))) (q (q (q (q (w 0xd7c475808b020e 0x3c406c8b3f0b56 0xaec180810d0eea 0x1c5c3bd87810da6) (w 0x1e1c2ba878b0bca 0x2cc323834f0656 0xaec1958791008a 0x43c3574045810e)) (q (w 0xc437c864d026e 0x23640c28a228167 0x253a06cc0c5110a 0x200c141801d0372) (w 0x18642f48b390be2 0x62436480d90c56 0xa5c43580b310a6 0xe3c2d588eb0116))) (q (q (w 0x209c180810d102a 0x1bdc2eb86f90ffe 0x17441508575018a 0x21bc2f2873301da) (w 0x129404382bb0792 0x22200ec439008a 0x78c11d81390432 0x1be4542830b061a)) (q (w 0x7f41ca897c8167 0x219444885c7110e 0xed430586130c22 0x8640e1802b11e2) (w 0x2cc475808b00c6 0x10a400e851b08ba 0x1be43ff88270602 0x15d406280210bae)))) (q (q (q (w 0x1ccc07685d10542 0xaec1e4886f0bca 0x7602284a5010e 0x12141af846f0fd1) (w 0xfec4e685ab102a 0x18640c4888510a6 0x108c078899d0d92 0x1744150801d108e)) (q (w 0xf2415d830101da 0x1ccc2eb86f910de 0x129406280870bca 0x11c4dc401d808a) (w 0x22442e280430fe2 0x21ac30586110512 0x209c2e882a11342 0x129401085d70ffe))) (q (q (w 0xaec18082730057 0x179439986f90792 0xd3c30b8815018a 0x21bc2ba8087003a) (w 0x10e02284a50852 0xd3c06283010055 0x1142528087003a 0x248c2c98b288057)) (q (w 0x15c08483970832 0x24f454289f5080a 0x10c015835d11a2 0x741a78617102a) (w 0x21bc37c87330aea 0xf242f28045094a 0x10a408680870576 0x742cf84a4803b)))))))) (q (q (q (q (q (q (q (w 0x128c2fd87f48057 0xc4c36c83270ede 0x7401583290e62 0x10e18a86d88057) (w 0x7600e85730055 0xae26b89f90b5d 0x11619683270e2d 0x116022840f0eb1)) (q (w 0x15e103836305a9 0x19aa043c01d0221 0x17d2059c0df01a6 0xdac40440d985b2) (w 0x21e00e80870f2a 0x21c206fc1d30f71 0xf2200ec01d010e 0x740cc40878af2))) (q (q (w 0x41e2c2883881db 0xcac3c84109803a 0x3b6076886f0212 0x1482084c5291065) (w 0xdac0be810f803a 0x3b42bb801d01da 0x5562cd86d8826f 0x3b60768573026d)) (q (w 0x47a0b0c2d7059d 0xc8c3d8407980f2 0x6162e787e50ebe 0x75a0c4c03b0ab9) (w 0x3d40e2418b8406 0x25ea0ccc441087e 0x2fc54b41b391ce 0x1b9c11d8b168373)))) (q (q (q (w 0xc2c0ad85a8837b 0x7562778a9c83a7 0x75e2cb85270b41 0x168210cc5770fad) (w 0x123c0dc422f91e6 0xd9c4f18aba8373 0x187c162424d81e2 0x9ce26b81fb0ae2)) (q (w 0x133a0dbc21d036d 0x118c37a865b0936 0x2d3210ec57706aa 0x1be210ec21d0aee) (w 0x1b74141c6d30656 0x16ac2be821c857f 0x1a9c44a8952843b 0xdd40d4869885a7))) (q (q (w 0x3e422542d586fa 0xeb42fe81b681f3 0x6c046805100f6 0x44c07282630f2e) (w 0xb1432a82b1022a 0x258430a85c91676 0x84329865d1122 0x6e07880c50542)) (q (w 0x14603285130461 0x574038813d0d49 0xc40bb803102c6 0x1e62032c1c90e9a) (w 0x139203dc7e70c8e 0x108c421815d8a52 0x2364442842f0ad6 0x6de2bb883682ef))))) (q (q (q (q (w 0x6dc2948ad302b9 0x5de44c88d902ee 0x3820dbc1bd02bd 0x2a7443340e180e2) (w 0x3dc24082d084c7 0x237a16cc2db001e 0xc061be837706a2 0x16820d9c1b313d9)) (q (w 0x952183c5990912 0x1b9c0de823b029e 0xddc14c869884ab 0x5340de432d86fa) (w 0xd462e389a4829b 0xd8e36086870e51 0x13aa1b3c3470615 0x7440d943699466))) (q (q (w 0x192421e86fa871b 0x20c03e803d0076 0x206a1cbc6d5010a 0xb5c352801d0b0a) (w 0x2c53a8ae30e32 0xf400680030076 0x1b54042808300fa 0xf0418f86d28783)) (q (w 0x13ca1cbc3970df2 0x15cc37a43c19466 0x67c33d4397872e 0xf8e05a80c7024a) (w 0xea41f9c42107a9 0x1066194867a881f 0x277a21ec62506f1 0x2a02225c49d0952)))) (q (q (q (w 0x118e37a803f0076 0x120637a8573057d 0x2b44244c5771035 0x214041807d0dde) (w 0x15d437a85790da6 0x15d437a448f8dea 0x128e2bb86f48937 0x12ee37a845d0459)) (q (w 0x1ac454f85790da5 0x1bd400680030016 0x123c37184bb0dd6 0xe2c51e44c7872e) (w 0x105c2bc8b290da6 0xe425d84c708de 0x122424786e30dea 0x1bd4042808300fa))) (q (q (w 0x105c2ba86ee882f 0x166c1d344178dea 0x1be2244c4230922 0xd343d984890ae6) (w 0x15dc34a86f10b56 0x34001800b0d62 0xec01c86450dd6 0x67c07344898dea)) (q (w 0x4ac0c4848f8af2 0xe4001803b0016 0x12ee37a82f70aee 0x11d423084890dc5) (w 0x1b1c24d86ef0976 0x105e37a86fb082e 0x1204244c5790de9 0xc0ea866a8903)))))) (q (q (q (q (q (w 0x1a9224dc00d0016 0x2c00184170506 0x15e437a8573001a 0x68407342838dea) (w 0xbe42bc812b0312 0xe401d801d0d8e 0x2c00186950dea 0xadc3694189801a)) (q (w 0x2bcc05a80c50386 0x145c13186ef0a9a 0x1ed438c86e30a22 0x1b7417a86451346) (w 0xe5c01c803b0312 0x2c00186950dea 0x14442824189801a 0x105e37a803f007a))) (q (q (w 0x15440e18abd0ab5 0xe4126867f0d3a 0x105c1318397007a 0x1bd42ba86ef0a52) (w 0x1bec20b8aea849b 0xa0e14186cb010a 0xc2ba857903dd 0x8cc14a8231001a)) (q (w 0xf401c86f505ea 0xa740f082be83df 0xe411982310ae6 0xbe4042807d007a) (w 0x24240d8403d8dea 0x1f401c803b08da 0x10ba0d8c6f50106 0xe3c24883a70b02)))) (q (q (q (w 0x19ac17a824c8463 0x2c2b783ad0d96 0x1bd41cb800d0006 0x128c0c44233881a) (w 0xeca0c4c22d0dd6 0x13bc28e424d89de 0xafe27783b8853b 0x85a1d9c50504c5)) (q (w 0x143c131421789de 0x105e28982628773 0x98a263c51104c5 0x1514131420b8416) (w 0x13ce27e826289d7 0x98a1dac3b504c5 0x13fc131420f841e 0x846108826289fb))) (q (q (w 0x98a106c20d04c5 0x245c13144ff91f2 0x143e56c82628a0b 0x98a288c4ef1555) (w 0x9ac131444f889e 0xeee1dd826284d7 0x98a226c4ef0899 0x13bc13743898712)) (q (w 0x144e57e826284df 0x74a028c05104c5 0x13bc0ad41d389de 0x98e27782d882b7) (w 0x112c33d83310d5d 0x1f420184cd0dc2 0xc35283bd0506 0xfaa16cc00d0016))))) (q (q (q (q (w 0x15d424d83b90aee 0xfc01c82d907ca 0xc006800b0dea 0x1aec0fd83b885b3) (w 0x3c40e6881b07d6 0x1a3c351821d0ce2 0xfc23185790aea 0xe5c042808300fa)) (q (w 0xb6432286ad0c4e 0xc37a803b0072 0x2c335800d0016 0x19ea10ec003001a) (w 0x2d405e8437094e 0x114c34780f10c1a 0x15e43518ad11036 0x1f401f8671074a))) (q (q (w 0xe5c14180850106 0x189c10e83e50096 0xe416c86450d5a 0x2c00186f50076) (w 0x2f637a8575001a 0x2f605e81890de1 0xfec0c4c5750ce1 0xbc24486a30036)) (q (w 0x1a3c21183970dca 0x206c23783e508b2 0x1f4042808308ca 0xc05e84730d5a) (w 0x2f637a800d0016 0xfca10ec5790d45 0xa0c03e803f0072 0x2a7c10e42d9817a)))) (q (q (q (w 0x2f435886f50ce2 0x20c40d83970c4e 0xc005807d010a 0xe9637a8575001a) (w 0xb621f5c57b0d5d 0x1a8a1f9c6f508ba 0x2c0068ad10912 0xea41f983e50006)) (q (w 0x20c40d82830ce2 0x2c001807d010a 0x1a3c37a8575001a 0x340058627074a) (w 0x14541d443a58006 0xc23a88f505b2 0x4a216cc6f50506 0xe401d812b091e))) (q (q (w 0x4a6001800b0dea 0x2c1f18b6712f5 0xe400680030076 0x1184347821d072e) (w 0xb641f286f50252 0x1f404280831036 0x62400680030016 0xe9435686270dea)) (q (w 0x4a600680030016 0x626338832b07d5 0x622094c1290901 0x1b7c372802f0606) (w 0x2c00680bd0d62 0x1a7c1b4402f8006 0xc00580bd0d62 0x189c00a802f001a))))))) (q (q (q (q (q (q (w 0x1a8c17b811f0d4a 0x1ab437a812905e2 0x2c001800d074a 0x1f404280831036) (w 0x11d42ba840e802b 0xe94356801507ca 0xe400680030016 0x1bd4141807d007e)) (q (w 0x1ab200ac4a3017a 0xbe352803d01da 0x2c37a84c703de 0xf600a800d0006) (w 0x34001800b005d 0xbe00a81ef002a 0x6c435789151035 0x4ac0bc84bb0ae6))) (q (q (w 0x20c03e80390076 0x1bc405e86b1010a 0xf9428b8671007a 0xc005802f0a36) (w 0x5437a82f9001a 0xe3c1e0866a8073 0x11b4347881b075a 0x20c03e803908c2)) (q (w 0x135c1cb858b010a 0x103401e85170ce2 0x1bd4017851b07ca 0x2f435880150de2) (w 0xe600680030016 0xee37a858f005d 0x1abc119822d0d1d 0x3b4352803b0ae6)))) (q (q (q (w 0x146c1f280390d5a 0x54378803d005e 0x3437a80bd0d62 0x8ba001c00b0006) (w 0x14a411885670ad6 0x222005c491071e 0x96443f823b0496 0x4e40a8890107ee)) (q (w 0xc1f683f500e2 0x560848836801b 0x1a62017c0030111 0xc46840398006) (w 0xf600188da8077 0x238201fc003083d 0xc472407d8006 0x21600188ea8107))) (q (q (w 0x1c7a044c0030d05 0xc14840bd8006 0x47e00189008213 0x2442094c0030289) (w 0xc28241458006 0x626001891882a3 0x1f120d8c0030dcd 0xc14941ef8006)) (q (w 0x8b60018930843b 0xca117c00311bd 0xc1fc40338006 0x8ce00182d48463) (w 0x6f2141c0030855 0xc03c41bd8006 0x6de00181b680f3 0xcb212ac00304a9))))) (q (q (q (q (w 0xc0a642918006 0xe0018300829b 0x3c11e803102e9 0x8cc0cb811e82eb) (w 0x11c2df41978522 0x171431c87c7036a 0x182c30883af1126 0x28d430280f101de)) (q (w 0x8406286bb11e2 0x11e0fd84d70542 0x6d412e808f009d 0xb144ed816b12c6) (w 0x13e0fd82a10042 0xba047c57310d5 0xddc134816f013e 0x5be1a388bb01df))) (q (q (w 0x9a64b0889314d5 0x162432a8aed1311 0x15cc4294293875a 0x64407d802e85ab) (w 0xb8c105805085b3 0x8a452382c080a3 0xb54428422983e2 0xb5601c830c8583)) (q (w 0x6da07cc3b501f1 0x42408f82470272 0xcb61da84468603 0x21421b4c139005d) (w 0x17c12743978af2 0xea62cf84e2874b 0xb8c1d7c0f71245 0xf8e18f87888783)))) (q (q (q (w 0x5721f5c295112d 0xfce32c8565110e 0xfe614b828f005d 0xf8a201c9eb06e9) (w 0xdd21cbc2c1072e 0x64c0d8811f0692 0x91408442918522 0x6c408f8b0e848b)) (q (w 0x42412843e38326 0x1efc46b88548213 0x15e45a04397872e 0xb041cb87db10a2) (w 0x3844f981b08583 0x7560ea882a81c3 0x3145518a7f1039 0xffc1fe80210922))) (q (q (w 0x103e2ba881e872f 0xb04330849102ed 0x2014239838f02ce 0x84487859507ce) (w 0x7542bb8819098e 0x2c4104177881e 0x25ea1cbc397100a 0x201440e81671542)) (q (w 0xe5c160846f08b2 0x16542bb8819018a 0x5dc3848575103e 0x59e0ea84c70042) (w 0xbd438481370fa5 0x4de2cf816705f2 0x4dc0b3c573104d 0x15cc1958826826f)))))) (q (q (q (q (q (w 0x1d920bbc2f70fa6 0xcd439086d90522 0xcac3e98337063e 0x20620b3c16702ee) (w 0x201456881778aee 0x207c0b387090772 0x4dc3a281d50aea 0xf9e23782c08523)) (q (w 0x209c5688397100a 0x16542bb85731032 0x1d142ba881f0522 0xa460b38709026e) (w 0x207a196c45d0659 0x19a42ba86151342 0x314196881d157e 0xff401085771032))) (q (q (w 0x4dc3a281d507fe 0x7563ce81670e12 0x15dc40c8ad1081d 0x1c2417081d5100a) (w 0xa4409b874502ce 0x1f4c00e8176826f 0x4de0b38709026e 0xed41d941679046)) (q (w 0x69e0d382c082ef 0xb020eac4650581 0x11cc160429188b2 0xff623382c0872f) (w 0xb021ffc4ad0581 0x68416041a5834a 0x103e25382c08343 0xb0220fc4a90581)))) (q (q (q (w 0x1074160442b8956 0x10de26582c0883b 0xb02225c4710581 0x116c160445388ae) (w 0x6b60d682c088af 0xb0222cc49d0581 0x66c160445b893e 0x6560ca82c08337)) (q (w 0xb020d7c1af0581 0x133416041ab8356 0x118e26782c088c3 0xb02232c4d10581) (w 0x12f421042c189a6 0x119e25e84b28843 0x11f2236c4bd08f1 0x12f423b446f897a))) (q (q (w 0x1e6040807888e3 0x3e2001c2dd0005 0xb6c0a340f988be 0x59e0b38302828f) (w 0x9ca16ec52906c5 0x16340cc42738b16 0x7f62c581fc8333 0xc0e2dc856b141d)) (q (w 0x15221b1c5790f01 0x284230445f84f2 0x4dc1b140a188c6 0x6bc16041379046) (w 0x15242d64363883a 0x1bf400e875e88c3 0x11de036803888e7 0x20e21eac41d07a9))))) (q (q (q (q (w 0x4dc4a7447996b2 0x120609b84dc88fb 0xd02244c1370b75 0x4dc4cb4341826e) (w 0x126e09b85be891f 0x16ca24ec1370c95 0x4dc295449f826e 0x129e09b88bc8947)) (q (w 0x63a254c1370fe1 0x4dc1a2418f826e 0x12ae09b8ab6868b 0xa3201ac1370069) (w 0x4dc0bf428d826e 0xe1609b838482ff 0x220a0fec13703f9 0x4dc27444ad826e))) (q (q (w 0x6e09b801a8967 0x13a023c137008d 0x2340c7404f826e 0x4de2048464811b) (w 0xeda0b7c16f1225 0x5f20c7c3e70522 0xee41ee417d8ae6 0x2142d543dd88ea)) (q (w 0x12f62bc88388977 0x14da265c2eb032d 0x15242d344cd87c2 0x134604485aa899f) (w 0x4c609881330959 0x1652099c4090581 0xd12269c51b07ce 0x3dc1c444dd81ca)))) (q (q (q (w 0xa4422343898776 0x354066866a8777 0x121c080802e888f 0x26d2080c0f7019a) (w 0xd442e044878042 0x3140e6852905ba 0x180c4d243518922 0x124406285c10ad2)) (q (w 0x13a61a8853289c7 0x27d433544ef8f2a 0x1416018825900e2 0xc409e800d0cd5) (w 0x91412a8378801b 0x4fc0068552848b 0x205c4bc8532801b 0x2124242844908ba))) (q (q (w 0x184c44885c71676 0x2b438988f10c16 0x9c3ca866b019a 0x1ebc0ac80b50166) (w 0xe41a3887100da 0xc40e18245067a 0x340de89b1107a 0x21b4274842a848b)) (q (w 0xe428282950eae 0x2c342a944e994e2 0x1e54223871309d2 0x91c0ac80b310e2) (w 0x29c401c8505061e 0x106c4398031048a 0x340de89b1107a 0x145c11482348073))))))))) (q (q (q (q (q (q (q (q (w 0x13bc3ab82f5158e 0x18640e181090492 0x133443682a509c6 0x1c4c01082a110e2) (w 0x2cc0ab84470f2a 0x21cc2428031016a 0x6f44d8883d0836 0x1ebc22d8523001a)) (q (w 0xe41fa85530dda 0x2c3423b81588167 0xe41fa85530166 0x20f2006c00d037a) (w 0x1d5c43980e106a2 0x14d4436879510be 0x154c0f581ed03c6 0x4fc1a483e30cd6))) (q (q (w 0x6c40a78713027a 0x67c0de81a704aa 0x3418080310e02 0xfbc052802e8073) (w 0xfdc01182590476 0x4f409c866b004e 0x8e018807702be 0x4fc0db806d05a9)) (q (w 0xe40a680230aa6 0x12b2006c00d0602 0x159427281cf0726 0x8e0eb8a530b42) (w 0x20b43e5800d0e69 0x362cf831f066e 0x1b62013c49f0b95 0x20c1a6829902e6)))) (q (q (q (w 0x45201cc37d06ee 0x118a046c113011a 0x17cc01740b387fa 0xd840ce841481c3) (w 0x3344fa808506be 0x21413c81708213 0x118c2d385ab0112 0xba08ac4570142)) (q (w 0x9aa0a6c1ab11f6 0x31c0d9414f8a96 0x20e43b7873102af 0x1e44409885b108a) (w 0x5ce068883882e3 0x1f2073c57701cd 0xe00181a913d6 0xf7a03ec4d71451))) (q (q (w 0x16455241b18ca6 0x6de1b2802e8367 0x4020dec28f09b1 0x4061718967040e) (w 0x73e4e480a314b9 0xb620f5c6b90b55 0x1ac02a41ed85c6 0x27f40c5868e8453)) (q (w 0x9ec1d2824f15e2 0x8a2122c84905c6 0x224c015422981b6 0x1ef418a87688057) (w 0xb8c1018539048a 0x91642480030fb2 0x1e1c39381bf0ed1 0x6fe1898317062a))))) (q (q (q (q (w 0x2c3401983f50025 0x78c2818259016e 0x1da40a3874100d6 0x1a3c127835d0436) (w 0x248c07d82450782 0xc3ec81bf0f7a 0x19b2009c84905c6 0x1f640098327065e)) (q (w 0x3fc29f40138006 0x1e4092873505c6 0x2bec017805f1246 0xb8c07f897506b6) (w 0xb8c07f89231366 0x40427d87b280f3 0x1e43bb834b0412 0x1e617180ff11c6))) (q (q (w 0x248c2bf83a90f91 0x3fc17180790222 0x1dc42ff80d880f3 0x13ec35140b78afe) (w 0x2dc283834b0202 0xc4c18b8319062a 0x3fc4718079060a 0x13ec352407985c6)) (q (w 0xc6c058875f0202 0x3fc4718003060a 0x1f9a058c07905c6 0x1de405887b11246) (w 0x1e407f800305c6 0xce4221871c8163 0xadc3af81850972 0x15fc3f2840701b2)))) (q (q (q (w 0x238c00180790162 0x4aa03cc2e301fe 0x4a058c05f0356 0x644022401380f2) (w 0x64203cc08113fa 0xb8c1a58045123e 0x141c1ad8776808b 0x78c0de8191005e)) (q (w 0xb8c02c8079008a 0x1e6171827a808b 0xb8c03c88e30d45 0x81c2674045808a) (w 0x11602287950416 0x1e61d081e90059 0x1ff2022c04512e5 0xd2a044c7950112))) (q (q (w 0x3ec171818b0a72 0x22402f80450f2a 0x1e541ae834a816f 0x36405b83d681b3) (w 0xb8c04487fd0596 0xa72022c04501ee 0x2ac403580a5083a 0x27f416584608113)) (q (w 0x62c04083e5102e 0x2de07b82e300fe 0x36620e851b07b5 0xf0c36281c3131d) (w 0x5429d8aac81ff 0x20dc204883b0b52 0x20f416580a50ae6 0x39c06e89fd00d6)))))) (q (q (q (q (q (w 0x8426b80ff013a 0x1fc0c58297008a 0x2dc1d680b501ee 0x4b421c82bf01b2) (w 0x5600982e30162 0xb2c2d4853b03b1 0x15dc4fe883303e2 0x2dc00a885f0ce2)) (q (w 0x3a403f818b01b2 0xafc17180b101ee 0x22200ac0130872 0x543558089852e) (w 0x2c407b807f0316 0x14e43d9401585c6 0x82c4fe814f0626 0x1140098439002a))) (q (q (w 0x3dc03f818b0102 0x9a00ac2e30162 0x27341f4804d091a 0x102431d8653078a) (w 0xeb429e80a504d2 0x76400b806b0e62 0x142440988690846 0x1fec06888390d56)) (q (w 0x8d40f885190a2e 0x540f283890456 0x4b407480f7016a 0x4c086821b0162) (w 0xa5c04580450042 0x56171807f0316 0x154052838b0091 0x3dc08e86ab00d6)))) (q (q (q (w 0xb8c03f818b052e 0x120409880aa804f 0x27341f48391091a 0x2d436c87310866) (w 0x9c09289230a16 0x178c27b856d09be 0x199429e863b0ca6 0x19540ec82690cd2)) (q (w 0x1bcc3fd807f0316 0x21a400983ad0846 0xa5c0f2822b03e2 0xaf436c404985c6) (w 0x12407489230a16 0xb8c03f818b0042 0x204c43883fd1072 0x1b12024c44b072e))) (q (q (w 0x9ec09281f1016a 0x22442d86ab01ee 0x1fc0c580130092 0x204c1fe883905c6) (w 0x852024c3970896 0xb8c024820b04f6 0x560228015072e 0x6f40f1824f0cd5)) (q (w 0x3dc07d802f0316 0x1344438404985c6 0x1240958397009b 0x82200ac2e3002a) (w 0x1062024c02f123e 0x6f40f1804901ee 0x6ac47d802f0316 0x11417180150342))))) (q (q (q (q (w 0x80c10a824e802b 0x233c1ef4049801e 0x8a402a804502e6 0x22420483cf0306) (w 0x1ac55881cf0cbe 0x16400187e3052e 0x78c02882bf05c6 0x21c412780130872)) (q (w 0x9c134863a8113 0x13c4068812501d2 0x10e422682e300b2 0x1cc2013c013075a) (w 0x3a428482690362 0x20e4238812b025a 0x1640228015004e 0xc3f18871049e))) (q (q (w 0xeb421c844d05c6 0x82c2d188130026 0xb8c127821503e2 0x9e355805910e2) (w 0x4b402a83d11561 0x1cc4284807103da 0x78c0de80270112 0x9e17186ab00b2)) (q (w 0x21c417183a50091 0x17c28589508093 0x3dc1e0824f0db2 0x1f8c43882e3004e) (w 0x129a013c0490006 0x13d42ce840b0a82 0x1aa433b84b7096a 0x194c4a184c51126)))) (q (q (q (w 0x108c15183df018e 0x15c141895c80ab 0x21c41e0802701ee 0x15e3a980030fc6) (w 0x8ac0d9829d0415 0x226171805903c6 0x21c40448297049d 0x1ac0db408989c2)) (q (w 0x12443880d100f2 0x16417181e3037a 0x20e409383de80f3 0x11400a886900f2) (w 0x204c044885b0b06 0x5e400187e30026 0x78c0de82830e62 0x5601382e300b2))) (q (q (w 0x2974225839f0841 0x216c26a8519039e 0x14415f805905c6 0x12435581e3002a) (w 0x1b6203cc0130872 0xf7c02a86530056 0x113443886f30ff6 0x1e42015c4d70872)) (q (w 0x8540f8802b0b46 0x1f8c438824f0116 0xa0c39881790006 0x9c1718059037a) (w 0x1aac0f1801500a2 0x20e403c80130092 0xb4035802e80ab 0x11ac06883991112))))))) (q (q (q (q (q (q (w 0x540a6886900aa 0x1aac02c81e3037a 0xb8c024802700ae 0x2b3c27840158ea6) (w 0xada013c46b0732 0xac3c88049840a 0x27c398822b03e2 0xb8c0098179033a)) (q (w 0xc3f18059000e 0x12fc2ad402b8116 0x171c3508441085e 0x1a1c46480e912c2) (w 0xa427281250cfe 0x7aa02ac4230716 0xb8c092802d012a 0x15e015805910e2))) (q (q (w 0x1cc457b88e707bd 0x15c06d8509008a 0x9c41c802b00aa 0x73c42d852d09ae) (w 0x1c3b7828705c6 0x14415f844d00b2 0xc3f180130872 0x1b62013c871049e)) (q (w 0xa4096402b8636 0x112c12781ab07aa 0xb8c02882bf004e 0x16443880130872) (w 0x2042678870804f 0x54c0058a0a8053 0x1dbc3a980030fc6 0xb8c0244051802a)))) (q (q (q (w 0x10ac0394049800e 0x12402281d102e2 0x27c409842900a2 0x144c42d80590456) (w 0x9c1db80090ede 0x5240098439002a 0x21c4014820b0a72 0x1d4c17180030fc6)) (q (w 0xe72002c00500fe 0x24002883902e6 0x82c1158095000e 0x1d4c02c82e30052) (w 0x74446e85ec800b 0xb402283fd0716 0x20e40b9858509e2 0x1c00187e305c6))) (q (q (w 0xe32004c52d00b2 0x1240168045016a 0xf8400484290746 0x216c04f8095000a) (w 0xa410585130456 0x1dbc00187e305c6 0x9c1db881300b2 0x1d4c0098439002a)) (q (w 0x1a1429c4005809a 0x2643882e3075e 0x1dbc00187e30086 0x1600a8753000a) (w 0x1d4c00180430fc5 0x92013c0150ede 0xb4c3508813143a 0xafc57b852d1192))))) (q (q (q (q (w 0x82c113804510b6 0x2404881db03e2 0x70c01383af0a72 0x10e41718287000a) (w 0xc3f188710026 0x21a400a876f0ea6 0x171c4438a228007 0x1f8a002c6130c22)) (q (w 0xc3878a4301da 0x26ac15783c28013 0x135c0058529072e 0x15dc3b382f90eda) (w 0x15d43b5890f0ec6 0x15e43ac85730ee2 0xeec005876c802b 0x15cc3b880150ed2))) (q (q (w 0x1d9c4878763049a 0x562ba876b0aee 0x1db43b8800b072d 0x5426385730b2a) (w 0x15d43b187670ed6 0x1dbc17c890f0aee 0x962bb876e802b 0x15e43ac89f10e99)) (q (w 0x295411986d8804f 0x1d6436b831f04fa 0x1dbc013875b0af2 0x1dc429480150e6e) (w 0xbc41e4875e802b 0x1bf43b6801505ee 0xbdc3a640158ede 0xee42bc85950eb2)))) (q (q (q (w 0x2c3b18475002a 0x943b386fd0ede 0x1daa00ac7710eda 0x1dbc00a80278aea) (w 0xa6043876e802b 0x15e40d680390ee1 0x1d7c3b9876f05ee 0x15cc37e80150052)) (q (w 0x15cc3b740158ede 0x10e2bb87668053 0x1dbc00a810d08e6 0x1265688766808b) (w 0x1362bc8ad10eb1 0x1dbc00a85770ece 0x270c1d940518ed6 0x1aec30581f112c2))) (q (q (w 0x108c06280f11342 0x1d9c3b581210ed2 0x1dbc2bb8575065a 0x843ad8737002a) (w 0x484023804280ab 0x1cdc00a86cd0ed6 0x1d643b180550eb6 0x11417a82e105da)) (q (w 0x1563b785750ede 0x122028c57500a1 0x1542ba876b0aee 0x1d6417a8737002a) (w 0x1644022876f05da 0x15e43ac40498ede 0x1d9c026801480ab 0x1dbc1f3876303aa)))))) (q (q (q (q (q (w 0x30402a404d8ed6 0x1d8c0c780150a1e 0x7543b3842307ce 0x15e3b782910ed2) (w 0x1d6402cc01b07f5 0x1cdc02b875b0af2 0x1b343b58529009a 0xf9c3b1876d002a)) (q (w 0x1da40ea87670846 0x1dbc2ba876f0522 0x146028876e809b 0x3142a683bb0ed1) (w 0x15e42bb87590ece 0x1dac263839b002a 0x165402887370a2e 0x1db43b78049009a))) (q (q (w 0x1b640b78b0080a3 0x484023875b063e 0x15e42bb87590ece 0x14541dc87370ed6) (w 0x165402887630a36 0x543668049009a 0x1dc2022c76f008a 0x1163b780450ae6)) (q (w 0x87455480830ee5 0x1dbc00e80428093 0xcdc02a404d802a 0x14601487710ede) (w 0x1d7c02880490e29 0xd4402a4049809a 0x1cdc02280150ede 0x10c01487710092)))) (q (q (q (w 0x9e3b780270ede 0x1d9a021c01b1591 0x15d43b58351004a 0xbd417687370eb2) (w 0x1dbc026875f004e 0xa43b88045002a 0x3bc1ba40158eda 0x9e15580a8804b)) (q (w 0x6600c801f0441 0x15ac21382370965 0xa62ac8448803f 0x18242da80df0471) (w 0x17c40b5848f0912 0x11644882a1090e 0x20a024c7bb0331 0x114c026c5ab06c6))) (q (q (w 0x64145804480a3 0x9e4488acb004e 0x1eaa01ac0350589 0xc7c38b40458012) (w 0x1542b9873280ab 0x15639885790e62 0x15e17a81ef0459 0x1e2c039c00b0f1d)) (q (w 0x1e625285210aea 0x74a03fc8a90f29 0xb1c1c14089869a 0x224c35488c914a6) (w 0xa9c2d086b70d7a 0x124404487770b36 0x1484294879500a2 0x162c3c786d1094a))))) (q (q (q (q (w 0x1dd428d873903f6 0x14543c584d700fe 0x1462ca8a730efe 0x177c30c868d0a01) (w 0x135c2c5859b054e 0x24404486d88123 0x129429084230f2a 0x14543c5851b0e72)) (q (w 0x29cc02887870b2a 0x1fc3ba877f0b2a 0x2844183802280a3 0x124444288d91132) (w 0x18d43db83728113 0x1fe41d885690552 0x22430c866110ee 0x8a048c5290846))) (q (q (w 0x132011c5a10b32 0x14843c3878b0122 0x1fbc3ca832d0aea 0x1e3c3bf877b0da2) (w 0xbdc37f807f0eea 0x13602882f50e72 0x13602685110f29 0x14ec27588c10ac5)) (q (w 0x562028c35f0b52 0xecc1da80690efa 0xa0410986a3079a 0xa0c03681090062) (w 0x1a7438b88911126 0x14a42ab80870662 0x1e2c2b9878f167e 0x1dfc48787390aea)))) (q (q (q (w 0xb9c3ba88b9094a 0x148400e86ff0b2a 0x16ac04285a70a76 0xaec02687790f2a) (w 0x1a602687790ae6 0x14a418c80510db1 0x1dd4034878f167e 0x165448782e70e72)) (q (w 0x1e2c25287950efe 0x148400e86ff0aea 0x4b2034c04d0ef2 0xc41e686a300b6) (w 0xcc438b82830212 0x15cc3ca877f010e 0x148400e86ff094a 0x1de4562804d0ef2))) (q (q (w 0x2a3a02dc4a5009a 0x16a03fc7950976 0x1a42c8807f0102 0x1360268779094a) (w 0x13425280730a41 0x10bc1f983a680b7 0x1c5a034c423071e 0xfb4198878308b6)) (q (w 0x4541af814d0582 0x1ce3ca836b0b56 0x126423181a10e2d 0x1cc3c38069090a) (w 0x13429084a50f1e 0x16e2b982bb00b6 0x1e40d680390f29 0x129402d877905ee)))))))) (q (q (q (q (q (q (q (w 0xe5c01cc78b009a 0x1a6087877880b7 0x1a2039c8a90ee9 0xa9c3bb407f8a22) (w 0x20619e834d0586 0x1dda043c8a900d1 0x16ac19e834d0592 0x3c403483b303e2)) (q (w 0x1e3c29484910b1a 0x1e143c587ef14e6 0x16aa048c5750eea 0x3c403480818102) (w 0x2b4a04ec7750b1a 0x187c04e40a98922 0x2441d588770cd2 0x108c03f80870eea))) (q (q (w 0x11a422e87850f0e 0xf1a03fc0790efe 0x12cc3438641026e 0x108c2178485092e) (w 0x15b401a4087871e 0xf1c0ae81690822 0x17844438441022e 0x197432c89610b92)) (q (w 0x1c5c0d380870ca6 0x29f406180b9017e 0x108c3bd86d10096 0xd61c7858d01e2) (w 0x1e1c078858d0101 0x206034807f0522 0x30c05c84970709 0x25ec217848b02ba)))) (q (q (q (w 0xe3c211888511b2 0x21c30c8080810f 0x1b442ba878b0fde 0x1dfc0ea87850f1e) (w 0x1fc148878707ce 0x13ca039c06900e6 0x1e2c29481f1031a 0x12942ca82cf11da)) (q (w 0x1e3c17083530aea 0x1fe039804d00d2 0x15d43c580870949 0x1e3c3688ad70cc2) (w 0x1fc3ba8073009a 0xd630c80348103 0x1e426380870e72 0x1e3c3688595094a))) (q (q (w 0x1e2c03f8775009a 0x1cc03480810aea 0x2c04380348103 0xbd439c87ef0da2) (w 0x1dd42ba878b0102 0x134034878f00fe 0xc0a01ac52100e6 0x1e2c1d5838f0a52)) (q (w 0x10242ba84a50776 0x6bc05082c1090a 0x15dc3c285ab0106 0x1cc02680690f1e) (w 0x13403c80350f0e 0x1e43bf403580e6 0x1bfc01c805b08ea 0x10ba01ac575006a))))) (q (q (q (q (w 0x299c00f4039803e 0xf1c31e888511b2 0x7e025838f14ee 0x221446c8a670071) (w 0xd43ca4039871e 0x13624885a0806b 0x9d202dc1450029 0x462034c82907fe)) (q (w 0x104a034c069083e 0x1aaa039c0f1018a 0x15e401a40798ba6 0x20622d806880ff) (w 0x20e07887b70bed 0x2462ad825f0aa9 0x2aca04ec5730e1d 0x128c24740ab850a))) (q (q (w 0x6600c804e8163 0x268205bc4bd0f09 0x185430f86070032 0x7ec2b181cd0d26) (w 0x2e617581888033 0x2b609580ad0259 0x26ba060c3ed1051 0x1cfa006c59f001a)) (q (w 0x52009c7990026 0x94400a40c3832e 0x99413385f081a3 0x36e11d801481b3) (w 0x3762b9833710d5 0x374397805710d9 0x15c2bc878e80af 0x23c2bc8b2280af)))) (q (q (q (w 0x5202bc0570fc2 0xd1c137408f83be 0x39e265801481bb 0x52076c2990029) (w 0xa5c00a40ef83c2 0x3ee0ee801481ef 0x5207fc1e30029 0x94c00a410184b2)) (q (w 0x45629a8014821f 0x52037c06f0029 0x1dc00a407580ea 0x45e12b801480ef) (w 0x5208cc243047d 0x8f400a411d852a 0x1c603880148243 0x52035c06b0029))) (q (q (w 0x233400a406d80da 0xee01d8014824b 0x52093c9370029 0x2f400a412b8b6e) (w 0x47e08f8014817b 0x52096c6b50029 0x2ac400a4131950a 0x5161258014826f)) (q (w 0x520a3c9410029 0xc400a414d93d2 0xce01980148063 0x520a7c2430e99) (w 0x105400a41538a1a 0x5a6166801482bb 0x520b5c4250029 0x13b400a416f8462)))))) (q (q (q (q (q (w 0x5ce2ec801482e3 0x520bcc9290029 0xfac00a4183887a 0x6261fc8014830b) (w 0x520bac1750029 0x42400a418b8b46 0x1e603c80148213 0x1b6200ac0b90029)) (q (w 0x25408b40b9864a 0x734023418f811e 0xde0628a35006e 0x1152023c42300b1) (w 0x79c1cb83bf097e 0xe3c1d683c30846 0x1a1c320867f12c2 0x7441d405980fa))) (q (q (w 0xc7c03f407d8e22 0x1eb4023807e8323 0x65e38886f7108e 0x712034c45900d1) (w 0x1eec55f844102da 0x14242e6816a82db 0x1d0c01a41998062 0x1544f2871a8357)) (q (w 0x15e42b981aa80ab 0x37c244405580aa 0xcec311849c81bf 0x1a62cf80688357) (w 0x9a02ac0550e61 0x7cc2f881bb04c2 0x734150889109b6 0x72c2988ad2804f)))) (q (q (q (w 0x520d8c89911b2 0x46405e4015835a 0x844107830b0352 0x2f61a38b0102a2) (w 0x155c12d825d0be1 0x69c02a40d981b2 0x15cc00688728233 0x1652006c1110f2a)) (q (w 0x103c02a4111898e 0x6ce0188054834f 0x2b2a006c00d10e1 0x7dc19f85f11186) (w 0x2b408541b78512 0x68402a40ad80be 0x30e17b80c28217 0x5ca071c0e300a9))) (q (q (w 0x2c3e8417381fe 0x139a0ddc32b0fc2 0x183c44386bd0152 0x9a054c5290c22) (w 0x12b433f86890c0e 0x8418381d70046 0x268405d84910a52 0x342011c1cd0152)) (q (w 0x32013c18901fe 0x16ac00640bb8b52 0x2060a5808081ff 0x9da0a5c0350f21) (w 0x11643fa41bd89ae 0x6860d08198837f 0x3420e2c8b90019 0x346092811d12d6))))) (q (q (q (q (w 0x152092c4a100a9 0x20402a41cb8662 0x74e19186d8839f 0x76622d842b0fe9) (w 0xada0edc3f508cd 0x86c16d826302d2 0x6a41be41dd8006 0x77416d815101da)) (q (w 0x6a60b1805482a3 0xadc0b483af09f1 0xab4504886f05b6 0x5460a8800d0fc6) (w 0x1f8c36c80dd0179 0x86c16d8331064a 0x32001c0550006 0x35c00140bd86ba))) (q (q (w 0xab4504886f02a2 0x35e08480548007 0x4840bc82170381 0x13340c7802e81bb) (w 0x8340ba83110286 0x3c2c1812100f2 0x3e07d857f000e 0x2e203cc0150019)) (q (w 0x21bc1118055001e 0x35a007c57f01f6 0x35e3f1800d0662 0x3ee15b816901ce) (w 0x108c2d880cb0861 0x232442282c714a6 0xb7435e80f90b8e 0x2c248804d1026)))) (q (q (q (w 0x29c37987fb021a 0xc643f180791072 0x3ec36c859b064a 0x3bc0b487530b0a) (w 0xadc42d8b470386 0x21a4156859f0b06 0x23a007c00f040a 0x3740ba811d099a)) (q (w 0xcc419287e30db2 0x88c2c1805510de 0xc00781690d56 0x1e62bf886f0316) (w 0x5407381550099 0x1af4316800d0fc6 0x1d4c34488c90c0e 0x2d1c0e180ef0aa2))) (q (q (w 0x33c2c182b70cde 0x21a400187ab00f2 0x20e42bf886f001e 0xc64437400f8b0a) (w 0x1f8c36c857f002b 0x21203cc00f05d6 0x23c08b8095812a 0x43a047c121028e)) (q (w 0x2561858117012a 0x21403580d70d55 0x4a400840a7801a 0x46035806f0d56) (w 0x50c35580750fe9 0xc34008802f0282 0xab404784a5014e 0xbac006809501b6))))))) (w 0x11801e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14942159955973048942596),(1,1116993325049782316),(2,11400574281843300925460),(4,16644497448),(5,4612194980717128228937),(6,254),(7,1116993874805596204),(8,614089593008803404741421932588),(9,7084238822330750910504),(10,138555108630587),(12,2231320102577810059113947012988934),(13,103064136238452171058913286),(14,5704785945),(15,20771236185315939186819436293623324678),(16,974901),(17,2329486768543921875817163127785829535150597039000570085380),(18,869299194036543639),(19,6272654180269088088108),(20,8117553799512282546328),(21,12482682925),(23,11678236816),(24,102815277228076),(25,66497819985333225721593900),(26,16711581748),(27,255046176606004387959802241049),(28,69288544831580892699687180014222254086),(29,842273746169495596),(30,102815142985872),(31,131403519107230),(33,309514329482587028516182892550),(34,16643440680),(35,250090185208498719257721511942),(36,31240779576294896357594730546780128741950580981766),(38,14020088513050138386517),(39,3457018417210540125459527992799029747859374084),(40,5172477491400542749074334887051305),(42,1277980),(43,16711491696),(44,5050775599488936039954175373156388),(45,869295895434493996),(48,905319193217540233),(50,623988277804180849720545509429),(51,900812294652502148),(52,139103052759068),(54,86321394720812),(56,86321126219820),(57,292180146544188137805409624072),(59,112710479093804),(60,1116994974317223980),(61,105565666148406),(62,1135023664531472449),(63,2039860),(64,121506571976800),(65,3813588059175344966522127390773645502092320774),(66,140200551866512),(67,8458074323888448950130793806766086),(68,69288544848914773775552537743010766854),(70,46524927122264234894378948426043916294),(71,77077728705908047923666988),(72,1657386792527724591),(74,9408902429919677808684),(78,16979787800),(80,120960775757920),(84,93394131760210820874280996),(85,13577312605488040747049),(86,534854781291855228594036088977),(87,7822230220408129495172),(88,484580867889603058776549132739694320287750),(89,990909026748538976),(91,14227767348),(92,12483272733),(93,1949886),(94,12819325111),(96,1135028616763678844),(97,1121502422637944876),(100,3726656680787848871941),(104,477901076893251419556918919212),(107,74960485208088566123438124),(108,111232612894837719207157807),(109,102816082649132),(111,2048686794073968760013257003106310),(112,17114054800),(113,117110136283164),(114,1261042532360593428),(117,1022563257273840240219490779155),(118,106114751537196),(119,99517145063468),(123,97318121644076),(126,9297888682611179692156),(127,190),(128,1062946280089681964),(130,968378385838825631),(131,16644481108),(132,9408681737044121247788),(133,88520954478620),(136,1121515066820468838),(138,139104127393836),(140,106113677393948),(142,106114751733804),(143,106114751643692),(146,121510733455388),(147,102816619552812),(149,8117274541696272703532),(150,65893984305373307787018284),(151,94906986324346615494041650),(152,76169337240729098476552236),(153,118757994004561),(155,8560118005451132543020),(157,120960977199261),(162,4219248810406530738278445800792108),(163,104466155331628),(165,1474612),(166,107600891965304851556745260),(167,138551350435885),(169,69218235003763677660749868),(171,2292162375397847256624197068423197),(173,16040419431),(174,463042168869555217831149330476),(176,869299193969549478),(178,11437512780695071825939),(179,8458014897930269614547881758629894),(180,1116992224464355372),(181,614084756383093163098780090412),(182,17678415029056564073721015143826688494899240676823771308490758),(183,8117409651884519751724),(184,1139547061073166380),(185,6899870506420291018796),(186,119859318120492),(187,1044953324540182630),(189,130307430383661),(190,1121512868333387829),(191,15089873537195483340806),(193,614076597166927524316241395756),(194,869299193835233324),(195,106390084321065884673318929),(196,97318121750572),(198,32644797613785568709779494),(200,16711131195),(202,88521357631584),(203,5111783778944031715052418071437385),(204,74961518225760542820343852),(205,106113677910112),(208,74961518225758893283999788),(210,88521223315552),(211,121510329843740),(212,990879888884989980),(213,2150158270166174264545839937847324),(214,106113677860960),(215,106113677795424),(216,15385147562958698946601),(217,102815276302364),(218,10920927384338228887560),(219,34155880939180379420876841),(220,37782510923167361879220249),(221,60453375093461248471900213),(222,32644797613784468862607430),(223,1139547059999309920),(226,63),(228,138551351525429),(229,10470006849),(231,121504357154844),(233,12483272749),(234,136903762026592),(235,1711436585059000412),(236,136354274189408),(237,9298226487771967160417),(254,6287802012729674287392267459231748),(256,10847144907794660253730),(258,1116992224263086229),(268,136902083248192),(279,106114751733918),(294,13423403111),(310,138551351500853),(311,7010605022307299950695),(312,12148080680),(313,302088503152099492075334344726),(319,136354810798145),(321,95668317429913),(326,3991987215282628138867223436965723551951798276),(328,136903762042976),(329,32644797613785568709779478),(338,15385147566806989971476),(352,118761215754336),(355,107599010140682712871411717),(366,15790975939177983213604),(382,15385039471619370197028),(406,136903627710566),(416,6267479993880358082788650075193350),(417,11437512782895235981337),(418,19345137664821423367127046),(423,1135006073418686504),(424,309519165702428380784952156185),(433,972888033383817312),(435,106115422937258),(436,842268798367260816),(441,37783433354953238615048212),(447,195720318328899),(448,179227241136199),(451,12483272757),(459,136903761535072),(473,127556637737062),(474,118210990497894),(475,14362935495),(476,136904835670118),(477,136903627685984),(485,1482864),(494,75263307021876616808693862),(499,136903761928288),(512,31132127499067311750717476),(513,869295895434625168),(514,9298077851939752878204),(523,128106594902118),(526,114912455172192),(527,139103053652064),(528,114912656490593),(533,121509793472608),(538,12544240887016878350356),(539,121510599204960),(546,12544348967910376710169),(551,118210990096486),(552,6899798442230055862412),(553,119311441666144),(557,121510732996704),(559,16040583271),(561,120960775880800),(562,120960239009888),(566,9150562459341049495649),(567,9150562458240732561505),(572,1117009266021408789),(574,163424709612943488351884935172),(575,51675685662887813990250139063127580692),(579,1396146124611698710),(585,1121524414817165481),(589,1841997538375368710),(594,1015860),(595,262470491963644309505084358662),(596,51509978324425546537373823031492870148),(597,767547911855336759653988171780),(598,262470491963644302907209203716),(606,14228562004),(608,93393098625440303915671572),(611,136904835407974),(614,138554371768539),(617,1121506820483260512),(622,5679233164390217935802705354293254),(638,131404995551334),(639,1121514518205349990),(647,1121505171148709990),(658,139104865722396),(673,1648378493627318318),(675,1135028610454421532),(678,34155954888303855178162196),(689,13208364209366676987945),(707,15302303844),(730,14499438098204019703812),(734,15089733908562725355524),(739,3514709),(746,309521886228262389717431394345),(749,1531270607113986067),(750,11363649259700249575429),(752,3481929),(759,3514649),(760,1396149973036736550),(764,3481969),(771,3547433),(778,3547445),(779,623990696393527666154492207129),(781,2072676),(784,3383611),(793,13577952160616398290992),(800,3514697),(801,3514711),(807,9335038892430503157900),(808,8560081976655523119113),(811,1531291499445788740),(828,3514721),(837,855785096552374425),(840,1396149973036736534),(843,62870636594534725597626501),(850,864780198695960640),(853,136350314676356),(855,1134996176338190460),(876,1523770),(884,140200283398314),(899,302086991478316143573624832025),(901,16980254925),(902,12482682909),(913,138551350435869),(929,138551351279669),(989,2150175607069896720337866078683142),(1002,119860459208768),(1013,15385071001764564074516),(1018,16644784332),(1042,136902084083837),(1044,138553096503420),(1062,7896062250293575213208),(1082,13208377720165357772847),(1091,3481957),(1096,3383607),(1097,3383655),(1100,3416445),(1108,17114341559),(1111,100065961246871),(1123,101716973527080),(1124,3449189),(1125,101716168220736),(1130,1531271707766587412),(1131,17114341563),(1132,3416421),(1143,1139532214243139642),(1144,1387138925356941332),(1153,12550619199),(1159,136902687924377),(1168,140200283332778),(1189,1477220814650114065),(1200,3383639),(1206,11437512782895236112425),(1220,13134568225872584286281),(1230,11437373172956055093273),(1231,101167350997015),(1232,11363649243207575085076),(1259,106113610014769),(1261,11437445230550093045801),(1267,140203706032315),(1274,104466155282579),(1275,968378385838825619),(1282,13208400242012121243686),(1292,10330613552982870097937),(1297,107606942218116409841975316),(1307,153933305774087),(1310,3726625146244608368665),(1311,1531277205727518740),(1312,1603343596932341796),(1314,16644579382),(1330,105565196886075),(1353,119860459159610),(1357,32644723813301223768604740),(1359,250093207596888775321025060889),(1363,869295894494970001),(1372,13134568225872584024105),(1384,3726625148993387438105),(1386,114861087508179586625798212),(1389,107599010140683813456879657),(1404,139104060285085),(1405,842274297670394025),(1443,138555109965933),(1447,16913178748),(1448,1745020),(1450,15385071002865149321257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2376024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x121424c81a100a9 0xe2c01686aa80d7 0x236444c8ad501ae 0x1ae248806a80df) (w 0x1d618481590395 0x1a7c006863310d1 0x1f8c03a806b00de 0x3c175858310b6)) (q (w 0xab410284a504fa 0xa7c04d8b47013e 0x25406d80110202 0xbbc03c808f0afe) (w 0x160c00782eb001a 0x1f8a008c00f056a 0x5600782eb002a 0x14414181db0331))) (q (q (w 0x15443484cd0512 0x231c00187ab0662 0x10a42c1885b0fc6 0x1b6443780110a46) (w 0x3c175800d002a 0x72c0ec81a08007 0x21bc00a86d90fc6 0x15fc001800f05d6)) (q (w 0x279c0064003820e 0x4646b800c801f 0xd200ac11515f1 0xd641c857902fa) (w 0x169c006405186d6 0x1be06d892080d7 0x1bc1418697005d 0xdb4204827d001a)))) (q (q (q (w 0x1d6038817f0992 0x57203cc06f0019 0x27d41ac835b0506 0x25619a886e811f) (w 0x3204dc3350295 0x94168409f9152 0x1f2012c2d702c2 0xb203ec32b169e)) (q (w 0x29e1f6814507e2 0x1ba41ae8053080a 0x1c4006803b0066 0xc407e808f0d5e) (w 0x10ec1c0403380aa 0x1a441df84c30c72 0x186431e867500ea 0xe3c17e840d0c56))) (q (q (w 0x6dc20083dd102a 0x54c016885d0386 0x14c41483ed07e2 0x11440ac802f027e) (w 0x42414186af00e2 0x204006886f00de 0x3f437b84850a8e 0x1eb415080550062)) (q (w 0xdac0e4807d0066 0x21ac14483270652 0xb6156834f0656 0x5bc09c8079005d) (w 0xc407e802d0256 0xca402a807d064e 0xb6195836b0392 0xbc0b18053014d))))) (q (q (q (q (w 0x1bc18581310506 0x1014006813900ee 0xc407e833d1206 0x29409f80c08067) (w 0x4ac0ce80f702b2 0xc407e806d00be 0x1bc1b4830c8077 0xec029c00d010a)) (q (w 0x72403e8033005a 0x154195832706d6 0xc9c029402d8652 0x382019c32900aa) (w 0x23bc00a8a930276 0xca402a8033064e 0x56006802d0626 0x674018857302d5))) (q (q (w 0xb400a86d90212 0xc9c189832900aa 0x12c42b987f48063 0x674036864f0062) (w 0x15401680150db2 0x3419383130652 0x14400e809c802b 0x5601680150afa)) (q (w 0x5a2001c5790005 0x2b4401b402d8af2 0xce03287428063 0x11fa01bc02100e5) (w 0x28dc046403b803a 0x14e2b5828c80a3 0x20a027c1cd009d 0xd4c006405f8b1a)))) (q (q (q (w 0x1be1a6800c80cb 0x32039c3550019 0xd84006407586ae 0x1f609e8054801b) (w 0x152040c13900a9 0x12bc02a4083827e 0x1de03b8054810b 0x152046c0d300a9)) (q (w 0x67c02a408f819a 0x3060ce8054814f 0x152065c1a300a9 0x1c402a40cd81aa) (w 0x1b6036805480e3 0x152067c19300a9 0x10ac02a40d388b6 0x35e0d2805481ab))) (q (q (w 0x15206dc19500a9 0x56402a40dd82be 0xf606b803c80ab 0x118c05080db005d) (w 0x1ac22f80fe8143 0xb9405e884c81b7 0x1b6c21c80430f32 0x38638285790ef2)) (q (w 0x292073c0d30905 0x5cc01780d7083a 0x5d4352805d00e2 0x20403e80830312) (w 0x35401e80dc80bb 0xc44073812d00ee 0x15cc0a7405d80ba 0x1de2038c5790ef2)))))) (q (q (q (q (q (w 0x1f62b985790e46 0x1c403e805d0391 0x1762b985790ef2 0x135c0fe887509b9) (w 0x39406c834480e3 0x1a7c2f48619063e 0x14a41528675030e 0x13fa03ec0c50922)) (q (w 0x1c403e869101d2 0x1a342f48675030e 0xa9406487d90c32 0x1c140628043063e) (w 0x17424887cd0db6 0x1f742b987e50a52 0x1de415087e10aea 0x1a92021c90f0af2))) (q (q (w 0x27dc082802f026e 0x2f457d81470fb2 0x243c0e4814f01c2 0x1f94021879905ca) (w 0x1de428d805d0ae6 0x124c2ca40438af2 0x1c6172805d8522 0x2c03ec5730fc9)) (q (w 0x15d43ee87e100e2 0x143a038c0430fa2 0x1c43ec83b70a9a 0x15e43bc87e1018a) (w 0x15d43ee80430fa2 0xa4c4cf818c80e3 0x1f417285290a1e 0x1c140098439076e)))) (q (q (q (w 0x86c3f0879900e2 0x10c3e885750fba 0x7fc20880de8027 0x6340de80f301ea) (w 0x44402c83ad0526 0x1f940058529072e 0x1f6402387050ae6 0x1de43f087cd0db6)) (q (w 0x1f442ba87dd0af2 0x165202cc0130086 0x15cc3f2800b0522 0x10c3e887e1098e) (w 0x36c02c85750fba 0x16d40f8816480b3 0x131c1c086350766 0xeea038c3ab1312))) (q (q (w 0x11f2041c00b049a 0x8041c084871296 0x406c86390bfa 0x171c35085db0b7a) (w 0x634388c90c82 0x112416088af0079 0x19642f083bf0812 0x840008a2300e2)) (q (w 0x2c02382b90436 0x71c15085dd066e 0xe3c294800511e2 0x1862000c083018a) (w 0x14a40e480010fd6 0x1f642b985930fca 0x232c38280c5008e 0x1f441c7801300b2))))) (q (q (q (q (w 0x1b6c2ba87dd0086 0x15e43bc87e10f9a 0x1de42cf826c8003 0x4342bc800105f6) (w 0xa8403d87b0800b 0x4e2bc87790546 0x221c55c83b90b29 0x1400982b10c22)) (q (w 0x7343f0835107ce 0x1cfc56887d1018a 0x1f42bc87790002 0x1f84294807c800b) (w 0x34c3ea4005800a 0xcdc085803301aa 0x15cc2bc87790fca 0x13a009c0050e0a))) (q (q (w 0x1b6c3cc82a10bba 0x2f413740338ef2 0xa2c3dd843e807b 0x15ac2ad80910fb2) (w 0x290420483ab076a 0x17e41ee83d909ce 0x1afc1c583931192 0x1b6c02685d50d7a)) (q (w 0x1c1423a80210f9a 0xb743218529000a 0x1de40e680130922 0x1f84000873f0af2) (w 0x12dc24d40438772 0x150c145843f0d36 0x15542ad80910fb2 0xf6420483ab076a)))) (q (q (q (w 0x11d401086db07ba 0xb7432180050e0a 0x159c1dc80130922 0x139c46486a10b2e) (w 0x73429480430aca 0x439f85790ef2 0x6ec03e40438fc2 0x13e00985790ef2)) (q (w 0xa2c0bb816d0fb1 0x6d41128a4103e2 0x181c46485f901b2 0x1b0c35e86bf1122) (w 0x2684011842d0d6e 0xef401087cd0db6 0x19e432180a90a52 0xe540e6849105ba))) (q (q (w 0x1a2c03040238726 0x1e641738127017a 0xe2c02180410046 0xee4000873f0fc2) (w 0x1f945328013029e 0x1438285730392 0x8e2bc8779009e 0x171c01186570ba9)) (q (w 0x15cc3f2849105ba 0x15e43bc81cd0fc2 0x4e00980010e7e 0xb9c03e803d1049) (w 0x224430a86070066 0x1cfc2bc867f0d12 0x1c1402783bd0002 0x1f2002c013000a))))))) (q (q (q (q (q (q (w 0x1f84009800515b6 0x439f85790ef2 0x42ba87dc8003 0x18c21040018432) (w 0x6a2002c3d907a6 0x1b406e401380da 0xce00087e28047 0xf617980a706f9)) (q (w 0x21ba020c31d0295 0x1cc017404383a6 0x4641be404f80ea 0x2dc1c78a9a80b3) (w 0x1862af85610042 0x18e05382df00b5 0xba038c0650175 0x204186407b80da))) (q (q (w 0xa6c027400d801a 0x2060d78aa680fb 0xdf4041c0ed009d 0x32c08f84028123) (w 0x9202dc05b019e 0x1dc0d4402580ca 0x32c1bc4077810a 0x1e4006811f005e)) (q (w 0xc7400886d8810b 0x2de02780fe8153 0x1e0038241004d 0x9e24188af089d) (w 0x2f62c380150f15 0x2f605e80110fb9 0x21742c3831f0f15 0x69c23140c98c36)))) (q (q (q (w 0x3243e040d383aa 0x20c1bb40bd817a 0x20e05382f706fa 0xdda02dc2e100b5) (w 0x2da064c11900de 0xbd426940b786c6 0x600a800081ab 0x600080150fc5)) (q (w 0xc2bc832f0fc5 0x6aa000c0010296 0x75c1c985990b36 0x226446c8ad50b42) (w 0x1e403d81a881af 0x34017407b801a 0x540a5400d80f2 0x1e60e78462805f))) (q (q (w 0xcc00080150949 0x562c280348003 0x743878579005d 0xcc01780150066) (w 0x27438840018002 0x760e88156802b 0xe1a017c41f037d 0xd600080338022)) (q (w 0x52c000808310de 0x440c886d8813b 0x404e87110e1e 0x15e4001870e813b) (w 0x20c03187aa8007 0x276001809c80c7 0x52a05bc453016d 0x25b402840d9806a))))) (q (q (q (q (w 0x22442f780f10686 0xcb43058613108e 0x185c06288151342 0x1d54437883b0062) (w 0x8400886d901b2 0x41b580bd0296 0x4cc1e34051813a 0x12c1c780870c7a)) (q (w 0x1bcc086881308f6 0x1bc042404b908a 0x136c321805e810b 0x2674383861d0076) (w 0x71421180f104e6 0xee37987fb077a 0x211401d804b10d1 0x1d4c0008119017a))) (q (q (w 0x1024242801e8077 0x12a200fc2c108c6 0x29430c8067002e 0x121421b80610072) (w 0x5e0458529021a 0xacc0a484cd0201 0x5c0d48023011a 0x13c08f806d00b2)) (q (w 0x46405e833d00ea 0x3fc0008085097a 0x1fec08c8813003e 0x21436c82a70de6) (w 0x21bc04e8001097a 0x1442bc8753017a 0x166c01d80b710d2 0x21bc04286d9054e)))) (q (q (q (w 0x40288579097a 0xcc0a54017813a 0x21bc02d87ac803f 0x15e401287aa8067) (w 0x400b803301b2 0x408c80d2802f 0x408c80b28073 0x2440c1403b834e)) (q (w 0x161401c803b05fe 0x5c04f80010232 0x32401540178002 0x404d801505ee) (w 0x5a00ac14b002e 0x1e201cc14b066a 0x1d5430b881507ce 0x408c80150072))) (q (q (w 0x5c0a580950296 0x15e40088042802b 0x5600b8001002a 0x254000811901a6) (w 0x542c280170296 0x5e19b814a802b 0x438880c30e19 0x108c1a04039802a)) (q (w 0x205436c832d108e 0xe40188ad10022 0x1d5400080bd1342 0xe600a80c70dee) (w 0x20ec01c809f0f59 0x52c00a8001002e 0x15e400a814b0666 0x400880b8802f)))))) (q (q (q (q (q (w 0x5400b886f0073 0xee054814a802f 0x5200bc577002d 0x5600b886f0072) (w 0x1b40d481230141 0x13c039811f06fa 0x1dda00bc11900ea 0xbcc05640398e1a)) (q (w 0x52a021c1af072e 0x1bc36c82e9063e 0x54000804f0102 0x66c01f404b81fe) (w 0x65a01fc37706ea 0x20ec032804f0086 0x17406a88150aee 0x65a021c86f05ea))) (q (q (w 0xbd408e837b035a 0xdda028c0d5102a 0x16643782f50232 0x14402c801d00fd) (w 0x20542bb883b00ae 0xbd402e884701aa 0x2f404f804310de 0x56000804b002a)) (q (w 0x15cc17f831b002d 0x1b64034857f0296 0xbac020401780de 0x5400b806f0db2) (w 0x15cc17f40178002 0x5e00a80170afe 0x76232870b02f5 0x3fa01cc3210071)))) (q (q (q (w 0x5e000809f002e 0x6a2017c2f5005d 0x1b62011c023015e 0x25c00380230082) (w 0x1cc1b8802f08ca 0x3fc0378075009e 0x5c17982e90afa 0x1b62003c0150002)) (q (w 0x5400380690642 0x169200bc00100de 0x1c1b88017003a 0x1e07f8001002a) (w 0x3b200bc06908c9 0xdf405180170072 0x1bc02781af000e 0x2ea00bc001002a))) (q (q (w 0x15fc00b401d807e 0x1c00a8001003a 0x14ec05583ca800f 0x1ec060800c802b) (w 0x5e09287f4801b 0x34066808f0d55 0xf2006c1b30a4a 0x29c179837700fa)) (q (w 0x8e19c886e803b 0x52c022847911e1 0x52c008802a805f 0xe62bf802b8002) (w 0xdd41be80cb009d 0x13c0678376807b 0xf414d822f007f 0xac000827105d2))))) (q (q (q (q (w 0x1042bc80228083 0x1292011c0390056 0x1060158039855a 0x1a7c00a800f03a5) (w 0x425e84910362 0x10405e80230056 0x3e0158585000e 0x56041801d0ea5)) (q (w 0x21bc08e82f50079 0x194401b401d8eaa 0x140e183ab09fa 0x2354260838b005e) (w 0x9c422846d0036 0x14942d2811502e2 0x1c3c41c80450de6 0x105c004814b08f2))) (q (q (w 0x162b9806b0ea6 0x14942d2802902e1 0x204c2378047108a 0x1d4c387811d000a) (w 0x1bcc02280091072 0x7400a80db0ae6 0x52c0078007017a 0x153c5aa40058002)) (q (w 0xcf44ed84010c32 0xa840e6853b0176 0x640b3868c8013 0x20e443480090ac6) (w 0x20c03187fb0de6 0x400380bd021a 0x4d40754009801e 0x7d425384ad00a6)))) (q (q (q (w 0x286451f8a4103f2 0x17bc2e38887140a 0x182c30986111126 0xd9c36c82a30562) (w 0xe541c9853b02b6 0x21a43d58a3d00e2 0x1c3c23c803115a2 0x15cc3fd86f31072)) (q (w 0x8400080070012 0x122004c0bd039a 0x108c4b684351482 0x22444b085c7110e) (w 0x182c3098611108a 0x2d408d89a1089e 0x22c036803d0352 0x3fc03a804f023e))) (q (q (w 0x1fec05381cd0042 0x3436c80630de6 0x14941de808310d2 0x275c10f400d8106) (w 0xeac1d981f10be2 0x1864300863d077e 0x147c2068167071e 0x20e4434800d1026)) (q (w 0x29c03187fb0de6 0x86c00780070106 0x400480bd039a 0x286451f80b08013) (w 0x221c36c896d0686 0x4444885ef0b8e 0x268430586130c22 0x1bcc3fd81cd0042)))))))) (q (q (q (q (w 0x21a4522870f0296 0x15cc0a5883908f2 0x400380bd0012 0xcb442340098296) (w 0x2b440188a9f102a 0x20ec01980830e22 0x52c002800910de 0x3c0008007017a)) (q (w 0x3b401f811e800b 0xec0024009807a 0x342002cb510002 0x1bc02780930132) (w 0x474174818506fa 0xe4002400d81de 0x460a58035000b 0x5646c837f01ad))) (q (q (w 0xe00780030021 0x3c008800d04e1 0xdc4009400d8002 0xf2c0084013809e) (w 0x53409780548033 0x12a41b9855f016a 0x188446482c70956 0x5435b86bd0c32)) (q (w 0x166c2948491009a 0x1dc00b4015854e 0x5441c80e30026 0xdbc1b8808b00da) (w 0xab41b5833d009e 0x21436c80090ff6 0x3fc2bc80250f56 0x4001800d0032)))) (q (q (q (w 0x1c00780050022 0x56c2274009817a 0x1b64037830b0176 0x17a408980e9064a) (w 0x6e40448813108a 0x1bcc3fd80bf0016 0x41c0c085290af2 0x442bc800d0002)) (q (w 0x240028019017a 0x44a005c0070006 0x161441c80890bd2 0x15e437987fb016a) (w 0xb5c16880e90a52 0x1114422401380ca 0xb416e81030b8e 0x161415b88390386))) (q (q (w 0x19416b82d10026 0x12540c0800b0f56 0x1c05e80190012 0x3c0088579000a) (w 0x600680030002 0x15d400040038b06 0x1e2bd8000800b 0x21ba000c27f0001)) (w 0x21ba001c003003e 0x1c00187e30002 0xa 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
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
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h52 h58 h63 h64 h111 h117 h120 h122 h123 h125 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2376024 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4100,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z940,(R u37 (R u7 Z1974 7) 37),Z3509⟩,⟨(R u71 Z321 71),Z1189,(R u101 Z2311 101),Z3776⟩,⟨Z531,Z1445,(R (R Z2641 u113 113) u123 123),Z3943⟩,⟨Z771,(R u37 (R u1 Z1672 1) 37),(R u122 (R u121 Z2980 121) 122),Z4023⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4124 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z994 u28 28) u52 52),(R Z2061 u120 120),Z3589⟩,⟨(R u71 Z369 71),(R u57 Z1239 57),Z2362,Z3828⟩,⟨Z586,(R u30 Z1508 30),Z2722,Z3969⟩,⟨Z797,Z1758,(R (R Z3179 u58 58) u64 64),Z4042⟩⟩,⟨⟨⟨Z141,Z4142,Z141,Z141⟩,(R (R Z1075 u69 69) u117 117),(R Z2193 u44 44),Z3656⟩,⟨Z454,(R Z1363 u28 28),Z2439,Z3878⟩,⟨Z637,Z1564,Z2813,Z3986⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1840 u44 44),Z3331,Z4059⟩⟩,⟨⟨⟨Z185,(R Z4158 u120 120),Z185,Z185⟩,(R u7 Z1143 7),Z2259,Z3718⟩,⟨Z484,Z1427,Z2541,Z3914⟩,⟨(R Z703 u94 94),Z1595,(R u57 Z2921 57),Z4004⟩,⟨Z901,(R u101 Z1891 101),Z3408,(R Z4075 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4106,(R u65 Z23 65),(R u65 Z23 65)⟩,Z950,Z2011,Z3519⟩,⟨(R u71 (R Z333 u69 69) 71),Z1200,Z2332,Z3783⟩,⟨Z541,Z1487,(R (R Z2646 u113 113) u123 123),Z3949⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),(R u57 Z3013 57),Z4027⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4129,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1004,Z2117,Z3614⟩,⟨(R u1 Z389 1),(R u57 Z1250 57),Z2369,Z3833⟩,⟨Z596,(R u30 Z1512 30),Z2764,Z3973⟩,⟨Z801,Z1763,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4046 u120 120)⟩⟩,⟨⟨⟨Z160,(R Z4146 u63 63),Z160,Z160⟩,Z1106,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3665⟩,⟨Z460,Z1367,(R (R Z2461 u44 44) u64 64),Z3898⟩,⟨(R Z651 u69 69),Z1581,(R (R Z2855 u117 117) u120 120),Z3991⟩,⟨Z875,Z1850,Z3339,Z4063⟩⟩,⟨⟨⟨Z284,(R (R Z4162 u60 60) u120 120),Z284,Z284⟩,(R u71 Z1161 71),Z2263,Z3724⟩,⟨Z493,Z1431,(R (R Z2565 u52 52) u58 58),Z3922⟩,⟨(R u7 Z714 7),Z1604,(R u57 Z2925 57),Z4009⟩,⟨Z906,(R u37 Z1910 37),Z3433,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4110 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,Z961,Z2030,Z3568⟩,⟨(R u7 Z341 7),Z1210,Z2341,Z3791⟩,⟨Z551,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2682,Z3958⟩,⟨Z785,Z1727,(R u122 Z3093 122),(R Z4031 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4133,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1020,(R (R Z2140 u44 44) u58 58),Z3619⟩,⟨(R u65 Z424 65),(R (R Z1312 u28 28) u58 58),Z2375,Z3861⟩,⟨Z605,(R u30 Z1516 30),Z2771,(R Z3977 u60 60)⟩,⟨Z808,Z1788,Z3317,Z4050⟩⟩,⟨⟨⟨Z164,(R Z4150 u60 60),Z164,Z164⟩,(R Z1123 u94 94),Z2251,Z3696⟩,⟨Z470,(R (R Z1390 u89 89) u123 123),(R (R Z2485 u111 111) u128 128),Z3903⟩,⟨Z682,Z1585,Z2869,(R Z3995 u120 120)⟩,⟨Z882,Z1858,Z3382,Z4067⟩⟩,⟨⟨⟨Z290,(R (R Z4166 u60 60) u63 63),Z290,Z290⟩,(R u71 Z1169 71),Z2267,Z3756⟩,⟨Z503,Z1436,Z2614,(R Z3932 u120 120)⟩,⟨(R u71 Z739 71),Z1638,(R (R u57 Z2929 57) u58 58),Z4015⟩,⟨Z917,(R u101 Z1936 101),Z3439,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4114,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,Z2050,Z3574⟩,⟨(R u71 Z365 71),Z1222,Z2348,Z3823⟩,⟨(R (R Z572 u28 28) u44 44),(R u30 Z1504 30),Z2689,Z3963⟩,⟨Z791,Z1753,(R u57 Z3111 57),Z4035⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4137 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1047 u5 5),Z2170,Z3651⟩,⟨Z444,Z1341,(R Z2406 u63 63),Z3874⟩,⟨Z628,(R u30 Z1520 30),(R (R Z2802 u117 117) u120 120),Z3981⟩,⟨(R u1 Z823 1),Z1814,Z3322,Z4055⟩⟩,⟨⟨⟨Z181,(R Z4154 u120 120),Z181,Z181⟩,(R Z1128 u94 94),Z2255,Z3712⟩,⟨Z479,Z1422,(R u57 Z2493 57),Z3908⟩,⟨(R Z699 u94 94),Z1590,(R (R Z2884 u52 52) u64 64),Z3999⟩,⟨Z892,Z1868,Z3388,Z4071⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1175 71),Z2272,Z3762⟩,⟨Z523,Z1440,(R Z2619 u52 52),Z3936⟩,⟨Z758,(R (R Z1656 u94 94) u128 128),(R u122 (R u121 Z2976 121) 122),Z4019⟩,⟨Z924,Z1957,Z3477,(R Z4096 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4102 u63 63),(R u65 Z19 65),(R u65 Z19 65)⟩,Z945,(R u101 (R u71 Z1988 71) 101),Z3510⟩,⟨(R u71 Z327 71),Z1191,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3778⟩,⟨Z535,Z1446,(R (R Z2642 u113 113) u123 123),Z3944⟩,⟨Z774,(R u37 (R u1 Z1677 1) 37),(R u122 (R u121 Z2981 121) 122),Z4024⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4126 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z995 u28 28) u52 52),(R u57 Z2067 57),Z3604⟩,⟨(R u71 Z370 71),(R u57 Z1242 57),Z2365,Z3829⟩,⟨Z588,(R u30 Z1509 30),Z2753,Z3970⟩,⟨Z798,Z1759,(R u122 Z3201 122),Z4043⟩⟩,⟨⟨⟨Z155,(R Z4143 u120 120),Z155,Z155⟩,Z1076,(R Z2194 u44 44),Z3658⟩,⟨Z455,(R Z1364 u28 28),(R (R Z2456 u44 44) u64 64),Z3879⟩,⟨Z641,Z1565,(R Z2832 u63 63),Z3987⟩,⟨Z864,(R (R Z1842 u44 44) u52 52),Z3333,Z4060⟩⟩,⟨⟨⟨Z186,(R Z4159 u60 60),Z186,Z186⟩,(R u7 Z1146 7),Z2260,Z3719⟩,⟨Z485,Z1428,Z2560,Z3916⟩,⟨(R Z704 u94 94),Z1597,(R u57 Z2922 57),Z4005⟩,⟨Z902,(R u101 Z1898 101),Z3410,(R Z4076 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4107,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,Z2025,Z3563⟩,⟨Z334,Z1201,Z2335,Z3784⟩,⟨Z545,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2676,Z3955⟩,⟨Z778,Z1712,(R u57 Z3014 57),Z4028⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4130 u63 63),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1017,Z2122,Z3615⟩,⟨Z410,(R u57 Z1251 57),Z2370,Z3835⟩,⟨Z597,(R u30 Z1513 30),Z2765,Z3974⟩,⟨Z802,Z1765,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R Z4047 u60 60)⟩⟩,⟨⟨⟨Z161,Z4147,Z161,Z161⟩,Z1109,(R (R Z2220 u105 105) u123 123),Z3670⟩,⟨Z461,Z1384,Z2472,Z3900⟩,⟨Z652,Z1582,(R (R Z2856 u117 117) u120 120),Z3992⟩,⟨Z877,Z1853,Z3351,(R Z4064 u63 63)⟩⟩,⟨⟨⟨Z285,(R Z4163 u120 120),Z285,Z285⟩,(R u71 Z1163 71),Z2264,Z3750⟩,⟨Z494,Z1432,(R (R Z2567 u52 52) u58 58),Z3924⟩,⟨(R u7 Z722 7),Z1606,(R u57 Z2926 57),Z4011⟩,⟨Z907,(R u101 Z1932 101),Z3434,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4111 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,Z964,Z2031,Z3569⟩,⟨(R u71 Z362 71),Z1213,Z2342,Z3792⟩,⟨(R (R Z569 u28 28) u44 44),(R u30 Z1501 30),Z2683,(R Z3959 u63 63)⟩,⟨Z787,Z1729,(R u122 Z3094 122),Z4032⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4134,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1021,(R (R Z2141 u44 44) u58 58),Z3620⟩,⟨(R (R Z436 u89 89) u105 105),Z1328,Z2376,Z3866⟩,⟨Z609,(R u30 Z1517 30),Z2798,Z3978⟩,⟨Z809,Z1791,Z3318,Z4052⟩⟩,⟨⟨⟨Z178,Z4151,Z178,Z178⟩,(R Z1124 u94 94),Z2252,Z3707⟩,⟨Z472,(R (R Z1391 u89 89) u123 123),(R (R Z2486 u111 111) u128 128),Z3904⟩,⟨Z685,Z1586,Z2875,(R Z3996 u60 60)⟩,⟨Z884,Z1865,Z3384,Z4068⟩⟩,⟨⟨⟨Z291,(R Z4167 u63 63),Z291,Z291⟩,(R u71 Z1171 71),Z2268,Z3758⟩,⟨Z509,Z1437,(R Z2615 u52 52),(R Z3933 u60 60)⟩,⟨(R u71 Z742 71),(R Z1653 u94 94),(R u122 (R u121 Z2973 121) 122),(R Z4016 u63 63)⟩,⟨Z919,(R u101 Z1937 101),Z3469,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4115,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,Z2052,Z3577⟩,⟨(R u71 Z366 71),Z1225,Z2356,Z3825⟩,⟨Z575,(R u30 Z1505 30),Z2693,Z3964⟩,⟨Z794,Z1754,(R u57 Z3112 57),Z4038⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4138,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1051,Z2188,Z3652⟩,⟨Z450,Z1359,(R Z2408 u63 63),Z3875⟩,⟨Z629,(R u30 Z1521 30),Z2806,Z3982⟩,⟨Z833,Z1817,Z3325,Z4056⟩⟩,⟨⟨⟨Z182,(R Z4155 u60 60),Z182,Z182⟩,(R u7 Z1135 7),Z2256,Z3713⟩,⟨Z480,Z1423,(R u57 Z2497 57),Z3909⟩,⟨Z700,Z1591,(R (R Z2885 u52 52) u64 64),Z4000⟩,⟨Z894,Z1869,Z3390,Z4072⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1177,Z2273,Z3763⟩,⟨Z525,Z1441,Z2626,(R Z3938 u63 63)⟩,⟨Z764,(R Z1657 u128 128),(R u122 (R u121 Z2977 121) 122),Z4020⟩,⟨Z926,(R u37 (R u7 Z1962 7) 37),Z3495,(R Z4097 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4103,(R u65 Z21 65),(R u65 Z21 65)⟩,Z947,(R u101 (R u71 Z1997 71) 101),Z3512⟩,⟨(R u71 Z328 71),Z1195,Z2329,Z3780⟩,⟨Z538,Z1447,(R (R Z2644 u113 113) u123 123),Z3945⟩,⟨Z775,(R u37 (R u1 Z1678 1) 37),(R u122 (R u121 Z2982 121) 122),Z4025⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4127 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z996 u28 28) u52 52),(R u57 Z2070 57),Z3610⟩,⟨Z386,(R u57 Z1245 57),Z2366,Z3830⟩,⟨Z593,(R u30 Z1510 30),Z2754,Z3971⟩,⟨Z799,Z1761,(R (R (R Z3208 u94 94) u125 125) u128 128),Z4044⟩⟩,⟨⟨⟨Z156,(R Z4144 u60 60),Z156,Z156⟩,Z1103,Z2205,Z3661⟩,⟨Z456,(R Z1365 u28 28),(R (R Z2458 u44 44) u64 64),Z3881⟩,⟨Z644,(R Z1577 u63 63),Z2850,Z3988⟩,⟨Z868,(R (R Z1843 u44 44) u52 52),Z3335,(R Z4061 u120 120)⟩⟩,⟨⟨⟨Z187,Z4160,Z187,Z187⟩,(R u7 Z1148 7),Z2261,Z3721⟩,⟨Z490,Z1429,(R (R Z2562 u52 52) u58 58),Z3919⟩,⟨(R u7 Z710 7),Z1598,(R u57 Z2923 57),Z4006⟩,⟨Z903,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3412,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4108,(R u65 Z26 65),(R u65 Z26 65)⟩,Z956,Z2028,Z3564⟩,⟨(R u7 Z339 7),Z1202,Z2336,Z3786⟩,⟨Z546,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2677,(R Z3956 u120 120)⟩,⟨Z780,Z1723,(R u57 Z3015 57),Z4029⟩⟩,⟨⟨⟨Z87,(R Z4131 u63 63),Z87,Z87⟩,Z1018,Z2126,Z3616⟩,⟨(R u65 Z415 65),Z1288,Z2371,Z3841⟩,⟨Z598,(R u30 Z1514 30),Z2766,Z3975⟩,⟨Z803,Z1773,(R (R (R Z3262 u111 111) u123 123) u128 128),Z4048⟩⟩,⟨⟨⟨Z162,Z4148,Z162,Z162⟩,Z1112,(R (R Z2221 u111 111) u123 123),Z3690⟩,⟨Z467,(R Z1388 u89 89),(R (R Z2482 u111 111) u128 128),Z3901⟩,⟨Z679,Z1583,Z2862,Z3993⟩,⟨Z879,Z1854,Z3353,Z4065⟩⟩,⟨⟨⟨Z287,(R (R Z4164 u63 63) u120 120),Z287,Z287⟩,(R u71 Z1165 71),Z2265,Z3753⟩,⟨Z496,Z1433,(R Z2590 u113 113),Z3926⟩,⟨(R u7 Z723 7),(R (R Z1631 u28 28) u64 64),(R u57 Z2927 57),(R Z4013 u120 120)⟩,⟨Z909,(R u101 Z1933 101),Z3436,Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4112,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z966,Z2033,Z3570⟩,⟨(R u71 Z363 71),Z1219,Z2345,Z3801⟩,⟨(R (R Z570 u28 28) u44 44),(R u30 Z1502 30),Z2687,Z3961⟩,⟨Z788,Z1732,(R (R Z3103 u123 123) u128 128),(R Z4033 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4135,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1022,(R (R Z2143 u44 44) u58 58),Z3644⟩,⟨Z440,(R u122 Z1329 122),Z2383,Z3868⟩,⟨Z611,(R u30 Z1518 30),Z2799,(R Z3979 u63 63)⟩,⟨Z811,Z1799,Z3319,Z4053⟩⟩,⟨⟨⟨Z179,(R Z4152 u63 63),Z179,Z179⟩,(R Z1126 u94 94),Z2253,Z3708⟩,⟨Z477,(R (R Z1393 u89 89) u123 123),(R Z2487 u128 128),Z3906⟩,⟨Z687,Z1588,(R (R Z2880 u52 52) u64 64),Z3997⟩,⟨Z885,Z1866,Z3385,Z4069⟩⟩,⟨⟨Z292,(R u71 Z1172 71),Z2269,Z3759⟩,⟨Z512,Z1438,(R Z2616 u52 52),(R Z3934 u60 60)⟩,⟨(R u71 Z745 71),(R (R Z1654 u94 94) u128 128),(R u122 (R u121 Z2974 121) 122),Z4017⟩,⟨Z921,(R u101 Z1939 101),Z3471,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4116,(R u1 Z39 1),(R u1 Z39 1)⟩,Z973,Z2055,Z3578⟩,⟨(R u71 Z367 71),(R Z1232 u120 120),Z2358,Z3826⟩,⟨Z576,(R u30 Z1506 30),(R Z2694 u120 120),Z3965⟩,⟨Z795,Z1756,(R u57 Z3123 57),Z4039⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4139 u63 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1054,Z2190,Z3653⟩,⟨Z452,Z1361,Z2435,Z3876⟩,⟨Z631,Z1553,Z2807,Z3983⟩,⟨(R u65 Z840 65),Z1818,Z3327,Z4057⟩⟩,⟨⟨⟨Z183,Z4156,Z183,Z183⟩,(R u7 Z1137 7),Z2257,Z3715⟩,⟨Z481,Z1425,(R u57 Z2499 57),Z3910⟩,⟨(R Z701 u94 94),Z1592,(R u57 Z2919 57),Z4001⟩,⟨Z895,Z1870,Z3401,Z4073⟩⟩,⟨⟨(R u71 Z319 71),Z1182,Z2275,Z3764⟩,⟨Z526,Z1443,Z2627,Z3941⟩,⟨Z765,(R (R Z1658 u94 94) u128 128),(R u122 (R u121 Z2978 121) 122),Z4021⟩,⟨Z932,(R u37 (R u7 Z1971 7) 37),Z3505,(R Z4098 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4105,(R u65 Z22 65),(R u65 Z22 65)⟩,Z948,(R u101 (R u71 Z2000 71) 101),Z3515⟩,⟨(R u71 Z330 71),Z1197,Z2330,Z3782⟩,⟨Z540,Z1473,(R Z2645 u123 123),Z3947⟩,⟨Z776,(R u101 (R u65 Z1692 65) 101),(R u122 Z2998 122),Z4026⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4128,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1000,(R u57 Z2074 57),Z3613⟩,⟨Z387,(R u57 Z1248 57),Z2368,Z3832⟩,⟨Z594,(R u30 Z1511 30),Z2758,Z3972⟩,⟨Z800,Z1762,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4045⟩⟩,⟨⟨⟨Z158,Z4145,Z158,Z158⟩,Z1105,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3663⟩,⟨Z459,(R Z1366 u28 28),(R (R Z2460 u44 44) u64 64),Z3896⟩,⟨(R Z647 u69 69),Z1580,(R (R Z2853 u117 117) u120 120),Z3990⟩,⟨Z873,(R (R Z1844 u44 44) u52 52),Z3337,(R Z4062 u60 60)⟩⟩,⟨⟨⟨Z191,(R Z4161 u63 63),Z191,Z191⟩,(R u7 Z1149 7),Z2262,Z3722⟩,⟨Z491,Z1430,(R (R Z2563 u52 52) u58 58),Z3920⟩,⟨(R u7 Z713 7),Z1600,(R u57 Z2924 57),Z4008⟩,⟨Z904,Z1905,Z3432,(R Z4078 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4109,(R u65 Z31 65),(R u65 Z31 65)⟩,Z958,Z2029,Z3566⟩,⟨(R u7 Z340 7),Z1209,Z2340,Z3789⟩,⟨Z548,(R (R Z1497 u94 94) u125 125),Z2681,(R Z3957 u60 60)⟩,⟨Z782,Z1726,(R u122 Z3092 122),(R Z4030 u120 120)⟩⟩,⟨⟨⟨Z88,Z4132,Z88,Z88⟩,Z1019,(R (R Z2138 u44 44) u58 58),Z3618⟩,⟨(R u65 Z418 65),(R u30 Z1305 30),Z2373,Z3854⟩,⟨Z599,(R u30 Z1515 30),Z2770,(R Z3976 u120 120)⟩,⟨Z804,Z1787,(R (R (R Z3263 u111 111) u123 123) u125 125),(R Z4049 u63 63)⟩⟩,⟨⟨⟨Z163,(R Z4149 u120 120),Z163,Z163⟩,Z1115,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3691⟩,⟨Z469,(R (R Z1389 u89 89) u123 123),(R (R Z2484 u111 111) u128 128),Z3902⟩,⟨Z680,Z1584,Z2863,Z3994⟩,⟨Z880,Z1856,Z3359,Z4066⟩⟩,⟨⟨⟨Z289,(R Z4165 u60 60),Z289,Z289⟩,(R u71 Z1167 71),Z2266,Z3754⟩,⟨Z499,Z1434,Z2594,Z3928⟩,⟨(R u71 Z736 71),Z1637,(R u57 Z2928 57),(R Z4014 u60 60)⟩,⟨Z915,(R u101 Z1934 101),Z3437,Z4086⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4113 u63 63),Z35,Z35⟩,Z968,Z2048,Z3572⟩,⟨(R u71 Z364 71),Z1220,Z2346,Z3820⟩,⟨(R (R Z571 u28 28) u44 44),(R u30 Z1503 30),Z2688,Z3962⟩,⟨Z790,Z1751,(R u57 Z3110 57),Z4034⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4136 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1023,(R Z2165 u105 105),Z3645⟩,⟨Z443,(R (R Z1335 u89 89) u94 94),Z2389,Z3873⟩,⟨Z626,(R u30 Z1519 30),(R (R Z2800 u117 117) u120 120),Z3980⟩,⟨(R u1 Z814 1),Z1813,Z3321,Z4054⟩⟩,⟨⟨⟨Z180,Z4153,Z180,Z180⟩,(R Z1127 u94 94),Z2254,Z3710⟩,⟨Z478,Z1421,(R u57 Z2490 57),Z3907⟩,⟨Z696,Z1589,(R (R Z2881 u52 52) u64 64),(R Z3998 u63 63)⟩,⟨Z891,Z1867,Z3386,Z4070⟩⟩,⟨⟨Z293,(R u71 Z1174 71),Z2270,Z3760⟩,⟨Z522,Z1439,(R Z2618 u52 52),Z3935⟩,⟨(R u71 Z748 71),(R (R Z1655 u94 94) u128 128),(R u122 (R u121 Z2975 121) 122),Z4018⟩,⟨Z922,(R u101 Z1940 101),Z3475,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4120,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z992 u28 28) u52 52),(R Z2060 u120 120),Z3579⟩,⟨(R u71 Z368 71),(R Z1233 u120 120),Z2359,Z3827⟩,⟨Z580,(R u30 Z1507 30),(R Z2699 u120 120),Z3967⟩,⟨Z796,Z1757,Z3158,Z4041⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4141,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1072 u69 69) u117 117),(R Z2191 u44 44),Z3654⟩,⟨Z453,(R Z1362 u28 28),Z2437,Z3877⟩,⟨Z635,Z1558,Z2810,Z3984⟩,⟨(R u65 Z849 65),(R (R Z1839 u44 44) u52 52),Z3328,Z4058⟩⟩,⟨⟨⟨Z184,(R Z4157 u63 63),Z184,Z184⟩,(R u7 Z1139 7),Z2258,Z3716⟩,⟨Z483,Z1426,(R u57 Z2503 57),Z3913⟩,⟨(R Z702 u94 94),Z1594,(R u57 Z2920 57),Z4002⟩,⟨Z897,(R u37 (R Z1888 u5 5) 37),Z3405,Z4074⟩⟩,⟨⟨(R u71 Z320 71),Z1187,(R u37 Z2278 37),Z3775⟩,⟨Z529,Z1444,Z2639,Z3942⟩,⟨Z768,(R u37 (R u1 Z1666 1) 37),(R u122 (R u121 Z2979 121) 122),Z4022⟩,⟨Z935,(R u37 (R u7 Z1973 7) 37),Z3508,Z4099⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
