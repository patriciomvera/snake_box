import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2296177 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (lf 15235113123) (lf 113263053914246) (lf 139104127393965)) (node (node (lf 1695889) (lf 102265050841116) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 102157552558725185994768402) (lf 8389615675)) (node (node (lf 47830836387863) (lf 138550948364346) (lf 47830836387863) (lf 47830836387863)) (lf 93696104730989123407855654) (lf 14967087323) (lf 3326231)) (node (lf 8117288054694580748428) (lf 69823216705583) (lf 53332690051153) (lf 3260747))) (node (node (node (lf 4630814725) (lf 11543085063) (lf 4630814725) (lf 4630814725)) (lf 11611185285) (lf 1925325) (lf 7449976913)) (node (node (lf 14026940553) (lf 105564659515436) (lf 14026940553) (lf 14026940553)) (lf 4362477615) (lf 12544182333624451366932) (lf 1711436586065690716)) (node (node (lf 7896026205551489900678) (lf 14228676692) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35737953542169) (lf 68725987057741) (lf 3309863)) (node (lf 12819112095) (lf 105015911309471) (lf 1013431976714764448) (lf 3539287))) (node (node (node (lf 1122439) (lf 14362001415) (lf 1122439) (lf 1122439)) (lf 1450149) (lf 15906513101) (lf 811091)) (node (node (lf 46732801122323) (lf 13087703092) (lf 46732801122323) (lf 46732801122323)) (lf 3959873587) (lf 103367511432038939215052822) (lf 1148555360443678942)) (node (node (lf 119307280507029) (lf 14362992726) (lf 119307280507029) (lf 119307280507029)) (lf 9224227823600260169882) (lf 139103322218653) (lf 3473719)) (node (lf 35736342700049) (lf 35737953509409) (lf 1603336999258325028) (lf 3375461))) (node (node (node (lf 95118293049477) (lf 102264782405656) (lf 95118293049477) (lf 95118293049477)) (lf 97318390292645) (lf 1712209) (lf 8523800631)) (node (node (lf 117108525703317) (lf 116560447045686) (lf 117108525703317) (lf 117108525703317)) (lf 3557187621) (lf 5973401625) (lf 3449251)) (node (node (lf 102814874558611) (lf 139652204838996) (lf 102814874558611) (lf 102814874558611)) (lf 8389140509) (lf 52232909938719) (lf 3440961)) (node (lf 106113677861009) (lf 1859779) (lf 16846282987) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (lf 55528357404707) (lf 1477229061658427460) (lf 138554371571884)) (node (node (lf 1695903) (lf 10469629980) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 14698602707) (lf 17114833147)) (node (node (lf 84022336846697872777953286) (lf 12885549120) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015642841255) (lf 14967070931) (lf 3473689)) (node (lf 990879889489035404) (lf 96111964126363120197550110) (lf 53332555800657) (lf 3277139))) (node (node (node (lf 13221568645) (lf 12214255623) (lf 13221568645) (lf 13221568645)) (lf 56628540137507) (lf 1925315) (lf 202317522370608)) (node (node (lf 1543675923) (lf 13892943916) (lf 1543675923) (lf 1543675923)) (lf 11879702701) (lf 121510599237781) (lf 16980590812)) (node (node (lf 31337759301653) (lf 15033983072) (lf 31337759301653) (lf 31337759301653)) (lf 94905178124557991190806554) (lf 105181121531399715726917660) (lf 3260715)) (node (lf 14966579355) (lf 140200551833775) (lf 6913040483) (lf 3342685))) (node (node (node (lf 1122313) (lf 819207) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 15906611405) (lf 2056439)) (node (node (lf 46730922074117) (lf 117659824472116) (lf 46730922074117) (lf 46730922074117)) (lf 3959840787) (lf 9076798002144061571270) (lf 1148553160883421374)) (node (node (lf 88520954912905) (lf 1695844) (lf 88520954912905) (lf 88520954912905)) (lf 8389140539) (lf 139103053652125) (lf 3391803)) (node (lf 87045020344130017658339344) (lf 12953567392) (lf 65428391780423) (lf 3506533))) (node (node (node (lf 139271) (lf 10201194520) (lf 139271) (lf 139271)) (lf 130303739125925) (lf 794705) (lf 2089207)) (node (node (lf 99516339626117) (lf 12214648886) (lf 99516339626117) (lf 99516339626117)) (lf 31339638464533) (lf 6510288921) (lf 3260685)) (node (node (lf 981886983952621714) (lf 138552827412566) (lf 981886983952621714) (lf 981886983952621714)) (lf 8388976669) (lf 123710025195735) (lf 3547567)) (node (lf 8265006124671624773776) (lf 6778691653) (lf 1941613) (lf 3359091)))) (node (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (lf 55528894275589) (lf 1477229061658411016) (lf 8523735143)) (node (node (lf 2214731785) (lf 123155772080156) (lf 2214731785) (lf 2214731785)) (lf 12819243183) (lf 1744981) (lf 17114816747)) (node (node (lf 118207768879251) (lf 123158187999296) (lf 118207768879251) (lf 118207768879251)) (lf 1107989974220161190) (lf 9224371956933029675162) (lf 3326235)) (node (lf 2080595991) (lf 106115691405471) (lf 12986944728738332016672) (lf 3473749))) (node (node (node (lf 13221666949) (lf 12886007872) (lf 13221666949) (lf 13221666949)) (lf 11745419427) (lf 5436448837) (lf 202317387923504)) (node (node (lf 12013707411) (lf 11543543852) (lf 12013707411) (lf 12013707411)) (lf 11879686289) (lf 990909030104334484) (lf 69827243663455)) (node (node (lf 31337759285257) (lf 1597542) (lf 31337759285257) (lf 31337759285257)) (lf 138001528610971) (lf 139103053766869) (lf 3391797)) (node (lf 1318945) (lf 9371806279240076607646) (lf 6913024035) (lf 3342687))) (node (node (node (lf 10268778629) (lf 16912449543) (lf 10268778629) (lf 10268778629)) (lf 129205167038635) (lf 663631) (lf 2056403)) (node (node (lf 86321931657363) (lf 138550545711156) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 9076798002144061472918) (lf 3195139)) (node (node (lf 972861642219094152) (lf 16913129596) (lf 972861642219094152) (lf 972861642219094152)) (lf 3959791645) (lf 9298167940976811278492) (lf 3277117)) (node (lf 106113677910169) (lf 1597507) (lf 13208400238163494748198) (lf 3457383))) (node (node (node (lf 385031) (lf 123155503644696) (lf 385031) (lf 385031)) (lf 792728653582860428) (lf 123709085556881) (lf 17114783927)) (node (node (lf 7822122132367603810436) (lf 13087752250) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12148162708) (lf 15101272277) (lf 3260687)) (node (node (lf 88521223397517) (lf 138553498501216) (lf 88521223397517) (lf 88521223397517)) (lf 35738356244535) (lf 140202699612375) (lf 3375433)) (node (lf 2885984291) (lf 55530505150469) (lf 8389501029) (lf 3506547)))) (node (node (node (node (lf 1089541) (lf 10200743943) (lf 1089541) (lf 1089541)) (lf 11611185315) (lf 12175328519692063703106) (lf 69826438324271)) (node (node (lf 5436219409) (lf 139648446742556) (lf 5436219409) (lf 5436219409)) (lf 16040452267) (lf 51133264076869) (lf 16846119099)) (node (node (lf 118209782145171) (lf 139650862661696) (lf 118209782145171) (lf 118209782145171)) (lf 9076653868811560468630) (lf 68725718605909) (lf 3178789)) (node (lf 6375858207) (lf 140200686117047) (lf 123710025179345) (lf 3408215))) (node (node (node (lf 73735) (lf 1105999) (lf 73735) (lf 73735)) (lf 11208532105) (lf 7315628109) (lf 974899)) (node (node (lf 7748434236364146507923) (lf 100067638165556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691421747) (lf 47834326425623) (lf 14093884496544902398014)) (node (node (lf 84628054252196339615170568) (lf 17047249022) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1126004372998078634) (lf 139103322218709) (lf 3522869)) (node (lf 35736342732825) (lf 4362592289) (lf 55531981545509) (lf 3473761))) (node (node (node (lf 86321394720901) (lf 85772107743256) (lf 86321394720901) (lf 86321394720901)) (lf 1417261) (lf 1712335) (lf 1126035161941164210)) (node (node (lf 117108525670547) (lf 12214362166) (lf 117108525670547) (lf 117108525670547)) (lf 12550824099) (lf 5973401685) (lf 3293443)) (node (node (lf 32437673631771) (lf 123159530176596) (lf 32437673631771) (lf 32437673631771)) (lf 4362510365) (lf 69825498701915) (lf 3326271)) (node (lf 123705863938201) (lf 811075) (lf 16040960235) (lf 3285391))) (node (node (node (lf 9961593105864873607174) (lf 139648178307096) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062944631225090188) (lf 6107603027) (lf 2056315)) (node (node (lf 1237015) (lf 117660227125306) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 1794139) (lf 3391763)) (node (node (lf 88521223348365) (lf 17046683748) (lf 88521223348365) (lf 88521223348365)) (lf 69823350956087) (lf 9371954918371161129118) (lf 3490121)) (node (lf 11208532131) (lf 112163408068740) (lf 8389500973) (lf 3187075))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3441021) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8338730055520019054755) (lf 5436399685) (lf 138554371817676)) (node (node (lf 1302663) (lf 105563585773596) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 14430150867) (lf 8523833451)) (node (node (lf 47832447000599) (lf 139650460008506) (lf 47832447000599) (lf 47832447000599)) (lf 93696104730989123407855638) (lf 14832853203) (lf 3375385)) (node (lf 990879889489084564) (lf 69823216705567) (lf 53332690051105) (lf 3342667))) (node (node (node (lf 9463472261) (lf 11543830572) (lf 9463472261) (lf 9463472261)) (lf 12148056197) (lf 1794255) (lf 7449976881)) (node (node (lf 11879587985) (lf 11543273516) (lf 11879587985) (lf 11879587985)) (lf 4362477613) (lf 12544200348022960848916) (lf 139105067180253)) (node (node (lf 7896026205551422750854) (lf 14362001475) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1531963) (lf 68725987057693) (lf 3326247)) (node (lf 14966595743) (lf 140200551866551) (lf 1013431976714698912) (lf 3359067))) (node (node (node (lf 1237127) (lf 14362402902) (lf 1237127) (lf 1237127)) (lf 1351817) (lf 14832738501) (lf 811059)) (node (node (lf 29139004497941) (lf 12080242740) (lf 29139004497941) (lf 29139004497941)) (lf 3691405347) (lf 122610110882003) (lf 1148555360443678910)) (node (node (lf 88520954929289) (lf 15033172047) (lf 88520954929289) (lf 88520954929289)) (lf 4362559541) (lf 139103053717709) (lf 3506487)) (node (lf 53328528744465) (lf 11806208975238511067168) (lf 13134568224772871192612) (lf 3391845))) (node (node (node (lf 112711552966797) (lf 105563317338136) (lf 112711552966797) (lf 112711552966797)) (lf 97318390292621) (lf 6510223437) (lf 7986798679)) (node (node (lf 99516071190661) (lf 117659958689846) (lf 99516071190661) (lf 99516071190661)) (lf 29140480991253) (lf 6510288981) (lf 3482023)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 3557138461) (lf 69825364418591) (lf 3473729)) (node (lf 123708011454617) (lf 1613893) (lf 16040943787) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (lf 55528894275619) (lf 12101460473105837752328) (lf 1957999)) (node (node (lf 1695919) (lf 13892812828) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 14430134419) (lf 16980599019)) (node (node (lf 84023517546408279781031942) (lf 13893107776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 100617327796375) (lf 16846151899) (lf 3490073)) (node (lf 1302559) (lf 96114251527134608856825886) (lf 12986944728738600517712) (lf 3375445))) (node (node (node (lf 10000375941) (lf 12214919222) (lf 10000375941) (lf 10000375941)) (lf 56628540203047) (lf 1925339) (lf 1657385143260282928)) (node (node (lf 82814444134824463330082835) (lf 116559775957036) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783085) (lf 990910679573217476) (lf 139105000063196)) (node (node (lf 18143619768329) (lf 819267) (lf 18143619768329) (lf 18143619768329)) (lf 105015911276715) (lf 105181121517887267174711324) (lf 3178801)) (node (lf 12819095703) (lf 140200551833759) (lf 7181475939) (lf 3211615))) (node (node (node (lf 1677795333) (lf 1106020) (lf 1677795333) (lf 1677795333)) (lf 10994520702001000833058) (lf 14832738445) (lf 2023651)) (node (node (lf 46732801155093) (lf 123157382692916) (lf 46732801155093) (lf 46732801155093)) (lf 12282405043) (lf 8191327264458147414166) (lf 9408965512754617893054)) (node (node (lf 119307817394325) (lf 835663) (lf 119307817394325) (lf 119307817394325)) (lf 3959857197) (lf 9298167940976811344076) (lf 3506491)) (node (lf 88521357631641) (lf 106115624206496) (lf 61029808136231) (lf 3359079))) (node (node (node (lf 253969) (lf 13892780056) (lf 253969) (lf 253969)) (lf 130303739125901) (lf 6510223377) (lf 2023639)) (node (node (lf 117108525670533) (lf 138550679928886) (lf 117108525670533) (lf 117108525670533)) (lf 3557072917) (lf 14564384981) (lf 3162383)) (node (node (lf 1286173) (lf 139652339056726) (lf 1286173) (lf 1286173)) (lf 11658900736126495326236) (lf 140202833862875) (lf 3342661)) (node (lf 8265006124671624741008) (lf 5704818693) (lf 7315742821) (lf 3391859)))) (node (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (lf 10773132750418740527108) (lf 647245) (lf 7449927727)) (node (node (lf 3288473609) (lf 10469802012) (lf 3288473609) (lf 3288473609)) (lf 16040468655) (lf 51132995625029) (lf 17114816731)) (node (node (lf 100615985504407) (lf 12885721152) (lf 100615985504407) (lf 100615985504407)) (lf 1107989974220161174) (lf 1810525) (lf 3440927)) (node (lf 6375596059) (lf 140200686117051) (lf 12986944727638820388896) (lf 3490133))) (node (node (node (lf 13221798021) (lf 1597447) (lf 13221798021) (lf 13221798021)) (lf 12282290339) (lf 6241787981) (lf 1007735)) (node (node (lf 14161191059) (lf 11543560236) (lf 14161191059) (lf 14161191059)) (lf 106114751766673) (lf 990910679573102740) (lf 69826438225983)) (node (node (lf 31338296188937) (lf 16912449603) (lf 31338296188937) (lf 31338296188937)) (lf 102816351084699) (lf 121510733455517) (lf 3424565)) (node (lf 35736342749209) (lf 1581121) (lf 15772442787) (lf 3375457))) (node (node (node (lf 10268844169) (lf 16912539772) (lf 10268844169) (lf 10268844169)) (lf 129205167022243) (lf 647239) (lf 2056371)) (node (node (lf 99516071190675) (lf 139650057355316) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 9076798001593970114710) (lf 3227907)) (node (node (lf 972865490711134344) (lf 17046683727) (lf 972865490711134344) (lf 972865490711134344)) (lf 8389091373) (lf 9298167940976408625308) (lf 3309885)) (node (lf 123708011454623) (lf 565315) (lf 13208400242012120989734) (lf 3506535))) (node (node (node (lf 385055) (lf 10201366552) (lf 385055) (lf 385055)) (lf 1062946280693907620) (lf 114912791199888) (lf 16577650871)) (node (node (lf 7822230220957885309074) (lf 12482895930) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 99517749035156) (lf 14564368537) (lf 3293455)) (node (node (lf 121506840682651) (lf 139653010145376) (lf 121506840682651) (lf 121506840682651)) (lf 69823350956091) (lf 122610245099679) (lf 3408201)) (node (lf 3422871587) (lf 97926681115943859833552900) (lf 7315693645) (lf 3539315)))) (node (node (node (node (lf 2483101701) (lf 10201653272) (lf 2483101701) (lf 2483101701)) (lf 12148056227) (lf 1695949) (lf 140203773485231)) (node (node (lf 10805715085) (lf 98967589650476) (lf 10805715085) (lf 10805715085)) (lf 12819226791) (lf 51132995510293) (lf 9372081034554964132026)) (node (node (lf 118209782210711) (lf 1597519) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558581) (lf 53332555767885) (lf 3227941)) (node (lf 86441664369572614550798358) (lf 140200686117039) (lf 123710025179297) (lf 3424599))) (node (node (node (lf 188423) (lf 1695879) (lf 188423) (lf 188423)) (lf 1368229) (lf 100344827939109294114897932) (lf 1007715)) (node (node (lf 1220629) (lf 102266661453876) (lf 1220629) (lf 1220629)) (lf 3959857203) (lf 103367511432038939215151174) (lf 14093884496544365527102)) (node (node (lf 84628054252200188107210760) (lf 14227767375) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1126004372998078618) (lf 123709890928797) (lf 3359031)) (node (lf 53328528777241) (lf 4362543153) (lf 59930162274341) (lf 3490145))) (node (node (node (lf 95117487743109) (lf 94568200896536) (lf 95117487743109) (lf 95117487743109)) (lf 3288703013) (lf 1695943) (lf 2023543)) (node (node (lf 117110136283283) (lf 13087719478) (lf 117110136283283) (lf 117110136283283)) (lf 12550824083) (lf 48934106603545) (lf 3326211)) (node (node (lf 10404368998033204142098) (lf 14227898452) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8389140533) (lf 69825498701911) (lf 3350935)) (node (lf 106113677893777) (lf 1614019) (lf 15906726115) (lf 3375473))) (node (node (node (lf 1187975) (lf 94568469331996) (lf 1187975) (lf 1187975)) (lf 1062946280693858444) (lf 5704933395) (lf 8523849851)) (node (node (lf 30238247673875) (lf 123157785346106) (lf 30238247673875) (lf 30238247673875)) (lf 31339772698647) (lf 6376104027) (lf 3211543)) (node (node (lf 121506840682645) (lf 16912449638) (lf 121506840682645) (lf 121506840682645)) (lf 69823350956079) (lf 9371950412022486253726) (lf 3162443)) (node (lf 11476967587) (lf 1630279) (lf 68726792429645) (lf 3219847))))) (node (node (node (node (node (lf 1106053) (lf 3473789) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 4765294601) (lf 138554371817644)) (node (node (lf 1433735) (lf 10469531676) (lf 1433735) (lf 1433735)) (lf 4228243499) (lf 14698586323) (lf 8523833435)) (node (node (lf 47832446984211) (lf 12885450816) (lf 47832446984211) (lf 47832446984211)) (lf 93696104703966975552176150) (lf 16846135515) (lf 3408153)) (node (lf 990879889489084556) (lf 69823216672815) (lf 53332690018385) (lf 3391821))) (node (node (node (lf 10000343173) (lf 12080021511) (lf 10000343173) (lf 10000343173)) (lf 99517413499013) (lf 1925327) (lf 7449747505)) (node (node (lf 14027071633) (lf 13087637548) (lf 14027071633) (lf 14027071633)) (lf 4362477585) (lf 12544200349672429617172) (lf 139105000063196)) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (lf 4228341803) (lf 68725718556749) (lf 3195179)) (node (lf 10671579287) (lf 140200551866543) (lf 1013431976446263456) (lf 3178845))) (node (node (node (lf 1368199) (lf 15033171975) (lf 1368199) (lf 1368199)) (lf 1450121) (lf 15906480325) (lf 679987)) (node (node (lf 46731190542357) (lf 13893009460) (lf 46731190542357) (lf 46731190542357)) (lf 3691405331) (lf 119311441748119) (lf 1148555360443547838)) (node (node (lf 119307817394327) (lf 15034081376) (lf 119307817394327) (lf 119307817394327)) (lf 4362559533) (lf 121510330736797) (lf 3522871)) (node (lf 53330676293657) (lf 106115624206496) (lf 1603340847750348836) (lf 3424613))) (node (node (node (lf 918820095555379332) (lf 10201096216) (lf 918820095555379332) (lf 918820095555379332)) (lf 130304007577771) (lf 663629) (lf 7986798647)) (node (node (lf 117108257235077) (lf 123157516910646) (lf 117108257235077) (lf 117108257235077)) (lf 3825639461) (lf 53332287332377) (lf 3514795)) (node (node (lf 120409073868947) (lf 14362116182) (lf 120409073868947) (lf 120409073868947)) (lf 8389042221) (lf 105785658228184424664121374) (lf 3506497)) (node (lf 123708011454609) (lf 5704884293) (lf 15772442795) (lf 3506545)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 1477229060987322376) (lf 7449960551)) (node (node (lf 927837191354318982) (lf 116558702215196) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 14698569875) (lf 16980599003)) (node (node (lf 87421443301523) (lf 116561118134336) (lf 87421443301523) (lf 87421443301523)) (lf 105015642742935) (lf 14967070875) (lf 3522841)) (node (lf 4228128799) (lf 106115691405495) (lf 106389051217826615441096736) (lf 3391829))) (node (node (node (lf 13221601413) (lf 12483354682) (lf 13221601413) (lf 13221601413)) (lf 10846928735012479320070) (lf 1053962173398220994) (lf 1657385143260282928)) (node (node (lf 10134659219) (lf 117659287601196) (lf 10134659219) (lf 10134659219)) (lf 12953460911) (lf 990910679573217428) (lf 16980476124)) (node (node (lf 31337759301641) (lf 1597540) (lf 31337759301641) (lf 31337759301641)) (lf 105015911276699) (lf 139103322218715) (lf 3211569)) (node (lf 14966579351) (lf 9371810785588751483038) (lf 6778806307) (lf 3277151))) (node (node (node (lf 1677860873) (lf 835591) (lf 1677860873) (lf 1677860873)) (lf 102816082665643) (lf 15906480269) (lf 2023635)) (node (node (lf 46732801187861) (lf 12080414772) (lf 46732801187861) (lf 46732801187861)) (lf 12550840499) (lf 9076798002144061571222) (lf 3162371)) (node (node (lf 720660063086346376) (lf 1695846) (lf 720660063086346376) (lf 720660063086346376)) (lf 3959857181) (lf 8265136760400524181660) (lf 3195197)) (node (lf 106113677910173) (lf 106115624206496) (lf 13208400242012121219142) (lf 3408231))) (node (node (node (lf 385041) (lf 116558433779736) (lf 385041) (lf 385041)) (lf 130304007577765) (lf 663569) (lf 2023607)) (node (node (lf 117110136348821) (lf 139650191573046) (lf 117110136348821) (lf 117110136348821)) (lf 11363446580124630417428) (lf 15101272279) (lf 3211535)) (node (node (lf 6241394717) (lf 15033204832) (lf 6241394717) (lf 6241394717)) (lf 11658900732827557789724) (lf 140202833862871) (lf 3211591)) (node (lf 1335331) (lf 6778560517) (lf 8389501035) (lf 3424627)))) (node (node (node (node (lf 1597603) (lf 3506559) (lf 1597603) (lf 1597603)) (lf 10773348923200854310916) (lf 745551) (lf 8523735087)) (node (node (lf 5435957257) (lf 10469818396) (lf 5435957257) (lf 5435957257)) (lf 11745452199) (lf 51132995624981) (lf 17114816699)) (node (node (lf 118208171548823) (lf 12885737536) (lf 118208171548823) (lf 118208171548823)) (lf 1107986125593821334) (lf 53332555817045) (lf 3522847)) (node (lf 4228112407) (lf 106115691372719) (lf 123710025212121) (lf 3539285))) (node (node (node (lf 7231862348606289805445) (lf 1105987) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12282355879) (lf 7315529805) (lf 974947)) (node (node (lf 10403111059) (lf 138550008840236) (lf 10403111059) (lf 10403111059)) (lf 12953460881) (lf 1761367) (lf 14093884496544902529118)) (node (node (lf 84628054144109948558278664) (lf 16913031292) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 138001260044443) (lf 139103053766813) (lf 3473717)) (node (lf 53328528793625) (lf 4362592313) (lf 128658095751330) (lf 3408225))) (node (node (node (lf 684626317392527492) (lf 17046683655) (lf 684626317392527492) (lf 684626317392527492)) (lf 1053937981860438178) (lf 778319) (lf 1859795)) (node (node (lf 117108257235091) (lf 102266795671606) (lf 117108257235091) (lf 117108257235091)) (lf 12282388643) (lf 1777753) (lf 3252619)) (node (node (lf 972865490711117960) (lf 17047347326) (lf 972865490711117960) (lf 972865490711117960)) (lf 8389091357) (lf 1826911) (lf 3326269)) (node (lf 88521223381137) (lf 581699) (lf 1925227) (lf 3539303))) (node (node (node (lf 647199) (lf 10201382936) (lf 647199) (lf 647199)) (lf 8707655931444491223180) (lf 1728595) (lf 2023641)) (node (node (lf 7822230218758660702340) (lf 13893058618) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 99517749035156) (lf 15101272217) (lf 3326223)) (node (node (lf 86322065875085) (lf 835684) (lf 86322065875085) (lf 86322065875085)) (lf 35738356211759) (lf 140202699579551) (lf 3424585)) (node (lf 6644097059) (lf 117111747289221) (lf 7315693613) (lf 3252619)))) (node (node (node (node (lf 4630585349) (lf 10469212167) (lf 4630585349) (lf 4630585349)) (lf 99517413499043) (lf 1679555) (lf 131407344681134)) (node (node (lf 10805715081) (lf 100067101294636) (lf 10805715081) (lf 10805715081)) (lf 16040583343) (lf 12544200349672429731908) (lf 2072701)) (node (node (lf 6715326495144419672198) (lf 1695939) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339772813337) (lf 68725987057749) (lf 3309861)) (node (lf 10805829787) (lf 140200686117023) (lf 123709890961569) (lf 3473751))) (node (node (node (lf 319495) (lf 14227767303) (lf 319495) (lf 319495)) (lf 1450151) (lf 14027432133) (lf 1007699)) (node (node (lf 15944596496403) (lf 105565196386356) (lf 15944596496403) (lf 15944596496403)) (lf 3557187619) (lf 103367511432038939215151126) (lf 14093884494345342271550)) (node (node (lf 84628054252200188107194376) (lf 14228774996) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1126004372998013082) (lf 139103322218701) (lf 3408183)) (node (lf 53328528777233) (lf 4362543137) (lf 1603340847750594628) (lf 3514795))) (node (node (node (lf 95118293082253) (lf 98966247473176) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 1827023) (lf 8523800679)) (node (node (lf 86321931657349) (lf 12214460470) (lf 86321931657349) (lf 86321931657349)) (lf 6863008549520194945170) (lf 6510288983) (lf 3350935)) (node (node (lf 10404369013426501156891) (lf 14227914836) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4362444829) (lf 53332690001951) (lf 3375425)) (node (lf 123705863938193) (lf 1630403) (lf 15906726059) (lf 3408241))) (node (node (node (lf 1302673) (lf 98966515908636) (lf 1302673) (lf 1302673)) (lf 1433647) (lf 6107619411) (lf 8389615723)) (node (node (lf 47830433718291) (lf 12483067962) (lf 47830433718291) (lf 47830433718291)) (lf 30239992635415) (lf 6241869907) (lf 3227927)) (node (node (lf 121506840682637) (lf 17046683750) (lf 121506840682637) (lf 121506840682637)) (lf 69823350956063) (lf 1843297) (lf 3195211)) (node (lf 15235063971) (lf 6912925767) (lf 59930162339885) (lf 3375485))))) (node (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (lf 29140078338083) (lf 5436383241) (lf 130307833036972)) (node (node (lf 1433759) (lf 13087506460) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 14295916691) (lf 8523833403)) (node (node (lf 47832447049751) (lf 13087801408) (lf 47832447049751) (lf 47832447049751)) (lf 93696104730989123407757334) (lf 14832853147) (lf 3424537)) (node (lf 990878240020267148) (lf 69823216672799) (lf 53332689952801) (lf 3457357))) (node (node (node (lf 11074084997) (lf 12080701492) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 1794243) (lf 202317522370640)) (node (node (lf 7674638256168252833928) (lf 11543371820) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11215908654132681342992) (lf 121510599237843) (lf 16980590828)) (node (node (lf 13745439023113) (lf 15033172035) (lf 13745439023113) (lf 13745439023113)) (lf 4228341787) (lf 68725718556701) (lf 3244331)) (node (lf 12819095707) (lf 140200551866527) (lf 1013430876934635680) (lf 3277149))) (node (node (node (lf 1630343) (lf 15033491552) (lf 1630343) (lf 1630343)) (lf 96768164659336) (lf 13758931085) (lf 13651140118577370775602)) (node (node (lf 29138736029701) (lf 116560312827956) (lf 29138736029701) (lf 29138736029701)) (lf 3959840803) (lf 122610110881943) (lf 1148555359906676926)) (node (node (lf 119307280507017) (lf 819279) (lf 119307280507017) (lf 119307280507017)) (lf 4362559517) (lf 139103053717661) (lf 3359035)) (node (lf 53330676293649) (lf 12953567408) (lf 61029808365639) (lf 3457381))) (node (node (node (lf 918828891648401540) (lf 13087473688) (lf 918828891648401540) (lf 918828891648401540)) (lf 95119232770189) (lf 6510223437) (lf 7986667575)) (node (node (lf 117110136316053) (lf 12214632502) (lf 117110136316053) (lf 117110136316053)) (lf 3825639445) (lf 5973385241) (lf 3547567)) (node (node (lf 981871590655615122) (lf 14362132566) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389042205) (lf 105785658223678075989245982) (lf 3522881)) (node (lf 8264866511433774596240) (lf 6778626117) (lf 9224444023324234498218) (lf 3539313)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (lf 55528357404677) (lf 1477229061658427400) (lf 8523735147)) (node (node (lf 1187857) (lf 117658213859356) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 8043744303020015894674) (lf 16980598971)) (node (node (lf 100615582834835) (lf 117660629778496) (lf 100615582834835) (lf 100615582834835)) (lf 855784546461073558) (lf 14698569883) (lf 3195163)) (node (lf 6375612447) (lf 106115691405487) (lf 12986944728738600517664) (lf 3424597))) (node (node (node (lf 11074183301) (lf 12885426183) (lf 11074183301) (lf 11074183301)) (lf 10847144907794593103878) (lf 1679437) (lf 202317522141232)) (node (node (lf 10403094675) (lf 123156845821996) (lf 10403094675) (lf 10403094675)) (lf 12953460909) (lf 972894631594852500) (lf 2089087)) (node (node (lf 31338296188949) (lf 835651) (lf 31338296188949) (lf 31338296188949)) (lf 105015911211163) (lf 123709890977949) (lf 3375413)) (node (lf 14966841503) (lf 9371810785588483047582) (lf 7181492323) (lf 3318163))) (node (node (node (lf 9731907717) (lf 1106022) (lf 9731907717) (lf 9731907717)) (lf 102815948431523) (lf 8707854109071898083468) (lf 2023603)) (node (node (lf 46732801122309) (lf 12080431156) (lf 46732801122309) (lf 46732801122309)) (lf 12148170915) (lf 9076770979996205891734) (lf 3187075)) (node (node (lf 972865490711134356) (lf 16912449615) (lf 972865490711134356) (lf 972865490711134356)) (lf 8389091381) (lf 9298167940976811344028) (lf 3244349)) (node (lf 123705863954589) (lf 12953452704) (lf 13208400242012121219110) (lf 3424615))) (node (node (node (lf 647185) (lf 117657945423896) (lf 647185) (lf 647185)) (lf 130303739076749) (lf 6510223377) (lf 17114783959)) (node (node (lf 117110136283269) (lf 105565599039546) (lf 117110136283269) (lf 117110136283269)) (lf 12148162724) (lf 14564384921) (lf 3244303)) (node (node (lf 88521223397525) (lf 15033221216) (lf 88521223397525) (lf 88521223397525)) (lf 1564735) (lf 140202833862815) (lf 3342663)) (node (lf 2617548835) (lf 55531042086981) (lf 59930565189677) (lf 3473779)))) (node (node (node (node (lf 873787397950718084) (lf 3539327) (lf 873787397950718084) (lf 873787397950718084)) (lf 10773348927599370608644) (lf 876623) (lf 69826438324327)) (node (node (lf 5436088337) (lf 138548935098396) (lf 5436088337) (lf 5436088337)) (lf 12819226795) (lf 46734814781461) (lf 16846250171)) (node (node (lf 118209782161559) (lf 138551351017536) (lf 118209782161559) (lf 118209782161559)) (lf 1107989974220062870) (lf 68725987057755) (lf 3178785)) (node (lf 6375596055) (lf 106115691372703) (lf 123710025212065) (lf 3359063))) (node (node (node (lf 1105927) (lf 1597575) (lf 1105927) (lf 1105927)) (lf 819750800901554310) (lf 6241755205) (lf 974931)) (node (node (lf 14161240211) (lf 139649520484396) (lf 14161240211) (lf 14161240211)) (lf 1466419) (lf 48934106488855) (lf 14093884496544902529086)) (node (node (lf 84628054252200188107210772) (lf 17046683715) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 855786745484361882) (lf 123709890928845) (lf 3506485)) (node (lf 53330676293663) (lf 4362592305) (lf 59930162520101) (lf 3440993))) (node (node (node (lf 9887652997286160605188) (lf 17046757502) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 1053944579064422562) (lf 909391) (lf 1728691)) (node (node (lf 99516339626131) (lf 105565330604086) (lf 99516339626131) (lf 99516339626131)) (lf 12282388627) (lf 53332287348821) (lf 3285391)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (lf 4362510381) (lf 53332690034775) (lf 3277119)) (node (lf 106113677893785) (lf 680003) (lf 109412288176133265261609002) (lf 3391851))) (node (node (node (lf 647215) (lf 138548666662936) (lf 647215) (lf 647215)) (lf 1062946280693907596) (lf 5839167571) (lf 2015448)) (node (node (lf 7822230220957885309060) (lf 116560715481146) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148048020) (lf 1008925627905638552) (lf 3358995)) (node (node (lf 121506572230805) (lf 16912449636) (lf 121506572230805) (lf 121506572230805)) (lf 35738356211743) (lf 8265145767599913156766) (lf 3457353)) (node (lf 6644129827) (lf 116561924366530) (lf 8389501005) (lf 3449251)))) (node (node (node (node (lf 1409392645) (lf 10470088732) (lf 1409392645) (lf 1409392645)) (lf 12148121765) (lf 1794253) (lf 139654017433774)) (node (node (lf 11879456905) (lf 102266124582956) (lf 11879456905) (lf 11879456905)) (lf 1450033) (lf 12544200349672429731860) (lf 8389615725)) (node (node (lf 7895918115861830975622) (lf 14227767363) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35737953558553) (lf 53332555767837) (lf 3227943)) (node (lf 10805829783) (lf 105015911309487) (lf 1013431976714764496) (lf 3490135))) (node (node (node (lf 581639) (lf 14228185172) (lf 581639) (lf 581639)) (lf 1368201) (lf 14832771277) (lf 1007667)) (node (node (lf 46730922074131) (lf 12080144436) (lf 46730922074131) (lf 46730922074131)) (lf 3557187603) (lf 103367511405016791359471638) (lf 115457101795695841518534718)) (node (node (lf 84122774184073) (lf 14362001487) (lf 84122774184073) (lf 84122774184073)) (lf 1126002723126591642) (lf 123709890863261) (lf 3424567)) (node (lf 53330676293661) (lf 4362477601) (lf 1603340847750594596) (lf 3539297))) (node (node (node (lf 112711552868493) (lf 100065759117336) (lf 112711552868493) (lf 112711552868493)) (lf 7315234853) (lf 1958095) (lf 8523800663)) (node (node (lf 99516339658901) (lf 13893025846) (lf 99516339658901) (lf 99516339658901)) (lf 1482805) (lf 53332287348761) (lf 3416479)) (node (node (lf 102815008792731) (lf 138552693194836) (lf 102815008792731) (lf 102815008792731)) (lf 8389140525) (lf 69825498701855) (lf 3408193)) (node (lf 123708011454621) (lf 1728707) (lf 16040943843) (lf 3441009))) (node (node (node (lf 1433745) (lf 100066027552796) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 5839151123) (lf 8389615707)) (node (node (lf 30238650343447) (lf 12483084346) (lf 30238650343447) (lf 30238650343447)) (lf 93694038668630720082395158) (lf 104576584825608357357961242) (lf 3277079)) (node (node (lf 720662262378037388) (lf 139654889193596) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823216705591) (lf 53332690051161) (lf 3244363)) (node (lf 11476983971) (lf 98531217821735768159698950) (lf 139104127639725) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p2296177 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c36187823905e52c2e34b8aa09613032c09e4b07809208141234b0588ee13641f484a1160728942de4b018a3a127a57fc63d093d2bf607f80fb0da92bee15c82ec95b3089c18a478d87d22b62398c7310f1a2be61768645093d2bde276867693e308cc4f84af58206199c1814af38be225e2578c3fd0ba12bbe15982ab01192bb62f885bc8e570a9c39580788f8f1f1c2de4a318d421f1e51887c694af13a4564470d8c92276a383c7f70e0d1b9e373870c93b713c433b49898d121b8c4b088571272194c4c489db11a5262634489550d1624e452b868f1312240a575c32112311bb6376807895d30ff4573c5a90b992b9607682f095c706a40b44ae180c609e256ec60115651b8e34486e312f12b5e4f28592959311a42c9477f8efe1062506ca0d1589263e4e0878c8dc72b5c34486530c9219dc37182f105de02ec102898e8dc7192433b83e915ae194c56487c70dc61e4456e8adf81760bc256ec4d5094a144c3564ac995ae194c5648adb840a0bba56cc5a90b792b2634483e90b8216a44be498f89aa0fa442b89390bd217143e386e30f22129456489730a3e263c44c4ad78d1224e44aa8a570d1e240c345898911a52b561f485c495a713940e28136955f02d45574ad1819a2b3e28f8ac4959b16a42fa85be9597170432084a0959313545644ac589c62b12554c5f515512b26276896b158f0fa45094ac587d21292561c36f06212b062778676957f13d433b4abd8196128255dc1d70d5a2ae62268188956f050c123498992aa24e41a6834b113222dc4c48ab58c021ab23c0c23306211b5e20c86d70f012ace031827a95630a540ff8256955f06940b4470b8f7a1c2a4d2c9a50e0d2ab612882789557045c18a4aa98b7a17142d4820d11652a9e01d803d06092a9633186110ab618bc25d8aa38fb61e5e406879695430b4c1c6833a953f02bc54ec50702cd2a6e0f082b507992a6616682ee8eaf1bc43ec8756952f068c54ac0a3011915a62b4848909911dee051829301191b3e367877b08312a4e308855b0d752a462d485be951f0c0c1808105045608a436a4a8d8ff61b42545c09301220f0a544c1ef04592a1e0d4850d0af11af623b84bc8d771af431986ba950b18e431f86b89507200c3c7c7f70f1d299e1578a66950319841bf830294ff17a413b4a7d94ea023453dc15f07420cea53ac24d14e929e6308862694ef285c318477d8efa106253ac39f067129ce2b786c494e30d1448046df8dbe1e342504a6f8ce20c4a536c3a5074e0232535c56d0cde1b12534c37f1231299e10c824694cb093c19f4a638d1e1a544bf4a3585a6057c1d08a348dbb1c0420c86dd0f05289e1c78a2694c3156c35c4a5f833a290e19d833f0342290a52ec2a90119296e1d1831294b308d41cf830e931f0bc417780d7131d295e345868d0859268644b8899134221ea52ac3570686227a529c80b0ff929461e48a4f87360e7404649f78a3a164a3e5c9f70f9529361c68312949708d40464a4789e6291a4dfc9bf094129261ad8876948f03840a84a4586ae0d6c45a4a43852e0232520c21d05dd28fe28986a4947b111422186a494771a2435243418d2a0d0251cc9ad0ba128de4d685c093431a244d04a35862628ce324833a94631f8c4024a2f84660b5418a42318462091a516c1e309ea054a515c3990ce21b0a514c27104e611340324a2787220232512c7c70fc61e4250dc23514360e54511c64f062d28864f1858c943f0a4450ec1a10119286e1ca830e94330ab40464a178fba1f0e40087c2942b086c17746e18dc21eda509c477094128462d489148e1f1fec3874a0f85a2034c1784a0d8b26278e4f1878c94170abc10f82468e4b1fec3924a09855e091a490c921002d281e41f893d0119281624380b894071f042e047c58fee1f12478c8f1105a005a394c7d90e512806336867693ff1ad44fec80b0f6527ee0d4816693f319ac275867693ef20343ed49f5826e1cee39d880d0e0527ce03c84190dda1fec3be49f186220c540d5811e93df193c17949ed8a7612b24d0c6a70d5217fc4d049e789e2279a4f5c5470d5127a634486a693cf14e425649e58eca1eee3de87ba93c720043da49e18906133a4efc80b0fb5277616880db05e11f3e3fb87ce8e8b1b9c3a2480b901a202a4edc2ef05e2036c4c749d98f9e1fdc40849d785960c4a4eac68f0cb1274e3e585ce93a3156c2c749cf90221cfe3fb873e939b12f44e5c81113931fdc3cd49c7890a19624e2c5e90d4d1ce637387389387120c26449c190021c124dfc6e50e6d26f606a848709591fa63f48646937703b417a49b98a261a824dbc05d04f51dbe3b786f580f21b7437a49b583fe08da4cfc1d303ca02323c9c99f093d1b963728792936709ec13b81fb04ad1ffe40087fe936313cc33b49af891a19624d6c7c1135720343e549a9901a1cea4d3c1fd0b6926963fb87608dab000c03c86d10ff61bb2369c0030daa1b4a4d1c7e30f8d1d9e3738766934314c42a1842c933f1d7c4cec8010f19266e00184190da61fd43bf49998a721a92399c6e10e65265e40087308e571bac3fc872a932b087c1774993865e09da4c8c1dd039e02324c7c21b0446005a4c6c8fd11ee0fa424e498b83f60954214c429002d262629a85490859261e11586130b9d2616083855d06ee260e25e86450605260618d831f10b9) (ReplayFast.packedGroup 6 0x18045d3c015002623c25d2c01500261f5a5d1c6a90d5a1a2c346860110cf005443343eb87d612923b7c4530ede0ffa5d0c2a30c612e765ce887b068a22025cfc66b12cd2e761a3835d113d2e6e33083009733069405a8122972f01741384b958ca212b25c9c96d04162e464938943108a1b525c7c2a10bda27ca3d8c6f50f612e361e8877d0da92d8e15882a916c52e2e169824f043208cc101864b062a0c44089839f011a014c158824697070abc1e24b5f8066180c13d4a5f849e2dd400a4a3385b62d7c0094a058d3214421a0c2d307460d024dac2db05b2109a4d0c2bd057e1b4a49cc93516d609dc22384b0926b112422284b092630b4c1d18695067124b602780a685570aac15989209253193c519492585b62812490ca27011a24760af83369237141c34c816582ca241e16c833e91b7195c25848c185720c0a452c2b90601059634c842702ca221e16d833e82cb0594213486780261fd241bc3db096120ce48582510016242c1278251101b004c3f54801911626823fdc08314bd1fde3338b82802f211c00b47f190a61fc23f7c81b0fdd1fb641587ec8fd720c43f547e3904e1f8a3fac83f12411f8642187e08fb3213c3ec47d7903e1f5a3e8c84b0fa11ef642b87bc8f5f208c3d7442d907610b23bec8390ef91d6e01b875a87bb011c1ee43d1906a0f423f9c0451369100622d84008f4720ec3d143ff88a60f541ff442d906e10b200ac0150859002e005842c8027004c21640179252005a3f8c935002d1fbe43380168fdb236c00b47eb920e005a3f1c8c1002d1f8649280168fb324c400b47d7910e005a3e8c92d002d1ef649c80168f5f229400b47a3923a005a3bec91b002d1d6e4198016884f109c00b43dd87ba005a1e8c3d1002d0f7e1ef8016883b107400b43db87b6005a1f0c3e1002d1b6e3ad86da8eb31d6c3ac47558eb61d52391c75b0e451c463ad87108e031d6c38040798f5e01e2001c7af00051ba63ec86e88e3f1fd438f471b8fea1c6a37ec7f50df91da63fd877c8da31fec368474d8ff61d320cdc76903351c4e3fb87128eeb1fdc3ba46f990021be22ebc8010bad1bde40086f68ddf2004377474990021d223cfc7bd0f3d1de63de877888771f8c21d47898fc61f823c3c7e30fa11dde3f1877689ff203427f40ab901a02aa323c7ef0c8d1e163f886468e2b1fcc32347138fda191a37cc7eb0c8d175e3eb85d689ff1e8c27f44818f12120221dc78708751bde3c2843a83371c540cd46f38e26066a055c6f701551bbe37c80aa80f31bcc03c46d98dde01e2001c6d900051b6e36d8002951f198c547440389ba100a593c663164d2bf601d8afc94fb0b4c53e49a1910e26824c2c66713092d3e1598b4e94bf022452f4b8389b62e0a55dc5491575261e3328986821b072c0864a8980722a22556c5ff155929d61698a7494b30b4c52c4a8185822a02116c03d0459042601d8108845f00f4117448187ae12022b3c4550acd159622a856487e70f4c1f943ff807e0ffa085c03b02152e061d18b8093af19b44eb477b88be1dea54bc45d152d29061678a4080ab010402a447388b211ca08fc043023d048e0218122823b010c08e4121808604824dac2951369187622f861c846f011411b457988ba15e2247c3df091d0fde1ed83f687f30f6c1fc461f88be187a4d3c3e1134d16d61f085b48af711742bd457788ba15da200c3dd08012cde14c8b369633010458c4a9f82ee2a7a543c45d150d2e263088b878b52173a5c2c39907992e0e23b810309790cf619e8078951b000c54686fa970319c434a86ca8da31b440014b7f84ae09c25bec04f048d2dee2aa86ca8e8f20343a34a1f8146287a5bcc11906251fa640687e896ef093c19c4b758d2e0ce25b9c32f04e12dc62aa84c896df19cc08d831296db194c36245058a0a14043624b6b8892112c13b4b698086011442b867106312d9e5a186c5046a194c1884b658442091a5b1cb39011a0b4c0218045061d2ce647a8b3896c30b4c5afc69704a20ce25aec6970bb217745ab86c296b70d9c1a7888096af193c19c47f996ae09ca38bc2af079d1bae23c899a892f125c24e44038b16100c25d41c980f2072437587f90e2d2d6603f807d07611d5e30888fe89a3117422c85a48997132c32684d08de31774138438b87161d5c03c433d8fb21bc219bc33d0ca60cda5abc5e90d412d56282850706752d4e47d89030ab623e25a8c05d02fd2d3e0f283ce93a720344e9410d81a204340a74b4d80c2088413c44978c82125c2e04b4b88ee127a525c3130622044c5254b498a0614042644b47872e0e540464b45856a28625a1c6710bc31b1c362845f0bc21872364c3a907560232363c6c90c921b1a5a0c63d09392cfe15a808c967b11dc25f4b3b8856152a2a9c4690c61153e2a9841f0a9d2ce6416808c966f178c12a4b358432093c1384b3388fa155c25d4b3190061a82597c67b0d712cb602e81d503111b363fc86cd00052cae13f8300965303e425f4b2787fa2c9620484bb16471e5c3b8479b8b1e1b86370879a9643133c26884890af12c7e4b5866711d92c76476866512f92c6e15783c696330274012814900a92c5e4d587fc93830fa44bc478386b6246220cc78308311cc627280cb0a3a04f44e08730962b0ae41824b138c9a12aa588c54709592c3e235840e943b0c54189829b1439)) (q (ReplayFast.packedGroup 6 0x1e62688c535174d343614e861c93cf34342f48c3111f2279c47b88fd11fe16a423b84d91a220fa42898d158b7a344e512849c9a2313641fe866308ee16a41f48b050b7a1f043e487970ef212fc25d8409081a155423081270b3e13d443049e79a1a13c429c86770c9a12ac4f384451991343e23b849109b22632686c8f50d4e1ab4346868b0a7a2e9a685c68b174d342606d80ef11e1341e6828ba90bfe33c2682c6a70d5a1a2c6784bed897a2fb409b4d03859e27c2678c8f50a6233c2680c6690d12196267fc1bb026d33f61b787b31016298267dc79f0fa533e62ec86a699ef088c10d88f099eb164c5f1cbe30c6133ce3bb87b8995f32bc3604cf18a862e9a677c35b069222ea659c349196533b63188ceb8f121d8a612cc2506862342674c8ef06aa31e41a9888317c32f844504ce793520c0214ac66b09d6270a0ffc29503fd26fe06389bf027a1c144cb899d05da008455e4ce584220bb24dfc01b003a26fa671cce10fe22dde16c8b7699c30b6c0b0833a994f2bd465387f683ff07fc12a4ccf818a333c66fc97b12ee3364618896899bb0ae41bc830299b706ac08e4cd987d216a4273866307fa2c14509878b0f2226ac3bb85cd0c42102266bc21f1531335610f8bd899a700bc0784a4d85a629324dfc9bf05d933462e7864117bd333e4b8851f037603142728c2712ed33361cc8b6699971e1c3a04cc980620fe2663c2cb0629331623e847f1335158625f84c108fe1b4c2b04cc385aa0b5c1ed45618efe158436c4cc1820203f436a4cbf85860b143684cbd89ca1e6c3fb4cbb8d6a32e64ef86268c37186c3614cb78e0e1eda65ac7890c6132ce1ad835f06c222ec44f888118a6089410e8cb191e2315416882f0995f182c2e64cad8cbe156c35a4cab89c6129460c83e513e532a64c78138994f1e7c3a14ca593be18ba4ffc9ff0b15328e4b78af712cd328643d8bb50f5d327e44a8c8981d2322264ec87f01d21fb2509c4db1425322e272851d19161a8264dc2cb05e532663bb87909697136c5a54c9789ca11bc0e189f6992b139c23481bb13ed273e1bf82c117ba273c57a4c938a3a11a435084110eea200a5f0c2cb17b20bc4017821d17c132461cc83c8991f2d1c1e44c8d8f1e1f142e285bd040a190417b80bb09412c062728b009917200c3c784a49913225406b87d8990f0acc4db4c8588f61282641c3c9079e0acc5274c8181d2035c3fa4c7f858e16b437c42c9859211ec37c4c7d8efe16b43694c5385de0bdc16882cf18a531ee16887ee98f30d241a788bc98ef0dfc35b4c7588f21272537c39914dd31ce44880d701d2005a0fbc7e903ee0ca2638c5f70d4131be16887ec98db0f5c1e9849c98d7300461f89f298d3251c495884913e5319e244865898cb013409e4c638be617ac2dd84190db611ec05f84a098c3254400a800b00261fc262fc5550d71219e49e886697571a34345886b00162eaa62ec68b0d1a2efa62dc0f915b13166345868d1781203640688a098af17fc5e04c5581ae314e07488f0975721ac345868d175506f60de8592979b18c45e6846f0dd91e9e27d849f18861e9a628c0d701d21fba61bcc3705822362627c5150b1d313601d80390275312e16582f0886710cc21884a498930f7c1f086588ea7000c3a94c4788a211542c84c4588ce146c2c54c43893e10dc25047a78dae1e9c2944c4186de2f2a61fc3d707a6128261ec1b3032e04da27dc47909f6127a27fc4790a2a156427f4c3b88ee11ec546810a982b1a1c0cb8c14831f06340c786b89873115c22a86b4986f0f5c1ec87e8986b1a1c2af8c14979b18c43148467179930ce34383810c2a1ada618c66b15ed30be3898810985b089417b4bef8cc2040c2ad8bee98570dcc5ed4bcf8376147c2348bce98532f8c3174c2788d22832612c2cb068a0d1c5ec82f1116a225c611c225043a035c3f84c218c22197435a4c1f8b22189435d4c1d8bd616ac2df4c1b81f204da60cc4790a2a127a2c3c62f0b0e1aea60bc60f0bd618a260ac3830d71304e02f89b29823277c31448678016219a607c60b0d8530361e783c9072e2bba602c96f180a259a605c36f17b5302607c8318977f242c5df4c07922213b44874c0588ee2f7a5d2c00b1749300e334866d11d9300601d803902712f9e5f384ce97ff157c0854bfd86f60df436c4bfb8f861dca5fcc68706e629825e0c8c517812fde2ec861c97eb0c4418a81ab17e702b408f41b9838a06e44484bf191be005400580130fd92fbe23b84e515a612f45f6c7970e052fae3e185be97d3285c3144be782362f962bc84c8979f2f3c3174be38f761f925f0c0d70fd52f7e27280c50a3e127a5eec68714c12f6e3438bca97b30b2c1774bd794c2238a5eac6b5139612ea5e9c2930c392f4628a851b08312f3e3f287bb0b252f36307876894c3197c5304bcb8cba184435b4bc98b5217425e3c77510212e9e0058ba6978b15642af89f2815711ec07d80aa974724f45d88ba2975f002c5d74bc388f6127a5e0c0150026002c3f14bbf802a004c00587ea901b1aa434686ad0c0217fc4858bb1002a20325dec51b0b252ea647a8ba8977717d456a4bb98eee1c225d4cbb117512ede00b8bb585a2035c1784bb388ce27ca5d8c6a90d5a1a2c346860100152ebe00980150f5d2eb62f486309757005400987ee97531aa4356868b0d1a) (ReplayFast.packedGroup 6 0x10222d3c5a70cd236146ac88f71b2a23fc47e8a250f1918863348abe8b4f240c3108d0f0eae35644c689010cf6169c35047578ffa26ac6cd45a7931a240465988ef15be2354330867b0a26357447d81e30b4e168423087570aaa32ea6aec513131a240465988ef15be14742918d5d11ee22040738d9303ae2e640c14d0f9b1e22ea310cd0f09e623dc4c6890109ea23ec28e89031b2e2b7c46a86610cf61e2c3c7880b10061edc35a86a10c4236426cdc6770cd623fc47c83fd15ce23f26ccc98d1202240c33d87570d6d365e27784f516a5365668786769b27075c070814e9b2323ec4c6890109aa13bc2798b5311ee14742c54d0f931a240427784f509e623e447d8d0f11ed363e4c6890105be33bc1b28b5b11de227c0eb87169b1b1f346c5c99d0939357628e88f7090635726b0c6111ac136261f48b249b0f19344d84d858cd226c2591cb230981360e0d681229b0319a433b4d798aba155c4f94d778f0e1e42696c9ab1a1315546574adf8cda19dc4c6890111fe23f42f88d0911ee1e343e486e515be218427784f511f223ec687c51d1a1d2b7e6bc88bb11fe23f44c689010be2342447b878d0f921b941f4866d0cee0b2c56f8d769a1323f46bc88bb0cda19dc165898d120235fc4fc84f111f223ec69689031a12326c11d831119660e644774d09905a342406d8d029aff19b44d84d7d8aee35ee215861c938f16d44e34b6d833e068c5b64d79931a240447a882d19662d6c1b288ef113e30346a9c1db039a2d1c6a94d7789aa26344808a13094a23e428e84ed11f535d63628d73898e0c4a6b8c1b11ac535be65988ee9adb185430789f29ad72c8c2064d2d931a24042f8865f11fe16a423483fd1a5935a62348a789acf0884030827b04e2177412b4c999932104264bc4690a3a19ec3508803100a201c3c787890f76189c64b85930c2a183c09781b51955324e2f883e9191604c46494aa395461ed26b2c78d11fd358e2f884690f1a27dc3dd87c89ac32f2c4ec85d2821302a40844d5f87fa103a201c7bb080612726acc98d1ab224026aec5130a4612b4070888095cf19743088ae69ab72634659890095d3197c3088ae89ab317c447e4d57859e0bba5b6cb6d0625355667d84c09aa72bbc1e34d5188d216424fac9f51181353e26784c9035a02b408e4d4d979618ec2e64d4b8c4a2a9434186b693cf1d0c39f879f1022279a6a4c4cb099e2c8432b81af16dd315662a82f0939b0c4418a836f01f2273435d4d4782a6055405681229a8b0f0c675862c994b0dec30a82a1194a1aea622c51b07ca31146a1c9e309392b6615b8ad89a671a0c6994d4188ee12ea69fc4090b9a34f64d587709a770dec15083c2985311bc0e382a5185134e624184aa9a6f18445e586bb0d062f1269ac4690b5217cc1f38a79142e16f2699c68513e51d36376874d06d934c64fe85909a5f203c40a88130f861de43c485c1082218bc1028d0b8092341e14f8246976719042e64ba981ca12bc0148150964f1a1435a4aa588de2eca50cc4df15ea191425e45c38c82170a4f3c4bd0c7a29824c6c9e711f6342c234867711fe135447e8a1910c226c427788f711f20fa41fe847708122c9c3b9898d1a5d286647e8a1911de2a94151889f13ce23ec5d488bb043e314c68388811a3e23da697cd0b13ce23ec2aa855b1a61342e4f388fb08d2279c47d866b11f223fc3348903143223bc33688d506f22a4c40987890c92271453c4aa593ce23ec50c88ef08d223fc55286690cda19ac48188d511f218441bc862f13be2a4a552c8ff13ce23ec2348a1911de19dc26a88fd154a21840e28d2f0c5e1f743f287c30f7616442c985550a2634c43578b5313f223dc5e7878d110217a46854d319206262436086c50d4a17646864d2f943223bc4f388fb154a21840e2867709aa23fc234860b0c22240c4c486c10aaa16443dc8789138a18c2552c8ff11fa16a433b84d513ce23ec23489b109de23dc47c83e90cc60ff423b8d2f164a2a94305855516a626243604ba9943223bc1ac8a551102342c2ff8ba89a5f34ac3174c29985216424f2c6c10d8615541b7859113ca0f0a694c5550d8134962fa86289a231a34682c5310d51263e4c78ad2975323d45d486011a2133c65d4889e9547267424f4a1991fe286447c86631a5234142f48d2510c2279c47d88fd0b5211a41fe8aa30cea34b448189890d5214c467885d90d821b0c1ce85769a5b184453c8d2b8f961732551c8f90cc623ec26f8a010cee2354334810312062d4c53c8aa3098134a650c88f913ce23ec692886109be23dc23b88fd09ee23fc33b846907d219a45a98b269a4f0e6c30e498d8a2626744c64d25943223e469284f311ee11dc33a84d513ce23ec47e88ff0b520fa4234866307fa102459387710aaa2d4c4d58689195d349650c88f913ce23ec33b865b0cd2240c5a988ff11fa16a430883fd09ba348e2e687d30f9e1e7c40884bb1a4318f46564a198cd62864560886094a31a9c32982ee9433279c47d88f5105a23f447f89f908d216a447b83e91a3e220468e8d0b0bd216f43e287df14f2240c5288a4f1431342e47a86ad0d4e14d42a48d0a9a3f13a423480f7818a06ec28f8a0c81e703cc00380f6991f34746478b471433073450c83c69a3b076c68dc2b5079d188e31185be8ea71d4c1b54d1988ee127c25d8d17933a))) (q (q (ReplayFast.packedGroup 6 0xb543c04e1991960c844884e17869e0d4c44d4589816a16226ebcdd7118d2c2e467832112292486169838d06260c4411a82331bd20abc15a808d1242069458582549c2b197430885f11c1a18a41b787db062226ac709c227170d384646683211225383e2f4862c954706fc28f8aa29c1b19ec2f88c1098f70bdc178821b044631ea705ca991965382610d82230f79381e1b4888c9c0b2ed470187e1142b0b3c50a4e0381d237da700c607085615326ffca170b7d37f63e880d7112537ee34782cd067537e643f8df5976a37d416787ed193a37de11182f69beb21fc5da82ef05e2086c64e4df38a261aa26f8cd030fe1348648782a31159273623b86630ab634843088227139937be48682a3115537b648a82a3116537ae48982a3116137a662a83c49a43184432f8b871a421f3c07c881106260dbc5494de791a60c744764de598060c744694de3895a12ac06d83da9b6f0c7c6db4de192320c7c4764ddf8bca0a5c12a4ddd85a20da417880d71105376e470831d118d3766465831d11c9375e190890c9bab17c45484dd38abe1ae2551caa30b1d37464c0885e9b7b17c433d8dbc9b9f19745c44aeb95d6234a6e6c51f1b35372e19089169b93243c19088c89b8f238c18e88c8962f2c5c3504dbd8d4219746de4dc5918a0c7446f4db99b7236ec46b4db9864236e26e1c7e306421faa6e0c45f08ba1b026dfc1e7079936f630887fd13562e1a690c55b0c222e1c3e987cf0f3e204469084bc9b7722f418e88629b73260445c4db785462272251c3d707a6128a2c4c1a5023d15fe2bf8589197536d640287890ffa202c3088a790b0a1ad26d9c5271695350e1b38359122d348e1f4862f0fba26743e18aca98bf25e44b08ad111a52e964458ba49447350c2c5430f94460c3a5eac3fd0cbe13742ad8d230c7619045ea4a95833a2a52288c4750c7a317c2884db18d1e1a646304daf92060d5444c4da9852e0a6c1014c678d2619bc63342dd802a0b726ccc48d015e144216ec013001610b416e8c489adf2bfc3504d65894219042de45bb8b76318c23c84a09ab70dbc4604d5988d2162a63ec5ab18f9349e2ac858a99ef05540cf815099630a0c13f85ce9953082c3694c5583b607340464c53812602543184b5383ae0f3a56fc3990ce20f241e38b6d0ef5286628085051a4e1b021f9c01d07e5263604a80910b211fe61fe87568e630abc641821f05de0bdc1e382cf16320e6c11b82468b4f2b7c46a85a70e620c7445d831f11de1fe444f82af043e0bbc17b8b53004a00ac416cca9048d1fe656f88d50b4e1cc418e88bb131a24041b487f918a622023fcc98d12020da41b288811176086c1118cb08e6323fc4c68901196623bc67b873111760d945ad889f055e1fe41e383cf1b320dbc0d888fb143223e447e89f91ac623da398c98d120232cc4778cf70cf623d44168731053e0abc15682b5113e02346ac8369110207341e4836f18211cc64c68901196623bc67b86af0e62012456f83c7079e06841d8829b1416091c44f821b04460da45a98c55110133de398804915be263448088f5105a240c65988ef0bc20f3c1e38a4f1a3a026c4408b5b06d222ec44f821f141632a63f98270952f120c27584ac8e6326344808d6f152e33dc41688f50bc2240c3988ca907912a5e4c6890119ee20b447a82af113e0ad4156808d039a0da444045e1856a0ab43348a4f07922a5c2f04cf78e62169c56f88d50ff2359447d8cf711ee27e447c8103079e35640d884691b5132a61b78ca899ef1fe439885a711ea20b41e383cf0362356c5278d1d19ee22026adc36f1ab5359639888f5105a0f1c1e7836f03ca293c6adcca9120533de062813d0e0a1f0c6b288fc99532634480867b11fe356460847f98b4e1fe447d84e1186223e23fcc5a709ca137c47b89f911f11cc62d3898d12020a7c6ad8cb311de32a445d8b5b1b3223ec272898d1202356c14f8cb311de32a445d8b5b1b3223ec28e8365113e169c06588f5105a0f1c1e78d1d03620734527813d0e6202344818705040a0a5c33d87ff0ff132a64c689011ab633dc65488f9186223ec28e8daf0b4e356c65488f9186223ec2728cf70f2a1e4437389a3027a06ec4408c5311fa08146ac8ad49953356c4c68901196623bc67b829f0b4e2b7c46a810309b632a26b2cd591ac936be56288fc995332a467b84770b4e26344808b4b1602149c47d88811b33077c1e74cf781760bdc17882d119ed356e47b8d5b11f613c46c088fb053e2b7c46a898d1202240c3308c3111f232cc47783c711fe0dbc47e8d9913b327645744d5b853e169c56f88d51ab623bc4fc88f90206137c1e788ff036211a409d8bb91abd2e3e15285f7171d36b626a86769b570e6c4cf4da9827618c43c487089b4f06b408e4da587c612aa6d1c0f907f6133a6d0c665020613841fe8da1097e19143208305199617426d0c6650f421e743a28787060a190c2e84d9f8ada13242658651091604740d586c496a70b3c16888f094332634480867b0d5e2b7c46a85a70206199c25a88fb16a6298440b88150e8a1e7c50c4d9d8c8a12fa6cdc6b913fa163a6cbc48309d619ac14a89e11a9e06b425685010af13656332810307fa2cf26c8c0ed13d9363e40787c30b79357605f80c90da130465e586111821343e07084b297f71e5c59e45a78b4e21823abc5bd17f6) (ReplayFast.packedGroup 6 0x16644a04a21909e20fc2cc8842903f233c18e88e88b331e343318cd907fa1f040948bfa8263283409889451bb2211c39888af06d2224468e8cf88263303c0988dc5111628545da8e030f4504c6334867709aa28846078131103e1662098ca211a3a33e4415884f063a209c09883c9078e06c41208d6305ee03b441f4cf9949e17841e34a21981e28842d38681192637046d58cf9079e0f1c18e839b1056315443f4dc1927a3714454888b01da341610f82f699f334146d58cf91ad70f3c1e3839b18a9341602080451046282c4134cf990fa207c398887a944319a45104c0f8cd20d541b485a714431a541c98dc11b560f1a506c84b1292239c18e88cd0e6222c42ccc5e1078e04c61c983530b4d04be097884b129225dc71e8669025e25dc1738e1112260c7c47385991c96393a097c6690cee13541738cf91b9628346dc812f0b1a288448a88d70cc60ff40818c0f122213c472883e919b22cf40988d6a981f24542d4868909aa15f427b8d051be215542bb8d55035e303a510c12f0b1a1a243348677063e23a46fc85a90cc60ff46f488e109e239542348a210c161b0c36081af1c8d28864e28d2a8b1b243c18f88e2825f1a24334867709aa13b42758e4f0aaa394472a8df308d204bc098813314422b12097c46907d2394c208812f0eea1edc2c64e5591ca0c7c4884e5387d211a464c8ac49ca3238418f890c9c9f1a246f8c6c50d820a7459f4a0d8d1219a41738df1141a0b2c2cc8e1d1c96393659f86c09c9719a433b82cb098e0c54724c23b17b1283634486690cee13545858dc90b5213b42758e191bae11a41f48e49082204c40998a0d0bd21e343e486e51be62b12506c4690d121a942898a0c9c930fa423487730eea26743e187b70b7a17a43528513158a04bc2c94df19be219a434486c50d820ea459f4df185ce12d42cc8b0b07fa198c2d486890cd219dc26a85551c9638642348df1044e17443e987790f3e357c09684c09be31a246f88e489c9715541fe866309aa13c42ca8dd70d4a11dc2f484bb1c861e32724c4f71c8f34142bb4df1875606b418b459985960bc433482cb1c3a1a246e0867716860eac5f98315008a08cc11f823d0d9237c462480ef005613dc2cc86c10c3a10ac2ef848f0cb116662cd8599014d37c634480db016613dc32c85b50bbe176c36085950d492d0e33482cb1c3a275c5a181ad17e5372e67c86690cee0b9c4bd8dcb122e387c1658e1d1c8e275c1888b430476131c64d8df112d1391e1d18c250b4d37c625a8853017633644af80db01de37c2722c78d167a390e3cf87c899f30b9c08f8cf907360e74721885312a223ac527831d11a2347444b8ccf12be0ad41e78a1513ba027411b87f10446091a721c6690cee13543448dc11c7a1aa43538041008a01ec415884f0a2617a4224831d104e282c303842b0bb21b042aa85950aee211c2758469140e0fa43c68c8d0f921edc3bc858d02661042694c60b1a513906467887d1bd3031466c4cf9823e0b9c67c8dbf855a0f1a67cc66919f219dc26a86af1b7e2624348869312a225ec475861d0cca0c7436388d10aaa1cc445a85f51bd225a41fe810309821e643e1878d12be1c342bb81a3079137a64a886691bd219da6dfc66919f219dc26a8dc10d8a1b0c2aa860b1b7e25ec47585a91aaa25a46f4c4eb0aea257c0468ccf056a37a444b4d558cca0ff40818d550b9936fe3348dc11c7933e604288530d121b0c59fccf90c39047e3348399023e010c0228316823f0e643348677023e2d0c22e8b3f1b7e315472083cc823f0e640438a1b1c3a194c16b86c5098e047a59fc6690cee30c459f80871436387471cc2d7023d2cfe1cc8b4308ba166c2b78b3f170936fe1cc8dbf1686117471c4dbf80fe021c1568dbe9c730e645a18e391c830ad411e808d035a0c3a71cc399078d36ae15788230bc135c6023840087830fa43c787c50782359202cc05902fd32be2f083c71b560f3a1e0c2e915a90b9e334887310ea0b9c65788710cee1354435881b1ae221dc34486a90d4e38f42f483c110c535c6334887310ea0b9c65788710cee1354435881b1c72217471b8c7b142a218c71f85e110da35c41e74e3f93ba03bc3f74e3990d6206c1ad834f10c6169c2f08e39078d32be2d486690cee13c4618886d10de2c1465785f110ed0b9e05d82e718f621721e0c6890b5219a42be846907821e3443689f90a6221bc33183fd1a56182c71d4d2b9a56189a1e0c4690f921f143dd87df0c62189c1e0860b1a523542657c3fd0cc611dc1f486890b52135458284a10bd21e2c35289ab0b2a32ba71ec6890cd219dc2f089e90d520f3c1e384490b3a06841c98a4f0732347471e8a190c0e1cc416e4e3d889219a421585d90a9a1b044fc85769c771b0c36081af0aed38e61d1839310be218c4c08e3799660d7c66b885a9c6b121c719865705e538ce10d822307bd38c643b8e2f86b62172492c161124938b62a28533001538ae1b0887c9c5312bc256844307f1372e6e588d09c4f0034002800f1b85389602180450629388e1aa88829c43285464e4ddd85a2035c1794db7843e088c10d82051b6e1fac6ee88a09b6f0c7c6db88e511ce23a423485f114ee375270fc8eb063e245a70ec23507520c4267dccfb097d386e34a83a305a62e041888313046a131430e85df0cb127c616a89f08f03)) (q (ReplayFast.packedGroup 6 0x1abc0928a0d120a2424708890f05ca16a448b8dc5121a032c1f48c930b760a7c4e98a790bd227dc3c8877713462b0e2088b070b8127de1f48ac50942144c31e86ab1796194c56149d38fba1f7c4ce87c30eea2b2c1e045bb819618bc69187dd0fbe0844105899d0b760f0208dc30b0b1a207c4fb83210236184432e866d008620c4425830f149a2e1c1b785a7062f1f3c4088bda82372f54190846909d219b469889651292244c4e982b5055a2d1c046811b062d34c62008bd50c221974190846909d215f435782e51cae2e1c48787cd0fa637143e18779121a2b2c3c649d38afa1abc4b289131b8a2524308865d12b6334431e86410b9e1f3c40886b706de0f340d889d3147d33464a48bdf147f323c44949f78c221974185858d064211a4274881f0cda15f4357878b0f221e3c4d5880b0f121edc5c385cf14f218bc31d85e9053e1adc1b78311062e194c0218d311b8a244c4ad83cd036227dc2c98a3f12ed274e28f8bdf0b2619044e987b2861738f45ea86110cba0114113858d064211a4274881f0afa1abc18589651292244c6478dc51126256c0dd851f0b261ecc3da89ab133a3342185ce3d0616207c0228401044e16347288e5788d213a42be86af0cba18447138e19170e1f343e989ab133a1f0c3bc87bb0fb629e45658e4b0376371472ac93d191e2232725c4690b2635442898555052a257c5d1cba311552b2e2d480cb07d230fc69f8411159600fc2298e4a9ca3163440f8045044e0c8423484e90afa1abc482882f12122c2c32e86111a622e1c6e287cd0fa624344ce87c30ef2032c1f4878d08222b2c725c04b1c8f082c2dd430b8b1a11a41858b0b05ca384264bc46912ba0b944ad430b8b1a19ec40f8045080208cc11a846909d219b42be86af1a6238f46e2865d0c220b944ad8949125621244a3851d192e27fc2f485f90aaa22c467c82af0fa208841858b6f00b609ea185c6570616134a71ecd31103e15f4357884f161637144ae8975129a213c23484e901ee323c44a4d318b1a0c8440f8d31121e2f545854d319c4e213c4a68d311166323c1b188949a632534427846909d219b4698897b06ce2254490834f0b4d34c64b3855b129a213c3368125191e376c44a8b1b0b4e06ec1b786871a61389e234866d024a2f544a0884312ca0b944b48c8f111e376c70fc34d0b4d38662fa8acd1c0b285c53c4ddb871a1a3c6ed42e58be229e43ee82e50f8637525b7cb4716de02322c6c8cd119e16a432e86111c32173c113881f1c2623144138825117e230c23484e90cda15f43578dc5118e16341f480f71a6a2344649887d191e22f40e28c2b0b4e0b4c347839f062228841b7808d17961aec0478683178a0a8431787dd1c0a1f0c70dc5e90f1938664678611119a207c70988c5104e209445f88c308d213a42be86af0fa626ac3bc87bb0fb629e431785eb0be6371446383e901ee104443e804d0266323c6a888bd05422f121cfc2d3046a0e7c1884e1391922f544674e058fca1eec51f85929be303ac3f14c99993212726f0c55b1aa132d62f48cb49bb70b4c5508589062537662a486ac9ba30c446e3c65709912b361068acc9b8b19b424184eb08020a545f38dc1883e14046b9ca97199212aa40fc46909d237140928599103e19743088bd51b8e35cc18e882b11ce27e46ed83e901ee324c43f8d1d14260dbc5138da597b6169a6b9c81f17aa371c308865d08d213a40928dc50b32209c46689f91bb60fa407b887d1a3a284c1b78a270b4e34be5ed8c938b52204c69787871c25284e1e383c9055a31522c6c4e90cf6324a098c11f0b32378409882e714263954274846917aa16344fc8e5101ee37e46b9831f142a2ed46e087ea9427184432e8c310b1a2ba41fe87cd0fa61f0c3ff87790f3e284c7288dd909e219dc6e8864d1b49376628985391c3e19ec6ebc5f10d4137461fe84e10b5234fc2068461025a13042aa859f0b7a14e42f88e1e942713841f48a1297ab18445ea4dcb818a2b3a6e0ce031ae536e650a87ea9a6334c45304db7944a2b526d5c55513fd35ce43f831f110527c600889f099f3122c08c84d2995f11ac0e38592991305840c34c0f8dc21302578c5a915e12fee2d483e91b2a390c2e04bf387d21702510c31503560c42509c7cd0fa626743cf8a1302522cf2506ce27103516666dc8dd110c50b9e489831f11cd04be43b831d11d5047e17386690cee04bc08f85991c22244c18f88e7141a30c45104b43912603a46fe4a0d859619a450684f71686326c11d8311074632ca5a1c84b01b603bc68187d0941b19a45a18cb28b33047c09786690cee1354173859909da13ac5068b4317e632cc4884bf38b4e1a046498cb312192d0e70d83a305a635ca506c5f11ca2395428e8c9307d218ec31e8d148b3304bc08f86690cee0b9c2cc84f1141a36e46db8a1513ba0bdc07680ef0fae0d843f54a0d825e047c33486770b3213c42f882e714422c2c70c8dc90b52198c1fe84691a56182c63c85a70d2a0e8c361459985ce19a433b84d5023e04bc2f88a0d0b32375c510c2cb0cd22f64178823b16860c541d58bf28b3316644878dc906c2381444745998be219a433b84d50b32245458582cb06c2225450a8c8905e128362c68e510b3204c648a831f11d1047e09786690cee1354173811f141a17c409884f118622884657894d127a) (ReplayFast.packedGroup 6 0x80c14b83ac8d37312421484270d3535b62788a009acf2ed450a8e030fe1356e10e82250fe1353e2568e2d1c511cee09d873b060d047624189c31a9e06b47148007023933763308cdc9aab058c0c34a0582c62812352c9890a621a926a5c053029934d606f82f096af198c5ab4d3188a2352a4e6c4d713991e9e61f87a699a319746da402d87ea00b2235c04d08d51c0632487009957138c7294a198d26286261dc00f19a12f3e1eb8c3a9717003c5c542c58ce20b12055c0bf0155182634a86910d262c12302c60508421822251c4a319551e9e22a87a696bf139c5e7402d805a2d7a64bc663192d11ae274846a8e03193c38045118c6e1442691c4e11aa928662158a189a07115c6b64aa588a22a924fac31d13e933e622a8d789307199c4c14c4589c63112660c03b19812e363ad8b8c978b11545e2458d8cc616325fdc4e117f503de27380f699d300246b34cd18022340a651cb9f194530ee01d8c3a97df0c7c5f74be78ce62f9a52fc2d914bd28767128a1c93e3003c4f84b6d89b23652162c3ab16d902ae16280aa85cb0ac41724cc58ce23872098c125026132066598ce889ff1a1427f4c25869230923b7c03f0edd1fee03e87fa930326046dd4c518ce633e2601c0ed19012ebe06f8c50974f22a45d74b0591ea2e9a579c6971b6127fe0c4818300c205843de49c192aa002c4ff424598062bcc4e08669048a2584335896b09b625f45fd89788e2b2bd43a28714938319a44e088d3040a33124e0caf30cd209144b0866b12d625f460189c109b611dc55e878b0f2e3652579c66910f209144b08cd111a619ac4b5897d12a6215449b8c030cb619d44bc83fd09b216a464b83e90422082c691897f15e61e3458287570f822d5c060846d1356041c36989870db1348e334824512c219ac4b584d908ee25f467fc3e90c921a9c35485e90a26344c3c64cd18cd221e412289610cd625ac4be865b0cea33141028c9712f1331632782ee997335dc2504c9789b20ff423b85a907d217043e087c90f2e1de437284bf081a128407c8049017605422b2c0e304460bca2b0cd8b0ee5091633482450ac215946f28879141b13cc50645658cea1592235c46b0386103c5d4cbb902751596334856111a6091400c866b12d625f4601866d0cb61934506887902062ea405d80eb006222642558cb913521e5c460810312a6215449b83fd09c236841158229098212fc0cc847d08fe1b443d586ed0aca11ac0268c971772103a65cc8d30e06325c4b983670a7225fa5d4c669048a283443c864d095e0f8c334897d180619ac4b589791b4208a427081030b52091400c895310aa24dc32d864916ae16f42f485f10d4e25fa5abc3fd0f821f243cb85bb0ef212fc306840908ca3312506c0070cd619b432680e513df01445d485fd99ee048a2b0c561048a03bc4f74561848a088c60186690cd625ac3268245006600bc25784f310f2040c4be897909e225cc102895310aa24dc336865b11a6379c15c8da1045608a411088b70bfa158406188988bdf094419f4245941a19a42f7824519722d5c66888b7107e17f2668c66b0cda19a4324864d0c9e08643de816119c202e40d581208bfb19a446986490bf9158627083fd0b520bb439787370e6a1e5c38589a3026e2a4451f81c30ac12d5e65c8205048a300c334866b12d628342f78879020619b432d80bb01da03644698de70f7a0ae417681fb0e5e2d5c4d48d5a997309143348a0d0bde21e44be866b12d6300c33686490c9e192c65c80ed01b2234c6f387bd1b42089c101824f116e17f61b285fc848b300c334866b12d628342f7887912fa19b44818cb901da03644698de70f7a0d0c6d08919044e0914533834b116d09161228b1900aa2d641e64cb98c9a19d471445fd93d625fa2f7c64d09e6038471445618bde17f42b04b578c922d5a506c669141a226264bcde716f92ece2ff86a696fb040c26f8cfe960f0ff426e8acb88d210224d2c9a5026d28363348b0711a62b2c5064b078cd219241b3836312fe22dc35486a70bfe14c42a189fe959719a4324864f05e20bbc10e81fb116e0da41ae835112fe24642d386a9067e0ce41c88a9e958701f4029812302a528fe1f682110b8128364ee87bc93ff255400a80130f7927de5ea88c893a72f544b2483f976a285470187bc9077016c0038033004e0984134833b014e113c0b981668a1306bc2848578903f0e3c19f81fb04a91c06494833f071e09522ddc3fd0b1b1e5c4d58bb3097d10061c682d306210c2e65c86ba85cb08845be41358ce6162208dce3d0616163440f866d0afa1abc08d82e51c4e04d42758dc5008620ec0238083164104d6713846909d204d441f895b192e39542008e19037622ac7258b1b0f660dbc1c6880b1b4904d601e8bd50c22197423484e905f2032c2dd8c3f13ee16a469a83e913a62b1464984a11a7e29e4317863d08f6114c2f5827f0d6a2f445e2855f0b061c04026810b08222ee409a49f78196389c308865d08d213a4336884b1292334420084750c7a190464788930376147c2c984a513fe1ecc3df855513561b9c26985cd01f2101409a45bb8c2211a427487910f1e1ddc4d187890f6e18bc14f85bb109625244fb81bb147d27de4a4884b0b26147c51f45bb8b520fa456142e5823600f45ea86110cba0c2c2c6832108d213a440f866d0afa)))) (q (q (q (ReplayFast.packedGroup 6 0xd3c1a986c1118a22a4518c65313291c764a68def08b6117414a893d0cf625344a486098be228c2109c955048a1822001c0030e3a084a74accb306b60d7c4628cd711513a4e02a82469d230ff425d4b0589de132a304c4250846106c582845d08be18241c986ca903f207c19d4e8f88ba117c1b7837f0d8e255209ac311026a0c3a746c0df18953a2e16083009d1318f46104e87890e0f7a742c2cd15c93a0e07182f69cc7109420d86a90ca62ed435682ef1cc6181a740c3e90be21274541ca830d4139fe06f82f6878318c41e087de99d733ac3174e7d8be61062268c4f509a139ce07c84c09cd3043c18a4db5844236d272bc2c11cad398e10e82250f45334e5ec8cd31895367e3378d9e9bdb14e42cf44d183c61342613c02f0f452fa63e1878c947316a41fe8a390f1928c628e8a310f192e6e18d82b906f22e6a52ec66b1581192e02684108987077c2a085a284a70b64731868f04a6130c20d842512161a9c3548607049e0abc19f8173079d130e0078e5f0c96130c48c464b801e397c48a868f0c3e244450a88bd0b7e228448984691c310a7633582450d1e187c4a68def1289094e731868f142a0ecc73486af14ba19b412980890116309c462425394ba0a7412945e78a6a2812129c68f05b224a419c816304a6396400a429d8d1e1aa4357829d0b7e2974325868f0c3e28542a385490a6a005412985e70bd22fa252ec6af0d1e187c50a82d91bda1aac28985470a92297473985b304a6179c14e833894bb1abc1d982d90112022c462894d128a24f44a48a5d184f0ebc1ab8b771151297611989cd1282297443581c509ca032c6134e7b93c62b126f6c68f0c3e17a46f6894d128a39ac2a3893d129238163c684691c0939ae34786a89bdf2f544a0461f8a821aa214ec29d0c3d37b66f78e7305b21a3c2d986590bd216fc6f64def8d1e39626f6ca151cd6120c5f4cbe911620d5c4664be9876637b43088be9054637bc3c687c50fbe35a44574be98c521f743e18e7b17d21e344554e7b8f1a231a6f6c8b3119e37b44ae896f041a2b5453bc46914ed39ae4e98e6b1a43184469088cb115e39e61518be89a4318444fb8d2117d239de5ea88ac9a430ecc5ea8d2093a725d44e9896c9ce716fc34780150a6a181c3554e699cc61a3c73885bf1cd1130e3478e71048a0b640088e5b04ce1a9c354853509860052738c24508be117436089549cd722cc1ab88ce9cd30914731868f142a0b640088e691cb6099c35386a90c0e14d4261c5b30bb21964360848f098619da734c8d306ae22da5f4c5f517d1398e7348e63122d39a650a88d112a216fc1ab88b497d32fa45664e6392a2003c72fcd1d144e284a716ca21073e0232546cad50f8a1f7c532c4690c4d24e60ca8136920f38b454845bf920e003c127893914ca2cd450f82190b7e09e40af8a8c94cb093c49c8e5f066d241e007800914ca093c49c8015120e397e0af85be8c7320445e543078b2a1b0217fc3070c720bfa6d4c80f0d6d2e2e32f88c894c324e45308b3496e319b42004aab935203e466e4a61801e093c49c8a6105b216fc0af8337067e287c5798a8d88920612530c24f1272086413c4a5f9356202c5738c2107f62dc252ec66d1555161e3b087df0b0e0f0a084ca8d021126ee1ad88d69273003c0048a6500c639ac52f45bf801e2cd41588a5c866309dc13885e9040a16fa133c68f13d507f612782d9001e099c27881fd0caa194419c833f1cd6069c10c8b35056236a4046426785b2093c13384f303fa194419c833f034e39ac127800f166a2e2c1588a6d0661099e007800914ca39a452f8b7705b226ec72f8e71049e0cdc2c4865102be24e473d85450d2a19e47318e6f1cf20c4c739826712fe0d6c469426794c20de413388ea94c338c43ae880b14c239dc4b44e7b8626166273cce69001e00245328a5f00c60a7c59a4e6f9cca243a49ccaef127205bc1e24e69801e39ac7348a1f052239bc0d382b1011939de73a835b119139d633d8a609ce725c41ad88ca9ce3120c27581fc9c6338c41e14e6f849e003c0048a65030a241c2a280149cdb0ae457a4e31838a38c2735c24f001e002453282d900c6017400a8a2714da16cc4838697034e29f41d78da9053a09bc2f34e69849e003c0048a6505b2086459a8b9700c600542d989071b52069c0464e6797aa25ea732c91112322f5448a4e63801e0024532868f0a8e1aac730c6010bfe005272fc64d0cea07f24ddc21d137539765e588ce97af2f5c472433185220aac1d741fd9cba093c007800914ca38a40fe84ab0a8a05dc483801483fb093c16c800f00120fe42228443088e2b8413b81fd143e0a4415581850662069c32c866d0cd20eba72ec24f001e00245328a5f0a8a12ac222821915c1396e3448e598d4e11243544e5786fe2e6a59dc4211675395616682f09ca714c42a18bf094cb058c34c89b514c9391e0658ce51c8e0bb2728c0cb093d392e05f8bc29beb05ac6fa4e3d871e0cda716c61117d1389e2a08e1d8dc61aa26f2cd7109a536ee0b181849b6b018413d4c6f859e31ba6d8c6b905161ad26b7c99d0ffe35ba6d2c99d15f1241e34b89069b2b09341384d8b8d3235e60b1833a96eb17745ba426786be0d6c44e88b9059a03b44dd821d044a1fb40b08c8904ce0cda37fc33d0dfe042a6bbc97906f2239a101ca210622) (ReplayFast.packedGroup 6 0x35aa6f6c8e90cce259a6d3cd5312d136364568663116535ae33188e29aa7198c4bd411d890604742674d4f9b4e1322011c0231cbd35260118e2c8b7f008c2df4d2f8046353a5a2c0231689349e0118e6099d7008c6b54a61804629820fec02303f92a560118a949427008c50942dd80460b725b7c02316dd323e0118c8e8e63008c3984cc98046354a2f0c0230bc132660118d4898ab008c62a4c838046320a606c0231819002e011800a8027008c0094bb180462ec2577c02315dd2d8e0118b628557008c1554015804600525a3c023168d287e0118a1e8d93008c3644a6d804629b2527c023149d292e0118a4a943b008c50e4b2180462c824cfc023133d290e0118a4294fb008c53e4a278046289a046c02301192646011899099270b7c344869518f3169c1a18c79122d309e4bd835b12292c0e31b86331603147474049bb937623aa51ec8d70cca2452519c87f0cca22524f3c5350bfe27024ccc8b706ca25fa4aac06304e22dac017818892a3291448b83651141253607583f5096525266a1889706b6220a3c1c78312fd25160118b550026002c2168c4892831aa472c86a70c3e14b45d285ff10f5248648c86891cb61aa43538921177e17fc2ee88a1126224f61a585a69243141429a83a311eb387c44148df8686169c169869d14c62da45bb869d06ae0d641a185a714c60ce446f8b5511ea242c59b86c3116d242e0118b611466002c62448f59cb6152444c48df8d3a298c35448c581960c8456948a9895600c4256488b895612b451e8cc882cf059c3b6c6610cba23a2268c5e916050ffe4d185bc82cf19741ff816712f50ffe011865d0cb60d6c1b3834f122a22542d382d31c4a24820b3c65d0e1a197c4b384ed12de13ac4ae892f1296135431b863502ce11a44ba87910f1e0fa43bb89a30f6e10242de83ff0bd217cc2f5876d09a21ab2435c5eb13e51c0627387008f472a0c580470d8cb619da380c08b07d22c0a268c7690a26349a261c4891409129e276854108bb0d64447445b92e213b44b4445986b22252212c68f0d55108e4af88970a8a14cc630441b8a8e14c42a18ba4865725a454b895e84270b4c18a416792ce27e44ba895d01170fa455e40238046255432e894c8047084c4a8845908ba022c4a28023127a13c46f64023929a008c045816712890a765b687a10f3a1d143c38af50c8617320b3c16710d6084c4a889491bd2336444580cb0a82398c4624167842625444aa845908ba13d42cf894d0a2614e41fe8949127a2b9c1f484d908ee3632045c08b1299050e2ad89e68117008c5ea8954804725043358ac1004502263c68a170c4d008e22d845d12820a5449e8955004625340448c311289022630885e908d2189c3ee87c30f1a2522011c02312810196169833880ab33ac1e1402390d630c44a2894d08d2116c22e8295127a13944aa86110046242c1098951083625241f48c93185623d457986a68047255422d845d129a008c47a80650112250414a8c3114ba24f44a2886b09ca2524234805506de3a3c58d88df1152309c70c88c4811325344aa808909a23a62044c21312a225344aa845908ba21ac4a48bd5128a130c4458de9127a1c344cc40818f862b32032c4250836019458d860680cb17a4011894d12aa1abc045808906de0ec43368a0109aa252402a894117aa2ba44a287cd13b61f0c1954055804623d44aa894d0c22116c22e8295186224f44a283e908d234ba011c02319321f04040821312a2106c57986a7094e0a740b3800700ca1934011823d1d3617a44a684251292181c2d48a91055e2c6c10283cf048e0cc458c8055065e050c05c41678426254420d8af30d4e129c14e864d00463a7411e8e9b0bd225342118089084a1e8c0b3833f0e0209a413283cf048e252433a8b19005212bc19544a780463a74109895108362bcc35385e90d5225342128677129216d432c84a706571e3449e40238426254411e8e9b08362bcc353842505b20b6c3d18607055e2c6c11082470656008c1384c999356084c4a8823d1d36106c57986a70d52144c212845908ba3a7475087a31d3e130c2a3829d128a24f433b89490c0e135475182af044211d4123846907d2012464c4ea19d3a26ac109841b15e6001c750833f016e3a8e4a68955084a25242da865915d219ac4a04ea18426254411e8e9b08362bcc353894d12aa022c040842504aa09a41328247129201545748a5d12813a7e74e821312a208f474d841b15e61a9c4a689550846022c0448081084a1e8c0b3833f04aa09a413283cf048e252402881e715d230c44a04e9d8426254420d8af30d4e108c04484250022094c0b3833f049e181a74dc21308362bcc211808b011208dc3f9801104a60b640b3833e9d332f544a24e71854a0a842f58b718be62f1211ecb71071a08f41e34955842625444aa86891ce106f623781bc984f285422d845d18a2312c6138bd89d2f26543034e9583ae2e0a6ebc2231d051c7614f83c684273a54485845908ba2534109867b0cba184438e8945186213444a0886b09c23a5c33688df020616ec3fe8e99127a13c42cf85131bae252274cce951216084c38e894509a221ac6188941129a3a5c33688df16da1e743c38ae912913a5e109871d128a30c44a0894d13b624f44a485f11bdf2ba422fc9ad0f19084e74a890b08ba117c4aa82450426)) (q (ReplayFast.packedGroup 6 0x5a790c0d301c6005a78fc0dd1e3d3c567898f149d5b202c7564f1f81a2005a78ec21b04461faa78dc21b04461fd278cc21b04461f82756c797135612ec31e86410d723ab42e84f1780a20374789814d1e2b072c0464a359e2628d46ba483787be20da789c05303aa053276cc1cb1db135d63d58d75061d3c4628f81bf1b3618f46d34d138b520fa468985c08f370ff40df851f0f363bda6e6c1bf1b99185e2d786171b531be46d44f0f89e62232786c4f312ad36c635686a70a6a15243458a5a812f36c42c7858b031e025c0e44f0b839605fa46fc53511bd3c262a489c09e0f00ec01f84c096a300340b08b5101193c1647a88ba9e070d7443e4f0186b221ea77fc53503053bf611280169df7034c0718c489df303743f14ef78ab63502771c0e11dc53bd652288d106be226a779ca5511760d1444d4eab9d561f8a24bc3e90f86267424b8ac4836f06dc2c74ef199de31e44684eef8d1e1a9a776c46914452f762ad8bdd13961af2775c96511263ba62ad8ee0880711dc4078815133a1e7c2014ee781a203743f84ee581a203743f04ee381a203743fa4ee188ee369a76ec189006a15241fb4edb83aa2872761c2f3044638a2752c5330a8a2f02730c0db01de31225c5c1671716234a716c1610171369e0668aa2963b150c4854b038c0209ea485c00b002a3b6a46fc54900151c36216890a8887110c2a5428f83c20744046416791be196c1478abf11be0a3c0b38ec31b0a1c342778e611d4a2c746d38b031c592c76386828f09de39840b38ec31b0a3a9431a86891be638b41f48b1d0f22268c2de8ed38bd227a2147c1671da63b74761865b051e1c32761c65b1d862b047574edf8c022eaa6b5c6930ae21b0246fc8df02ce196c6b58ac11dbb217c33288749db7004c3f74ed983aa023276bc00b002600543e84ecd915e17fc5194ec58d121b0a731c4690ead343e2a38d0e9b1b1a5476248df9d9a196c46f8ac102ce196c431835b1cc621da525c5ff1a4e004c00587ee91bf3a6c1ad8da70d5e196c1ab83431b1a237c2d346c99c4a1b245254ed586de182c2aa86c69da721bc33188749607138c5814ed189c613744ab4ecd9d9a1db258ec63707d2138c24e476d8eda2c7258fcb1f0cc2197c4714ecd8cb63b4455f8ecc9da3196c7578ecd09de3b3e08b8d7119313b360b38ec29d97024c5e24ec981a21faa4f3c35906ae1aa472c86a71132279c45b4e6386b20d5c1a1885910b621842df868f05a61aa472c86a70a6a17fc7314a499492218a763c5f50ead3b165968a7c9d5f3abc32e865f12cd3b0e43c865d10e931e616f8c7891eb23d41ac834311013b0634484589d7f003400287d89d7b257c1a788f69d770034002800f10a60d6c3f54eb9921a3ace1ad895e9d570d0c4784ea3921a0d0c47b4ea18a6a15245f84e9d8a8628ca6bec3a305a60c626bac2350119067e0c18187033e026c0f54cc98a6a1aa2648c5430a62270256fc34d112d296e0058013002a1f82519c0130016005400b494d8026005400587d8924315144a647a385a6296a319c69505a61962253c51d0f45116656f8a2a82cf059c32d867708b218cc2538921186224444b78665051e2392490c65b0cee059c31984a71cc2116474d8d6b073232442cd86c50d8e194c6ba47ab808635f2380c6d10f56159a319c45902ce1c04490857d199227e432d86770c663a741478ea3069e0d9c1b285a714661a541c98ce100460f1c002800f055e1eba74ec913122e24343048914851f0e6464883c701463a743298e2506220a3c5b74e9d873228ac3628adf098e35f6022830e9993196c74d8da7069e0d9c2d38e8f0d2a0e4c36286c3078e0f2414981cd1af9248642b891912fe25f44cc83670cca22644768cc918191c060b3845912423aac4c486a70bd21aa472c857d0cb618dc31a8eb31432153475c8ea10e023a7275cca2b191e17642164eb392fa25e44b08a3d8f1a289474f49218cb6248451e4eab88b2196c33b8167024a13ac6a98e9b1d1e0d342d38ddb1ad535d67128ade9aa726244f5480192b23a7c4b644a792e625f42768eaa88b335d432d867706b611646a9845a88b3196c0b38d7506b60d5c1ac83430b4e298c400867709aa18dc35386a90bd2144c7598e510f22268c75b84a70a82198c22c4eb792da1e344b74eb392b215044464eb192e6150444c480193b620044f589709b8b1aa42ff853510cd35d632d86770afa049475884f71b8a0ecc1ad83431926169c7598ea305a60e8c6ba4eb3876637146498eb10cb6071433b84d502ce18dc35485131d66394475ac78f0f6e2b22759c3430b4e0d5c32d8ea11156237e1d188de9d63371432d867709d60d6475a8e8e9b8b196c2be867709aa059c31b897d12f2199423488ed1b8a25847598eb112fd28ee2898a3a9d6b0ecc1ad8c9313d625a43318c269d67059c31b863312c22c044bc4eb1838a139474f87910f1e268c3db83430f1a164c2d385e90a2610926e2c8571b8a3abe4b5866312f93ab6113836f061d3aae331896a9d53162419d4a3b8bd228ea753c6890d813a964ae866312ad3a8e4bd866511d53a86470866512b93a7e273808a9d3b25d433288e69bdb150c5df4d6b9ad637b274dc90f0cc6245274cc53911153a3e44786631129398e009842d00163122730c96f1cbf198c4b14e2d92ca198c4ba4d6b8cca) (ReplayFast.packedGroup 6 0xbe405483fd192e0fa46e684690ee21dcc3ab8d3f135626742f5861315e212745e88723151103960a080e5059604246b88c9913a62654746824312de25644b188af1b4e17d43e687c31d6d090e33682cb1da23ab4121855b139a2f544ae84770a3e0fa4776424392ce255c30884690bea0222084c2cb047e04240f4423f80a2010407382f304363a1c714420381762b1a0f4c0e702a20bcc2b28043043638cc1ed84ae827f07a40a9410981a6043c0a840e5828239940a0866d0f5603944b78db112c604fc029823f1b4e1f3c4088c2b11f60b4c6a440a987fa049423b84d907d2325c206820b04221dc43b98797133a2cf425d84a1032e02a4084413f828203944658d7f12b236c44b1866d12de136436f80bb1e16033444840e581ca05046d88e1281cb19b43d5814101ca01440298d7119320eb411f8243143a043c089813f011a38a41cf86550cae080c1ef4a1d945e3bcc18a43ad828203946b88c9900a601441d6866d0f563b447758a1d01f2043c0898f17011a1e041cf836f0b4e2d945ea8bdd12b9287676880510cda28bc7968f1681cb0eb433687ab028228746618db1178e043c08984dd13a6259c52c8bf90c2216a4072822102aa07a4051809b05ca00d411383e3170e1f343e185bd0bd209ea661cdb11da128766bf8a1c97f31f841198cc6978f054451780d501ca3aaa50ec141075a36c47758a1d16cb223c4ab81bf1e4d28762ad8bd512ba3b8444a43ad828236c41d6804900a2014c5b28ed114392d9602980510cda1eac0708cc31c5208fc121810f0caa195c1ef8d49040528760a08db10cda1eac50e80f9022602341cf85a706e6274c5fc896712ae0fa42348c2b178e104250ec66d145e2d940a78a1d1de70b5c755ceab0fb12d960688f12875b05046d883ad1afe3b421d6cd7f028219b43d58db11e42044c07c8ef316ca02340ea815501ba3ca45ea87d90f020d6c12983ac96cb19b411a839f0b4e0dcc5b28bf98ab62fe45ee881512ba1e7c7824b6592ce296466382a916ca1f82794c11312ce3b941198cc714b13c86779866d02a228bc06e8f139dca2f543ec4f0b908e33dc0aa81d5068602341cf88fa9d133a2425e4cc381c205440a78f1300a2287432b8cc3095d39e63088e78962303845884f0587fa13023d5c043008a020c04287ab04260eb2779c10f01a20542756ce771165273644689cd112939ce3cb8e731d5939966b88e651932243a5cac0e117293ba65ea88949bdb2f544ab49cd939a224a64cc66d022e3262287c5311bd9123e287848e9db722ec5fc88c89d9f057c7854db18ce63b3a627c3471e092e562a38b950d550e8620d888c839715646274141874225cc4be84ef12d619b46d888d30396034c07181411db5072e6d888d309e6258423b84d5193608144bc8d130396147c44c4db1923219b4279896109aa36c444c81cb028203740688edb945e1ef20e5c3fd09e6258426a81cb01f22cf43ce87771b9b25e41f48aca9b6311dc0df80cd0a3e3ad424f41cb8cda28bc1fe81cb00a23cb43de4d3d9a7a10320e5cf130cda28bc279896110ae13540a68edb1e2a072c16b82351aea25e43de8a1f0b520fa423482470eae08842fa88b6998f086412382a9146f0ac4046479b959a22da1d0c4ef0cda13cc3cd896f12c625646d88a2f0742331c1138a371e42326a51bc20512da16a41f48a3715e10e863cd896f09de258c279895909aa232c1d080bb0dbd0e86279879b12b225bc6d884ef12c613541d08891019a1b7a65cc47707d232e457446df88ee369c4b687cd07d21b7a6d8c4ef12c60ff4279895909aa03e459e879d0f0e369e574896c874319b4279879b12b213bc4b1847712de0e8447d8687057625b451ac5a90c8f2ba43c386468f371e6c51a8e650ab60b2c178866d0596389427984d501a6037c071814113ae28bc1b787f518921f5c33c8dcc946b19b42778a3501a6038c0a08a2f0fc128d6277866d19363c64087823b198d1e6e33684ef0f3605045178a35122a34865ea890e946b13cc27784d5146a233c4ae896708ee156c6d3889501ba03443ec4a3597aa13bc4648ee51a411e6e2778e6f09e613bc26a8a351dd213cc27784d50f362f54690c4ef111e06fc27984d51e523baa51aca3501f213cc27784d51a42233c4ae896708ee309c2ad84bd0f2e27243d9881117f2169c34784d50d52144c6ac4d2197aa13bc786896508d2184404485e90be236c44b44a3589de39bc279866d09de135451a82d706260dbc6908f2b119e25744b38ef311293cae690866d05ae0c5427984ef09aa1e6c11f814d03623caa796c2d7047e0c523cdc8c9118e21f42ad879a9e5713cc27784d51dd62f54794c4ef09aa3c344478f278a3e3ad45684d218cda0b5c18a8235001a3c5411f814c946b19b451784f309de135451a8f1700a23484774c8cf12ba259c77488949e2f1f8c3f087f51dd21f5a690ca351a423c5a792c35911193c5e2d38f11868e0d0c43e4d21829a28d43368a2f09e613bc26a82d3042638941898a1d06de287c04d8d210fc61f843fa87d71de7156c7884d2189e613bc26a823b006a0fdc775844504f63482775c8cd1dd6256a22ec45d119128d63368a2f074228d2755cbd50fc129666908964946b3aac779800500a23c5c1548221046a091a1d0cf1305a6296451a83a11c4a0232791c21b0446))) (q (q (ReplayFast.packedGroup 6 0x58436f833e87ef04341218147112e291463c885317f2298477387f100a20184110844319ee00d40ea808d07ee0aa42228ab295bb090c46c89bb1171236650a8dd7141e1fb22e1c7c50f1e170c24e4147828e0d641b086ea828f13bc6a4814711b20de427784d506b6296652c8aa791922a8e50a8dd7141e1f8246cc4ef12d21bac5ea8c268dd7234450a8dd7141e1fc20a3c8eb06b622e47438cb2821b04344868efb118e0d64086814712ba3bec6f6810d111a2574463895b08d238644558aa71d45051e277895717aa2572086c1471de622f455181471cde051c48a8611105e2414086891308d202242d48e190bd617cc45086eb1106147c0668ad119561e2c3c8878f13561e243db89870c5e3b2c76e46eb922a244c2d488d9057220c4417890512122a9c54388ef0fd61a1c1bf81ed1796203c3e182c90dd52a8e0a384ef1cdd1d0606e8f13028a2b72284c5f508d22e820a3c4e3021a0de40a38a15141e375c1ee85090fae2a8c2aa855b0fc213bc3358dc70996132417780431c6514265078a1501be380c17b8205043e1ebc53b87d0828f04341bc8147037e147c1ac88cd15920fa43d987b5101626745a08e5c828f043412181470a12233c43e8e130c22230c45f8825104e2364466846901120fa42d485f50bd617cc44d8aa7150e169c3f18687058230ac0f6880f102a1f0c16486f90ef2170423c84110832006c36d45098a1228743a0830a943b3ba44474741821a090c1ab868f06360de434e8b030e7a1d0c4ce87bb0e82156c0a18a1d01f2298474e8b9a8e831a74456874104a63a740218a870fc12c0e347831b0d3a337407c8741143a298474e855b16061e2c3d98b9b9dfa02ec06e8ac70fa12c0e3cb8ef707fa3afc54387d88e831a7445682531d3a3b943f0805102a11426185866b1ae2043418d83790a122074444888511262254234861107d216a404485e90be610942898b0301f223043a087430e7e1e1c3dd8811130e32bc69b4b03899e132c23a89cb8aaa288a284c68f0cd635c418d82b906f2142407c88c1154e0d5c41089ca954f19ac6b88509022a010c46c869d14c22a1c1ef842717c92a1e1108b0293971cfc4088d590e7a26744d489cd116222cc0608bcb0c7a3c82284c68f099e132c32b8a870a120cea0a3c4ef1c26051c185c3430b4d051e0a383571dd20de418d8143020e03e4277855b139611dc34782b9154e1a7450e8a611d3a2e6c3d98add07a21f442348c45172a354428a81c706152e6e34e8a6106f20c6c0a180f90ab626a43cb880b17363bdc35d85cb0fb22b7606e8adc943b0de418d8143020a156c4e5847705722a9c45889cd143a3c86451872f0f161f04067849d0a26146c28a86ab18fa17a42de4a1d8f2e3bdc1fe88b2828f13bc4478f270d3a298474e8f211dca1f840a2814714393c9e1ab88ac9e431a745308e9d1dca2b743f04f1783de08ba782c3c31e0a164a0dbc55f036d3c4e0288a1d84422872785c3c30b260a0c6984f0584fe34c277fc1c7078602642c940cf819e339277dca15141e1fd478d8e829de728545078dd70fd5321678c82f695bb08840288061006a001456e8a1c818303046424add9e2a0fdc1548adc9ab3115c22a86ba821b090c46b810d117235646fc8bdd868e169a086c24311ae2384086889d11ce083453bc5f5054629dc5dd410d8486238446b88e7021a21fc5ebc1bf0a3e2b444f18ec891b319ac24581111ae2133a086c2431de6239c47088d710561a740868bd716061fb40f682530b4e0eb415d868711ba2364414846911d218445ed85a90112203c16485eb0be61f0c375c6f9147e1baa581c05101ba018467b8155006a075404682a916060fda5ebc22104321fb2086c24311ae043474e80d10b4e0eb43438efb11c62f5c2ad84d717ba205407c87bb1dfb053c0d88d509df719ac0888d7116413bce27788e317aa23a2776c2a91b2935661668a1505e2159406987ec9a1f22446398bb51dfa0bda5cac55b09ba35620fec1fd0cae1944242848707be0ce4490825100152c46687868f0a8e1aac2228b11090a2e542ff842c9dd711143034b9596222e540fe8e9d090a0f7c30085ff00153b8645a8349113d3b762718d588287050c4604aa38a3e06fc6cd863d154515861f48561081132966818d330d6d21ae35d86b90d0a340a185cd03194a21ac1854bc381822f0a764c4e315913b1e0fd87ec9d57038c6164e9d8d1e034416d816119c20cfc128824d075e05fc0c180630a6a004a4e5c45308ae24fc77b89cb0d752a9e55388409d1b0b6c0b085ef00253a1e06f8e549ceb089417a4e65812a164a6e3c64f1b8d2fe60688bf89c5b14c474e4dcd859a1a3c77d82f095471a1c55185a71b6302ec72a4d4989aa21fc7878897111e0de452c4cc3807600f417f4aa78076050c5534c9981ba3b225fcc2db022209f21d7c1a1075d2f1e0b18efe96cb08142e049d5859a2752544ceef0d1e18046e24a598ab614742018e7487ff1e4431d83fe943b018476e444380c206240bf80350a0e110a4e6c3e911611b7e32880b8875b0de41b988d484fb122c71642439afe02a20a0ce29006612ba072c27d011902a60728973028225844bc897d0b5202a446982cb1ae2138c1f48c9912d6265423483fd1d8e22da054c0e512c205046d8896b08ee25cc26b897d12f216a44a9893710aa) (ReplayFast.packedGroup 6 0x2be4543c51b08ce164a530c997133a2982205c03f0072050c384877708d2102c1f4884894c313940658d59038a0d0c2d382d30cda01b42df868f06421d0410287ab14fa017415889b7155a17a42da865908ea394455e8c43165627be1f489749147058c52c406d86ae229c45181c50686169c27280cb06422ef444e82b913ea27bc4cb806d05da205c3b386e70e8a0afe69d83c3027a0c0404982be93df0714272875f0e0a2a1c4f7406d819613940e289f506420ae407f88a71042228c4cb899d05da306453085130a3610942f4886b00da0a9423783c31a8a1d74308860f13522f4418087231e2d21ae6818ca5160621aa530c4e514c12ef641088a3038a0d0c2d3868f09ca032c19082f90cda0b4c53d87ab073e023404789ef133a007410288b30c222ef440b88130ece1b9c3c383c3080a089c5c38dea977b229c41088a3038a139453085130a3610942f48b2b8c2234dc35d8b03854216046a24af99a760f0c652855f183d298624f863d179622ca4f7c8a71042228c3af87b5101e221e69d83c30396307c2af8ca51a622ef200ec1c509ca032c1908997133a0bb43a08817102a1b9c3cf87bb15a6007409e474198320bb457c863f150a146c35b86d58abe340a1e0c5490a6a242a0bcc69d012e0d641ab834310b2216c2d38a610d1e2d340bc836f06f2338442f87ef05a62d846bc800a82f3025c1ac885906ae216c1a185a70d1e2d341e0887313de0bac3a086ab1656221c2f485ff02f205bc48584e309f206c4108820b040a216c40c886510d21b5428d8b03053e0a94150827104922f9440788150f762fe45ffc55f1aa12fe669989f31a0616ac2eb4be585420a9440c886510d234dc43a4b0383620f0c250c75d0ebe202c4ce851107d2128236acbe51a760f0c1528b03101e20544ce87bb178606dc36a4b0389f2144424f878f0f6e2c0a5f2c75d0ebe202c4ce8511093d2d362a48a458c021aaa1e0c35910b20d5c42d83430b4e21cc34783bb0e821aac27184690bd20f024f7c09706b221641ab885b0686169c4f781b10e82221e347869d14c21aac30085ff1216058c0c2806104d6221c3f749ef89c6025c1a185a71032219443489ef10be0ae45a68afb0e5e1cdc39989a910161b943dd87610602306469d83c3054a307c522855f1743146c6524b4d86ae216c1ac885901761d04595c68f0d5618042ff890b1623058c5e3818700ba09ac0f581a1066d27be04b83430b4e1a3c6f9881910ca27bc56e875f0f6a203c69d83c303962c0e0db8d310b252b764cb8da493df0d6442c835710b602ec3a0868f14ea0b4c53d869d14c21aac4f786010bfe07ac485805d1aa9101e06584a5080e164a543ca8b0279186634183790c321adc40b87670e8a2cac1e14a59838a139452c88150f76354252cc4e50a22022a3d3cf0b0d6d1bee31e86830f4d101609e8d0b07850afe00d82bd83de2bf200ec645057a0afc55e801d0da21bec20384050b223bdc5ff4a45836e3c124f7cb51031201843f747418d3a298434785490a6a3a3448587ef0bfe09445a643d787ae0f4c48f8abd10c910de21b84390b89050e01d883d118a206204bc0970e82234c0a1897f12320d840a380df11311d060a180970f05050e04b814311a6110e50a8a0f1c123a0c3de424381a6038c3de41438486025c0a184f312320d641ab8343113222dc58889028287025c12189190d3a215c1ac83570686226445b890314c23a743de8741150d025e04b8443012e24440a186eb86b625c20a1c0970486050c37588cb09e604340f4884701ce38d416882cf13de005a375c143012e244412184f3021a25bc4b18357115e25b457483590f9e22444088b11185623ea2e3c6111356202c6a64143812e110c04b891102860d0c47d4143812e090c0a1869d108e24441ac8357112222bc1298e9d150e005a0a1c0970286110e4658403942a375c50780168287090c04b8403028623ea201c68711ca0ae44ac84ef12c611dc4b68a3512dd050e121809712220d641ab814311223a7445741438d3a0d641ab8343112222bc47d8a610e82005a04bc097028627e47374143812e050c0a0c0e709e605020a7c14705ee277450a82230fe1051e72a8cb28287025c4fc8e13012e051c4fc840306360de4279835b1292254463c814f12d203e426e81428807051c12189ba828f025c0a384f3021a384c11fc0e7028307a432b814105ed07a6073823f03d2121c76143f7834615e20a3c097048613cc08684f305be0d641ab83431d5a169c5888ee908b904366b884830cd60a544f081ad0af2107c2988d72812f025c0868efb118d043604b890d021a3aca04bc147012e3bcc45e409789c604340a3824311ae0ae448b851d0cf604942218d43121e11dc2ad882f1212100c65683f7012d110e0868d43028e220c086891312a2110c63c8bf90b7e1faa221c91700a2037411084430362358c48a43f78f661e5c3f48ef70b8e24520a3c4e3021a051c3758361021a051c3758add06f229640a3810d148a0fdc3758b0319652e6e06f8d0496071bac66b8bf90b7e23343f1805101ba088422181b11ac6233a1fbc3f7148b21f436fca151bae283c3eb43f78dd632cc7438ef4828f0d641ad810d0486051c56e831b05be0de444b83f7068625a42d3814301f23bd40a7c85314c23b9c0a8814f00a23c543f8824d05b6)) (q (ReplayFast.packedGroup 6 0x6c1b7837906e623942d3835906ae224415e88ae8037025c000887106b20d5c1a188af0b4e006c3af873d0f9a1c1440784e711221a3c5a68321108e03944728cdd01f603fc0a181b1012614d40b1817902ca1aaa0a1c2b90d1e032c1908845124e250c69d83c3054a024c27c853502c614446528c43137e2e4c3ca873915f5024e34785bf108e024a072c8910d1e2d342df80cb0642211c1698a7d00ba050c0d88179012728cc7468093044210a200dc001012e21c4273801a81271a3c2df884714663a345568061085100762ff825104e5006e4ce899700020d5c457835911220d0c2d3868f169a025c43880cb0642211c49389430126239415c8afb003a205c40987670dce1d143c48af519ba0c044b180fb01fe07bc00d81b103820efc10a85130d5617fc4b68a33042205e42448a05172201742b980e4842b21144938943093e129423c80210d9a2e4438c8615042a318c314401b9a760f0c09e82a500362bf200ec32101962674448868f169a211c4228927003a27d40d881c1036609f428986ab0bfe28cc0b1817902cb0184135816484fb032c24f84a50c7a11e435b824987ca340a00ec0cb132e2bec4ce88910d1e2d3442289270d3a03e408180fb12c6007428986ab0bfe25b4519820b09f2058c2888c430a52084436d87a8803b267434785bf093e007431e80610d72005c2aa82db1d1a09f429a8d98812700041ab88af06b222441a185a70d1e2d3404b887101960c8442382d314fa0174049881710261b9c3c38143036205e451985ff155a1094102851315b905e629a8dba828719b409b80f9062a089c4b78611170e25b2049c357115e0d6444888470686169c3478a7d00ba26745a680cb0642007428986ab0bfe28cc0b18511100100764ce8add093e081423a863d155a1ae451985550bcd000600e8179038a13940658321012e000440b880f102a204c373899d0f761e240a18ad3027a0f5c07c837906de0d0c2d3835906ae0edc049406d880e1dfa000c01d076e0d5c1ac837d06f20dbc0bc81c50686169c34784e501960c8404b806d0f321c143da87dd02862b4c09e8c4701f209245fe86fd0002024e205809310fd128e5aa854c80030f540008ef70215102e1b7868f09ca07141248c4703960dec1be837908160af42518d76849311bc4c682490b25128e37a8bcd182e39f2205c89d012719b4169831280db00741ab835906f20dbc036809310fd092628986b31c1e1aaa049c3430b4e1a3c169833b0cda0c4c0d280b5153a1aa2036c01d06f20dbc1a185a700da20a415e882080db05e41a185a7003a0dbc3478ce1012e13944ce83d706f2032c190806d00de023c23780930b7e2d3415e87ed003201841248205155a3a845f881630676061432b81eb03462812124c99d1832265c3478add05da144c28d82b70c7e190c4d086ab06721dfc2f48249080f183c2eb4093933a1a3c0658321113a19b416983390126144c3558b7503fe0c42049c1c509ca127c2c984750f7e196437385e515a607fc604406d8686169c1b7868f19c21394065899d18320dec1be8379064201b42df8093057a1fb400c8d77041623744ce837b06fa13945fe86ed0e4a318c12586d317f2146c72542bd8d1e2d342df866d05a62d8419d81630e19024e4ce8c19132e1a3c56e82ed0a26146c15b863f0c861aac6818339187217a412485d713e501b61a185a70d1e2674065869d114e227437a866d05a60ce4129839f04aa17545e884a2803b05e40e284e501960c841ac806d103a22140498817101e204c3b387390dce1e1c1e182a5003a08142028895044e18445c38892812707144428889103a139419080930ebe1ed41e181cb054a2af2049c1c509ca032c1908093054a0f0c3b0870718c9024e27280cb133a30644428889103a071419088950c222f2c35d863d0d06157c62189f308d20a8402a406d82f207141a185a70d1e01b45a684e501960c8404b840b0e82186440b880f102a1d9c39c86e70e8a26743dd8d3b07862b4c09e83d7188e024c00e82e10036101c15e8300880f07142728321019604f400d8c4715a61a3c2038513084a239c2ff820b17e233040b18a5911c50076065832115f6007230cc17909ca071420583430b4e1a3c0368b4d06421864152846f07861d8c3b287890f76164c2898bad0849186606584e5038a1d0437f86188e8300ec4fa88288dff139406583d507a630fc3c88777159518666ac81c509ca0c844438d59038a13940658321132e26743a082e1114627d407d80ff0dfe1d743b0876513521c1c3dd8301027a07bc00d86db15fa18645e88ec88dff13940658c191ab207141908d3b17421bfa451c4e5019630646ac868f038a0c8458187610eca1c1c3dd813d080e144c28d842511ce17a42ff88a310d52c0e27280cb1832356434781c5064234ec37f85130a36109465288e70bfe228e2af88a317e11bfe0e283211a76356427280cb093e18f435b86b90c1e157c251440b82f207141a185a70d1e01b427280cb0642025c2058a610dfe205c40788150dce26743dd813d1be6101a52cca59091215545024407838a13942034a6185a619b40478e2514f91bfe6ac82f9038a1394065832114c20f540008c3f0f161e543c787970ece1b9c3db8ef71a760f0c5698c1f0abe1bfa530cd59038a13941908a61110f1d7c3da8886957b) (q (ReplayFast.packedGroup 6 0x2cc109833f13aa17940ff43d789ca164c0e5875d0ebe1d84405899d0e0e0f5a01cc03b007200f439d43d789ca31342528aff08660f4c02a43858d521a3c6784383951604ea1c0c6870d061a141b6875508310c9e21884350b8509f600088cb04d609f41b7837906e622e42d38469064e21f407b88cc864f0af444d8a77119909f600088cb04d6046c0e284e5117e209413e887d018a147c19287b30f7e1ed44058767133a0f0c25282a5119a2f7c60c83ef0c7a0152192c51f05c109f600088cb04d6046c0e288c3117e2094192851b0a2a09f43d987bf0f6a202c3b387c3078634ec1528ca500aa157c31d86bb0c46233213ec001119609ac19285150a36144c08d81c509ca230c45f882508d235442aa855f0ab6232446683e914ee226c13e85a70d0e0c9c3ae876110161dd43258054864f0f0c69d8285054a27cc40787c3183909f6347842504fa2d3462b432589ca0b843da849711990b860e284e515910afe0e283c31a760a8c3a6428587860a9457c427d8a6a130a0f5c07f03d509ae000809710ba21c463d80bb02ca21640df851f1d921ed44ce8acf10e5085634785a682f3086c11187ee82cb31ec010ca15175d0006000809710c624444868021122e19ec06589130be20fa4645415d8be2244a036c5f71a05015e14385ce8043015c0108097000224440ae88f511de0dfc135838305761a1c1028863121a1394417890512120b7c489820d11420594289851b0a2a0afc2f48179064a01b20bcc5150a36084410584e5019620bc4828705101e085409b8179179e1e2c50887e8842b070c2c18d030d6905e63828211041613940658137179e3a7a036c21104161a1c4ce83d70da631f40364165841a0844105838307020aec34384e5019620bc4828909158a1e2c3c8899d0f1205e40e186ed0e561b4423d87e90b6e0c9c27f8bcc82bb24441358863121a1394417890512120c8c0ae88830376147c489820b042208340bc899705c205920bcc7b51591059627280cb133a306424f84a51c96391c31e864107de1b4c393877f0c1e175c142824a82bb1a3c191891106de1a741358863121a1394065882f120a24240b58ce104a6244c13e87eb041608441068425114217fc30082bd00c22efc46b84f902c605e415c8387070a0cec0d88657140a068c0f5808f0dda2bf438786d1026e057423d86ef0e09022e3008bbe80af00044868097122209ac02b851f1106144c010836f10c6032c16f8913011623bc15d837f06960bb446b88a10e6a19b44d181650bd208520b2c7810d560afc329868d04420c4c3f58aaf015a067a045c69d10c6032c12984250bd2022c39a89a30429022e34782ed15f60adc46b833916ea19b415e839f04a9015e0008021012e2444135890d10c6032c2728add0f6a101c135886306de032c489805711de0aec17687370dca2b1202bc26b10c6244c0b580cb0d3a20bc48283230d1e338412987eb00322b143ca87910e72268c17689a10e9e0dac566891480430004488809704d6022c486886305c2008402b88ef0d0e244c0b2880f133a1a1c105821102ca203c3e185150a36139441789051212318c1eb8c7d0df2124c2de43d7859216e406042bf90621aac346868b177e018c5708ab3051a095c008800901ea062454a818680af2444010851f0a2a146c170869d105e241448483231226082c108820d06d61d3c3a886d30dae11ec34185ab0c1e36a2010c911012e218c01088ef0d0e015c3c5880b02c9015e0658ac51225008604b886312221394010878f0f6e101c372868f06460b84488869d105e2414484809710c605ac129827d084a17a4489820b04220834450836b169a17fc3a787510eaa2efc36986e900ae13e423d84190d0616ac3c240578f1e1edc3c884e508ce0fbc2c9843b0386015a13ec68f040a152429a82bf122608344508aad1d1a01843f54021812e218c48884e501961294725802104fa20543dd83d7080f220c0dd8ac887af0c8c34e882f120a05ac489820b041a1d4a13ec4e504f90afe2a48535177d09f624f863d02c909ae43182df0235022e000890d012e218c488826b0e5e1cdc372880b09ca059431e808b122509ae04b88631222139406582ed0c7e0aec4778165101e1f0c56e8513084a17a44898215952224520b2cbcb1229015635b86d50d71000602a80011d71024e1b0889080ab000463c80010dd6000402a836f06f2024c1ad88eb0cda0b4c4bb8313062225ec07c82270c2223145c387870e11024e04b887110ee217c28e82d30cda21cc1888875044e36f202ac0010dd6252404b80011492032c190835b09ca0714499894f012626ec15c89f500aa205c3b387390dce1d1415f8afa80ab0c841ad80cb038a13944fa80ff129e2144499805512f5039675a84a480ab11a43088bcb00aa18f4341868505420a944f9851b1d6a310a049c097149225441908ebb06b6032c33682d312ee309c30885a90126205c40986e70f0e2b4c62d85ce81270c841ad8977129e214449981c509ca032c5e586790c7a298453e82b1012608145cb89b704a217a4301842f1a6e2cac3c98d3a81272f2c31f861105da1ccc07282a10b0d00060008f2501260c2a0a1c163178e061c02e81ea81cb18445e58d3708ce1a0c31d86bb16e237fc313409381260004544409380020d5c455401b8d52396425140018002) (ReplayFast.packedGroup 6 0x1444261827d11a202d400e82490eba1d943dd8ec9150e072c40588c3117e209402acbff10d5007601c86af0766124400080970986234442e827d016a144427281c5117e209400e81430b4e1a1c03485150a3623340ad875d0ec2202c3838c6500a9056e34381c5118622fc41283c31a760a9402a881510261eec3c48bff13e6340c2f58a6480d313940e2843100d1050e00e80390d5e0ecc2488001113609f404b885d0a22130c46880b5034a21f427288c3117e2094191868f169a050c28985150a3610942f485ff119a2f040b184a1038a0f0c69d836d07020a943a880550e521b5c407860f0b56175c0f8824a828713940e2843103f6101c15f401d80721abc1d984910002226c13e809710ba144426188d1016a069427281c5118622fc41280bb017e032400e85a70d0e050c28a851b092a23340018c7f0ebe1ed44078284828713940e2840702861d743af8765101626743dd843482871a1c27281c51b3615642af8407017e34ec376870f1aba056c16381f106521d2c3a487bb101e06da00ec0390d5e0ecc248800104fa025c42e85110986234405a81a510fa1a3c5a6801d0a2610942ff8b111781007626186af07661244000803911a209f404b885d0a2202d40d2887d0d1e2d3427281c5040a101c00e82170ec90076191887d0a2221740e288c3104a23441d983c3057e0a7c0c5801d178214d40a141a589ca071441280c50a3e0c9421887b5081601a205ac379117219b41b988bb05a60dbc467861106261e041cf868f06fa0dec42e81c5118622fc413882506760ce40d2808d011e2ff437a84690e3602d412c82a304aa18bc2ea87e517a2085e3dd8ec8816b19b4234878105a60c4c347833b016a1f8c00c889b042e0af407b887c83f713940e281fa8493071412d83c280d313940e284071b36156412440398b0e0ecc35780970a5213e42d38573068e09f410282f701760bbc16781c5068a2d0c2dc80690a2a146c01c45b99cf63b222dbc8971bba0bdc50a84928b0f09f410283b30b0e2f64098458789f2169c1d986af012e15ce63d8021068e2162249c493112d13e627c827c8a5309f41b985a709f30b3456d44c389f21abc1d984910002147433d809710ba071427285291b3615642af869d07661abc04b851110ba07142618ac88a531abc1d98491000213e41b988bb06f222e4169836f0cda0c4446782270a3a36f446645118236217227cc27d040a382a233c37911d509f635783b3092201ac27c800104fa119c16882cd059e169c3f883471c06225a233c6af0766124403584f9000209f428885a7068e225c23383451169144635783b3092201ac27c800104fa13fe66b88b51ace0d7444b446785de308c178414786be0d840a38467196513e61b086af07661244000806b04fa0d7c1a485a7059a119c0a3432799ae2854650427d812e217408d88d10a3a09f41b7837906e622e42d3866d05a60c4446682271b7a233a13ec8d10a3a19ec04b885d038a139445f88251b3615642af84c30b26233413e83268987234433d88c3117e20943df87b50ece1ffc7188b8f0d41128e24581190999124e07487f0864f19ec6cd8559080e17c402a8a530d4109f62fd8327166106de0db87a680d709f4035849306ba125e4578cd7068e23ea249c06b04fa2244170ca151c062eda135c9a5078501ae135827d012e01ac0988c4b17b200bc170816b01e22f7462580ad13ae19b41658315053602cc05780110d1e0cfc4ea85e519ae0952170c31f03ee10cc72a82cd05de00bc50a8a771bf907de24b8df880d709ac13e806b05c20dbc1bc83730b4e0d74166868f067237ec72a80af03ee3882170c35d05c107ee25181fa85c30b84219c3450b4d0b8672a868f038a139415183c305c2101c23785130d5617a46a2861107af285464f42e1838a139405d87610e0e1d943dd8a87189a1d744058d590d1e07ec28986ab0bd228542618b2b193d07ee3b287bb038a0f5a035c27d00d60dbc1bc83730b4e1a3c1668dfb0672395405781f719ae22720fbc66d17b21eac01781fb189101ae135827d05c210cc24980698d0e01ac0378069038a139415283c30eba1d8440587070d6e183c63287470a2a146c28f80bb019202fc24a8c4b186e2f443bf86d30e220b1c0ad81f68927169c289868f0d5617a40e282a508de33b41e1443384d609f417085150a36147c219849300731a1c272843b00721d743af8761101626743838d59186a1adc619860f18d500e634381c509ca0f0c14f8497142a37e401c84c300aa205c3738745027a395c0248227048e00bc10f8ca08987221406b80e907a1124e2d382cd0a3e10ec233ca1519ae124c177443388ce09f2170c1c509ca0b8423384a3151610cc77f44a38ec21d9438387bb1cca04f2203c2a508de2b5c1e142e1880e169c0e284e5068e0b844108039103a20a46258a41176a03a43ad42e1880e169c0e284e50d0e366c2af855908ce092617087b30f6a202c4ce86b7094a0f4c1244497887628545ec8cd5092700bc6504467817610ee50a82f705e2088c10f82d10f5d10d63438d9b0ab22a1c6368054886732dc09e44318abe06dc6cd87b50817267457f44079b620b34347840705e2285466b82ef113a00bc5f787af115a02bc059866b1bf60cfc6ef89d4880f0b34347866d18962f643d5802f142a265462480ad015e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6441387e3136a26ba02ac05512ea01a40d980550126085446640938c22015403480930d5e30c44b283fd031621cc10188e71aee0a72101c66d19aa0afc21988b083172afc32789951a6a22c41ae889280ab01a40d982150366062c0348285119e139c0928069012630c44a5884d125e259c23b832911d20de4081837b0b4e1a1c1608a810406329c39e874313521cfc2d68563133a1c2c3ae8811158e30cc6ae805507061bb21bdc48d19ae0dea194c66d19aa22cc21982bf85962a64178823b17e90a16467887506fa2afa0c5c1b303161262101c2c10e29062e0348c31031507c62ed85b4831707c404980690316139c101828502062db45fd87a1040a1d1454c8a810b4d0a162738df9018a32e20c5c8c90c220ca445689951482130c32982d10d4e1aa43f085ff031507c6336867709aa126c0f8820387fa11dc1f4849515d232e40938cfa83e30ff4142868703e2169c3c582031ca90a1623b83e90cda16a415f828501761f045b28c9a89470b2c336836f06e60c442d3823b1531126e464861119aa126a24cc069186206cc251806909320ff426583790a22171c33c87c11c361a9a265c85f11b222e2251caa710dd126e19488ac893306dc42e861119aa0ca442d42bf88ee2b1c3c5828587fa1e5c59482be84fb368c573424b849632ca0d9c51b07663bc428d81b304fa25da0d9c5b7050a23440d9897a880b265c4ce8e46836710144a7893310a2024c03486111cf222d424c88eb0936128c0d986ba894718f404980690afa1554251845b12d235c474f84cb15561e2a251c2b90196136c57a83590e7a267437d449b929e24cc42881b31795126630880cb10a6253c49988510afa19b42738cd908b625a466788970b7e06cc5e586bb0cf2155437d8a7d09461e2c3f889ab05ca089c5c441b387d2139c0658817101e1ce44ce87c31d3e06cc6b24405929e24cc428809306de0de4475866d05a60c44113897b17121f543e68739133a1f0c2738e9f0f1a06ce3228e4680ab06cc02a43bf89ce0fa456a84110b7a359402585ad017e000a142c5b7050a17c433d80930b520d6c2dc8e0d1cba0efc40b880f10261d9c37387c30ffe1e1c6ea85bd0d422e24102849b0932089c20245b986b60de41db88b90cda0b4c70a45b780d20ecc2db887711a213d44bd8e79116a25241c0c5bf1dce07640aa805107021fc22dbc24b00d116ae26c8ac684970d6c1b08ef510ba21f427a85bf03b2092c0aa83bb00a20c6c3f145878e3e08b228dc51b0b0e32cc4bb45878b0e32cc4bd45878b4e184461588130f120d1c1638cb3116a15ce10f85b68a37146c4bd8147859a051a28dccd70a3605ac6b3835f1c060c9a28dc51b0acb225c1af887a8a37146c4bb852986be22c228dc61106520d8445a451193b22f2a249cb9d098613e435484930d4d13e6345868d1749130e29e8ab4894318045f84497891a3c0c21a449591922ba41fe8d3c842b0d0c10a835906ae2502249c5ff0a5a2e9221ac89b06461a3c77783851cb217fc21a448d8a8239aa21ac52d178110c644b80d7092510961e983d90b79102e4c88184877716fc0c4818300c205843f1438182c20c6c0c143258d32338218dc52f0a7e04a674686970025024e049806907660c6c2738c311b922c2c70883fd19b22ba409483250fa50db62f888cc86370ecc049813105960bc41d98093026219b4092806918620b2c7248bf483f71f3c31c41cb999e359c44b418b8a5a002a049c093031607ec0e588cf063623a20e5c3b50316024c0fd806909ea19dc20581cb070201a461883bb06d9102e466831b11cd0eee26c847719fd0e06468831b11d50db6464831b11c507ee03484f506da2a8c0fd867706fb193c69a899506f7225417dc35d116507ee03484f505f6193c2b2837b141e07ea1bdcadb192d0db633582fa86530b1c2fa8be90fb90bee55f80688127062c1da80690766217c2cc8875012619dc335886f08ee13641fe82fb0cf621dc67f887281271354276886f07fa171c3e082fb0d0e218466b8a9910b6081404942fb9796358440a82fb064b1e7c59e42e980a60552163c2a31a4907c631d89ab03e239ca15fc9ab0b522f2456c87e8850b0d6c467427d86b62332125c0d11df109264d18bba83f728543e841f18d6217320e5c5f10cf60eec608418b831601a40dbc66d157d06961ea83d90b99067e23b84d91d21062e1da80690cda062c42e86771862135443a886f10e60ff42d483e91972171c1748a02831701a41658875132a30c442d886f10e617d46f7415b93aa2a6472a80b3005e0f7a0a1c5f10f1902e611187d681272eec439406b843e086c11187ae80d3007435783b3092200044658069012625c4035820504b20b8454c8b9c8127007435783b30922000446582e1012502d6222803480d31abc1d984910002007446588af142a125c687405583821bb201cc161033e322405c80630ca21234746401d87661abc04b8491000200e4288885d09ca071446188bf104a130c468827d016a0074124875d0ec21d9440587070f76072c5438ec9028601a409e804d00a9050e2fa88cc80d30ecc35780970922000401c885d019202fc0e28511098609f446880b5003a09243b287bb1d921d8c3c482a3118622fc412806908de18b43078bd1119a082436d406987661abc04b8491000200e442e81c509ca) (ReplayFast.packedGroup 6 0x102a21bc361086d1b6e77086b986be29c2358c5bf0fb110de1ac88d086e7146463a42fb801a00143f7424b86020c0c115822915f905e626f89d0821b121c3f8401f84961abc17d801f1862043200fc17905f6092c00f86b10d72169c1a184371196071476d89fd06e51ae636d82670d711b6e36d83591c251b6e1ac88ca8d630bec374824a82f30bec12586af0dd204340bc45119caa0fc625486a882f3092c17d817907e2169c374868713a61ac410f8a4113ba0bdc07787e10a221f62358c3450db50fc666b8a151d0a2a644ee822301720d743d742fb85f60fc417d817904960ecc3578b8b00aa1ac4463895712b60d64446848d0b4e1a1c288895c85f705e400f86ef0dee169c34382fb12b620f448f8959038a13a437d895c8dfb380c5da8a150fe91bee23486111796205440987bb0f1235446b48e710c5d1bde66b8a151caa0bec4558c0306ba2232377c17904961abc6188eaf00aa255c4ad895d0dde169c34385108ddf1a3c1668a991caa1aa472c86a71e3614b405780130dc3177419f46b18d5e000446344a38a622f021b9c8c91bc2232a0ffc6e11aa105e6125801f06e6169c34786af02f207fc1f884eb09063a64086411d9ae204721f8c66b0d5e0ecc1f8816715ee00021bcc2d31d520c4a0ffc1790d1e0de41b7812509461ac41db83b906b2085421b86b90a8e07fc35588e311ca11a42f4855b17c61642374c4f1096d1b6e75688ae8d73223c77488908d6322e43368e1313b6232a251c6af02f22e2c02a83b3118e085400041798d3a128c0bc41ff8cda0af4169868f0a8e132c35583390b122dd40ff83188c97018c20545af8b5e17322fdc66b13c10c2e08189a90f2e1ae2163c3b30261092e125864b058e0c2a23ac4b912d10c2e4fc89691cce25c2163c64b058e092c18584f107660d6444b853b10a6254423a85bf0bf6121c3f880eb0442018435881888daf089c6e745e78bce12b236ac0eb03111b362aa86c99ae20a52325c35b058d11d60fe864a85cf03640758016858f092c00f812505ce234416384b909d6120c35784751b22225c1ae8bd913ba356c45a45b9942a16e2163c2e711a225a44bb897b07fa184457389ab0f9e1f6c40882c7185622d466b85a68b73277407787f085cf092c2dc88cd13f2007c173824a8a531e5c74842e792ca138432f867b024a1abc1d9897507fa14a44738d7705ce040c5e58817102a1d143cf86b99b3a2bd2294c84b0d5e19b41658c3b0a52335c17880ef01b61a6a2dcc24b0692169c4fc85b88d6716fc41384f10a7617ec24381fd0fc603ac110806107761ac60c38a1f16e516e60a388c90cf6233c2dc85108c9716fc2fd46459152378a321c59119e6103a2fdc53b13da179e25588a901b20f6a25ccd71091d11d66b88474891f13ac335811c88eb13ac24182951b822f9a21bc4e909c2258a125c3b30496059c02a8eb88703087c195c2f705de0b3c601424b8496197417d895c84970154463895f06be22ac0dbc21f1c1502a630885cc803f10dc1d986af0152007c1d6824b02ce025c24781b7097225da0dbc48f0152007c21b824b02ce1abc1d98097075a12dc4bd81b711d60ae40b386af0766025c1ab88b50bce1244070853b070227b419585a708ea1a1c51a45e786b2225a25bc539096e19da0dbc1670d5e0ecc0db8096891f02a400f843706b6092e1d986af075a123c04b824b11a212e629c89b1096f1934324888a84971a741254437803e10dc0b3805507661abc04b835b042a257a21bc0a907e30bec46343ad89de13d45c58096803f02a41d9885d0c8638bc43b8a010b3221cc43a816700aa21b4500885f10d2219440c83ad10e21914437855b0b520ae41bc81670c222a4c40b880f10261ce43a287c30f0e12545738987020e12dc25c8c290bce1be42fd86851a660844672801f154a17cc21b83f10ded191650086af1ae2365a1d6c16700aa21b429c83ac8c8721740b3887500aa21b4278864310e1119e06c80eb0fdd0eb635486ad0ca22eac22284aa807300e4084c5450a6604a2054c0a9028204220bcc3ad08cd042617d8efb015302a417d886d10be0de443a810910c21a1c4fc88730a2221ba084ca991caa036c0bc40a98c8a0bec1d981090cda1abc55f895d0cba02a2084c4f30211191617d86af10da38dc43b8d6d10e2043431d88748c8713ac31dcbd510dd18e601f803d0ba118ce0b0832f01ea00bc5cb42fb85f618cc0b380548c670154247c65d119d0bee17d86af0eda015217dc0550cba0bec0b583d718950bee44a8cd505f50eb61b78379075a37ec166868f1532395419c802f015e3b1a05bc0b7091d183e00580151891064e03582f68323202c4d4819303222a141814407883e183a0e3c1c7080d179e34185e68c47198c51c46198ce21b2228dc3b30a35185e34489ea8c2b10fc22086ac8c1f01f441d45fb99862a3a2f3c65d0c2d176e26c8cb8821b13ac08645d787b231f22ddc6630b75173e2df89fe8b8f059c4fa45c389c6358a2dbc00f198d067e331819e8b5b0b4c53d45638cc62bc228dc16b189d132e347833a893719c4319449983c2352a24ac16711810e0e0b388a486fb0ecc778437b8a7238b2194c66f1ad50afe3348ec4853b19c46be42858ce21e8a101c2cb18dd070665f83028367070415283c283172f2c2d48d8e81272f64507806a80d3)) (q (ReplayFast.packedGroup 6 0x2e2c0658357068622dc48182bd11da040c15c8979118a2fb43828709133a10143c48e510b0218c205bc899048a25fc371836f03f225fc371861f048a215c1b78491076623b41b8890319c237ec16680b702c6057c19c89d502ae179410083e10d56270407486ff089a07aa0fcc2f905962f646258311176a07e437d436d91320d7417accd7116d055e16686e31bf633840bb8e0905e9006e055801f12d6006c339803112fe1b8c1b7815711a60d5c1a186a91cb21a9c45b890316ee17fc169894482af02ac00f896b003619cc17c803112fe1b8c1b782cb02ae25cc18981190e1e226468f897882af006c055801f12d613b4500401b803e02ac4768371120600c44bf86e306de12441b6801b13ce234a00dc2cd1bf6006c0b18e5902ae1a9a1b6c01f015623b41b88903006225fc371836f091a22641b6835911a50db616686a91cb21a9c296815796ea270209dcea11cd502d616985e28157007c122836f01561b8c3628555057e182c09d84e7076e0ee41a182151cb61aa435385a70a2614142f48b5d1466163c37787b8815700c409d80ab0686042a055c01f048a00c409d80cb0642059c1b783b308e202ac1dc8c7905a623ac05a84770db902d6018813b003e02ac1d98c7906de0b4c475837906ee0dd41dc82b708e2253c42880cb064202d417687370e161b943dd813d183235440268566816b0ecc09d8c7912a22524018836f19c6007c12280ab05a623ac1bc837500320ee41db847101960c8405a87070f6e1c243c484690e2902d609b813d1266253c026844f15f902ae018885302760dbc1d9894918f20d0c4a88d8b06720cec6718251049a057c630808d0156017e02f816f016902ae018885302760ecc4a48c7906de0cec0af895106720934046808f19c6055c1dc8471129e2144190801f11d60dd41bb86ed01560db2238c4e509b60de21b6c8eb019604dc081836c81570064475893310a2032c38187050156265c23886d086db023c671801911d624cc4a780cb026e2bf41b687bf0e7211c657d844f841625da1b6c24506f20944126861d0d9615546a841cb838a1cdc3dd86e50196007c1b6413b824a047c1b7801f0772072c371813b08ee136c23885dd1e2221f445d80c5089e193c16988b90cce1b760818bed0aaa1b122eec5dd08e3113c16682cb0dba113c16582cd0396007c371836f0b4e0dc4238444f8396007c371836f048a178a09dc01f03961b8c1b784910276232438c844f0d511c6609d85dd86de007c0e586e31992177238ac62f0b22182c5bd45dd8bda0afa09dc5dd02760b3416586dd8dba169a09dc1cb02760dbc00f86e30ce2178a09dc5dd02761b761a3837110fd04ee2ee801f06de00c40e5813b003e1b8c248801b0b4d177600f836f03961b8c36e83710bba0b2c238c471057d177600f86e306de1c5433885dc8e2b007c37188e30cde17720f5c1eb04a91b7633485a7003e0dbc0e586e3059a177209dc6e314d6389c09d888f068e23e22b3c7b10acd1a7e2da8658839700c40e588d083d707ac0c4462d89ee36022f6ce5b0d4e17645e045e38d861aa428284319cb210c435345dd8d861aa472c86a70a6a10c62ec84308533178c14c861c886310b421844718d521a9c2ec8ea0889f29ac3378e590a0a1532218c0130c1d10be667843084eb016c13a437992d229ac4b8436d867a1eb460c85671aa104ee16689691cb21a9c35483390bba14b452d410b8d121a544804031803e0ecc34e814700621e0c4694031828e1a74018869506f90256092811e80630d6c1a48147006212d404a867106de04941bc88ba80630d6c018405f80be2d8c6da8441125900c6092811f0692051c01888cb0a3a071404a8ec9028e0d8443e85a706de0b4c19d815f104e1a7477a8a75011a058c5b08bc1085e05845bb87e309ca071445f88c305f21efc3da86e70276042c05d80b580ba013c05a410b89ca14744ce8e4b15a630646b7810b0bda1b7209dcef50b4e0dbc169833b02be209c53a808d00ba05845bb87e302c62d845e08195031a04ec05d8049016b2d8c11080b5156509961a08589050900c61ad8030842f01fc6628e391ae906360c6893883eb16ac68b819e806302540a3836f104e1a741b08cef1dea24c443e869505a629d453e8b610b7e01746708d8b13222f043f1853f08e20eec0188025089e09940534095828e02541b88343117102560a3809503ea0dd41bb83b707720d6c41288bf1196139428e82170cfa19fc34f8aa519e9085e1ad88cb0a3a0db428e821686db0db43504217842e201a0fac35b1171025633485a70d2a051c1b78095076e0d6c34f88b914d6232436286c30aaa182c3fb86ef0f3902562d38695028e0ecc09285990d3a0dbc1db83b906c20d6c77a88271186209445f887d11722ddc5358ce106ea0ddc3f188c90d8a1b0c00c806108ee136c08186670aaa15bc30586bd17da1e843cc879d0dce1d143c4813b03ea1bb40478095011a18b414c829314fd07d66ae8cbf03ea1be237bc93f0ded1c462768d9e828f051c659470f82d60b2c5b482450f02312437d822319351c3628689fa8dff03a473a46fb81d232745b48c488def248c42089f28ddf1e2431441f58c6a07d418246e18d1a004a32ac6970dc117be34b85ee88173224031812880d31a640b185bf104e195432b864d00d2362c19f8061052e) (ReplayFast.packedGroup 6 0x53e1ad87f08243049425c81b680bf06dc02f89f9024230942d34121824a09d202fc1b7045e017c1be80bb029d0476275811c80bf08bc05d81b70372049466b88d1060e38ac41386950b7e017c1d38a6d02420ac402e826b04e2088449287e284d709441978ea501c908be0db81b906360af4659836f0372049466b83a5074e22e441288c3117e209c046808f0972232411788cb0d6638aa117c1030cce071426f826b026e1c0c382870913521e5c18587ff0f122bd44c1898505fe18fc161855704fe1b645c7871f0d4208bc2c085cb0c4d0c6e00c88d119ae0e042d38347112d0af615e8cb2860f049425c42bd836e06e434a8cd71c56017e41385bf19c20af4183805f106e0eec11080611dda061c1998a9504e10c1e41385bf19c23a9421482510442018419b82711dda057c51b42bd8b7e33846f842a585ae2de20dbc01912be06e41d98eb9036d09d634a82d307463aa414241b7803206dc46341cb844209d20abc3ed0096055a0dcc1cb054a0af40dc801906ba22aa15ec2a50396006444681b9973a06e434485111b010a960e5856506c20d7445a42a192b213ac4b142158d86033c36241cb8032072c3448215054222ac44d826714a90a8600c81cb0d12085435783571aa6231a10ac6a90a8e1bf2109c20d1521072e0e586da84031abc12289da8397006400d8ef4819f1554055c60b1a45006e1668bb506562b9478d40198766007c00c801b15d60b1c5ec8c4b142a087c0e388b706ba226204ac2111951006e00f80190766025446987830dc60d6444c861f12e607141a189030196006c06787950ece0f0c00c801f0766025446987830dc60d5c45b80ab11da0d0c481824506b2226430f89730196033c3ca86e7118a03e4109897d0f1626ac113816712f22e1c306878f0f6e215c53e808f09ca071449b895310aa0a8431285930b222f4461e86f4819f1b8c4bc861f12e62b142898e6a8157006400f83b3012a234c3c1835911321b8c4bc861f12e613940e280cb126e215400d82b90b8e051c07d80ff01560f0c3af8997019e072a055c019003e025446983b30f061b8c1ac88990c3e25cc27280cb038a006c0a38979126e254c42a82a50155025600f8019012a240c1a3883f1131025600c801f012a0db20e3c0e901ae1ef204ac01f107e006604a8018837306e4780889a83730d741ab887c82770ac45cb40e5830e026c0c140698a02393a00cc01f00321b8c24882451cb61aa428981c706b20d0c10a85a701ca221440e8889112206e42a684e50a0a224c1d1806910fd039610a8357003e1b8c35386a91cb614d405a8ecd09ca071400f86e30d5214d41ab80cb0a261a9c07285ff0b7e04a476b800b02761d6c1e8877d00d33b241f482b900d21ed2072c9cd01c9071e00c8491024a071c10082bd0b4e0d1c249862c857b007c12286e309220494183825919ae10d415e43078d4e1aa472d8d810c0e13dc2ec83068403007c37186a71cb6091410085a7173a0d1c2ff8ba50ae2393a100c01f0dc61a9c3548e5b0922080424b82bd919621f4151cd1f1199080650a82cd186207c4633854c838f006400f86e30d5214d430f86a70bd2144c72d84e7038e09642ff8ecd1dae2f040e28ec907d232343db41c78032007c371861f09ce05ac12282011c0628540e384331941080635485350c3e232c2f6889b038a11a415189e4838f05ac70182bd05c20b3417783270367081453b41478206171a034c0cb133a1f0c2028d6480bf16fc4138ce10672362c19d87e3049a09445e0815f00c202341588db508821114496816f009d00660a380691dea0df421b889711a2032c00d820112e20714272805f11d6171c081801912d1017e429869506460b4c1d18a7d0b5a362c5b08ce30676017c6304019896a006c00f820112e213940e288d101962144499894f024a171c07f80fb038e00640e58e31036602ac4bb41cb8eba1d7c3b289a9132e26743dd838315f630646a881ef0e01071e00f82451dea0df421b88970b7e1a5422787f08157071427280cb0036171c07d80ff05720a840e586d915f6033c6544069828e0df434a8323086e3bd41ad882710fa16fc03482d3074629f42d68b6119c2362c19d8bc100be1f8a034c35b117202ac46486670206136c1ad801f048a10dc43e88bf1186209477a837d0036049403488cb038a147476481c7197a0ee43d987bf0aba03244d4876703820ed471840698b7e209c34a806906361f8c11080611dda0efc158808d14da29ca1dfc22100c23bb44c8827104f6094430184410a7e24b42d1856f01190c6e34a81610636338409483a50c9501a62b5852f00d22812055c35b024a02ac1df88ca889f0b6c22743bf8a3a07141ad88bf104a3bd412c84691d921ed43db899d0f861dd446685f1077d051e0a384ff0db6169c1a38572889f16fc0b0848b0bde1a7a027c04f044200d21dcc98f16950ede285857a876b0a843764379818a36ca0adca1502b607c435343778a6a3b3205ac671074602d21bac20d15a90bd6333830a857b28547018bb50fa1080646880cb19bd07e62aa819e83d70134025824a82af2ea420640b787460c42055cd710e2100c603582ee8037007c055801b068e0d641ae890305ea234a00dc3b9076e0ed400d84db08ee12d400f8031015625fc371893712a621541b781251132187c4b980b711a6))) (q (q (ReplayFast.packedGroup 6 0xc6a159c3cf07920acc51341c98292233c3548e6b0d5a15ac47f8601069622ca00ec4a312f608c424b895d12ea0fa42718469017616ac3c8877708221e3c3db878b10161e5c092801d086625f200ec95d09c615f40a488cf02ce252c426801d0ab62e5473586bd1aa2263428f88ff182a30cc0e444a38292233c1a7836506ce23fc459889501a203743584497892e23fc0a488cf069a0d3c1a5889512f622cc07580d905861f6224bc149119e125c4598e6b06ca25ea24dc3230709125e24b889504b20c8c24d838512f5126e0a48367119d125e07580d90d610c9e2df884f0212151429987d9129a0184193449380ba01840318a270fb211c62388ce0891b315418d824d02e209da0a4c149122a12342ab895d003221d41668e8709462252246c55712ba123424989750292245400f897d003221d4310896f12f61a246f98d81046211dc26a83e9093a1e443c789a30f6e17141028497112a06fc7644493829224541a488fe891b17a4246849b12f512360a48915003e27a44be43d78cfe145c350428d804e029a118c967173e2b020a4c9750ad208c4459814912de328c1eb89db12ba0a3444a80c50b561e444d18bbb040a2a641a888fe87af052465182311166193c17782f1040a02ec2ab895d045f08bc5dd4149846222cc2fa848d12f615f42b4812502920f5c2ab895d051a225424982ef040a36dc6e54493942a193c32986770a0613da246c23111660da425642318926257424684c312f605242b4884f0aca2d3c51382308acb25bc6e5878f0f6e3252261c56909262574246816b148204940a483d70986159451885038d521a9c72c854d03e2140428185728acb25bc1eb88e9109e259c602878b0f2e1cc42b287f68ae719ac32c8de505a2336a261c4c30ad61aa4353852d0bfe25322b5c68d0d16253227fc2cd1caa2a641c88a9f0caa207a249c9dd0926290427f82f68ad321d45078a151bae1f620a4c9750aae25741e4884f029221d41e38b451426074c44a8d1f12dd08c61aa88fe82930f24427828f055a0524111821b141e1f620a4c2f701c6034c0a482310fb1123624688948acf19bc36145658ab625f22abc9dd142a1f64111851b81de0bda256c895051b2ed470184ac84ab098414682548a232a646258cd5044602bc4c5450b872a267a1cbc3cf07920e5c5a244ff81de1f621ebc2cb05e20f5c16582ef09fe05ac28582cb05de0bc4017866d01e202b417f450b85960bbc178802f13ba12b227fc2f1141e00bc256ca150fb1128e1ae82ef141e124c459449b8be225d224bc16b05ee0bbc1678c9e8927089410e87d8891b2ed45208c9f185a1f62245c0610da9122612286c4890b0c6c0c244718d321a5c4a6444f803e0912182c01f00be25f2143c11f00bd04e663c89510b7e32642df8189030601840b087ea812f059c24484c90ad215c404b40918a1a2b8a03cc10301960ae40b3878b0f2a26a43cb87390dce39b41828b3d05da04e409b818d050e024403c83fd0e423c5a21bc16705761a1c3f44111891604442674435879e0f1c0f08a26805338a42578007005110ce34486a8880b1a4430d43fb87f62d6c56f43fb91a20d5443e43f1811622821f5c42d002a002c00983db07be12aa1e1c54713d61ab4328868d0d1612c449a800b07f10efe32f879710163a221ddc68718ed07061b781c08773030c5be41598aba056426089c90de5022e2ff808a876b03241f542f582061e5c17a858d1daa13021c1c8d70262273a1c0c7c70d4100a6014815086fb16fc42d40b78ce202da1b6c53116390d0630685ae867f289c5ba432784a20aac13b431b98aa093471e400182ce262434480008617151c3564307803e258400c8878860312743c589a906020c141b781950d962a944e542ff84760c52161c6ad0d521a3469342bd93121aa2135cacd04a726b457440b184d622f401780b111420d2c1b2836311de220c06c82530fd502c613588bd005e08643f580af016203644a488f50d1e0cfc13486ab0a62150c419427f8c922afc344809684f3107c215860684eb13ac69c426b81b63c72117ca250b5507164d5880b1b9e2b9c5e58c21044e0fec1b785551ba106e635a86bb050234ca0dbc2330b6d05462fe8150829f1b6c48b88a106a623ba086c3a3071a25fc00f891680bf06e401c810d00be1abc6a983b311ea1a2477786a90bfe0d6420d410d80be04ec3578d53021a146c43e413b8d12087c6c083f105ed04363448cd71dde396c35485ff0945017e3448019009e22345ee80190d12013c4468cd706b2231a027cb4d1b8a1a9a01cc3b300be31e40db80390d5e091410081b9024a1a5416983a3073e0a143c0804f0b120d04128861d170206b44e38576809f1abc12283a30f02120c24d8b610b6900e602f83b318f2017c1d989490d2a017c0db81b9076604942df810d09e208bc01c814f000a08840308eed0242013c005825104e20ac4536891d0119013e11080611dda00141fa8545009e236c0c487fb011900e616d8038824314cc6aa410d837216fc090805f036e1abc12282010dd60714117835b12d2137c42985bf0d2a04340038221124209ac32b848503fa04ec307426b80c211a425784ad1a5e00a42898251005a2b2413c829f196a1ee2086c10d1c5104ee5368251027500d61228676805b018401a802d04a209c2117c0eb01b2) (ReplayFast.packedGroup 6 0x12dc4ed87bd0fe22c4c57485f10cf6144c58b4041841e003c002800d002e07ac22284490842107c042808300f601045038275108615dc09f82310c3a19a4753413f801e0014006801710a604fc03d80850106010450381eb0892111413a8843109e011623484e9024a003c002800d17aa0ff43de811f060901060f5800f000a003400b813f0082214c42584690bd2007472d80890c22215a020c84b07d2006441885e9008a010434e81490c0a18f45058c8b0196209a09fc13f103505261f484e30a3a3a041ff849c827f107c042808300f60b1c50384f3027e36040a442c7883e0b1c0a4800f000a003400b8421083e021435786691b0213bc425861d10860a7471d42c7801e0014006801703d6138c2f48421083e02143f5801f0f7a091400e861d10961e3417d83e90f92214c372851d168218220f5c421083e02140078005001a083c00b81eb0fd6007c3de8245052a206c00e861d10960bec429813f0fea0b1c1de85c2827f020c03d8041008613cc523813e85f71a246c084ef1c750b1e1f484e308d216a404f8665106a00dc28e85f10c121d5c044863f0cf218f433f867d0c26172c1804295801e0014006801f0f7a027c17c82c700bd07ae107841f010607ac2bb8843001e001400680170842021426e8469052a0bec1188669023e007430e83fd0d821a244298305909617c400e809f0cce011402082f50f821f6c6ea82051a0e18c2118c23110ad0a5620f829502930524427429583d60c1442541eb852a07ac40d84ef1b0107ae425800f001a00144fc87f507d20114020801d0b5207ac3c685c10bea081450487ae83d7027c0078005001a0a5404284210c3a095c47882c1003a1994335884b13f21fd41f4820f002e11a4092811f09ca20d441c87c10f9226a43bc86e50822372c0f587d706de376436188530cf2182214ac66b001e0014006820f083e020c023804310ae15e4590829509de00743fa82fb0c22003c002800d041e005c234884b01ee02243eb85f11bb2214a107cc3110860c542788537083e020c10086770af62c4c21e859e84130064418809f020601140208835107200dc505801d1096208c5fd83e90bea083c1048b570f190c56007800d000a1fd404f804100860c544188a2d05f600744258cd917f602ec065820505ee209a18ac00f001a00143fa801f00321ef4310881a860b010c0208a2d083e020c2bb8843001e001400680171b0a1fd4357829d09120e4c47883051cb6214a182c47709ae14743408e80853b11dc26b86790dc62c04429425787261a542b3414990ae020c0238041001e0014021800d145a005c2bc8bd5160a210a063c36f078d02be0638ce4813f20ac336809f015e209c0a4882b008a003c0028043001a0d2c1a687af0fae0c543298b4d0d522ecc29a842c84632f5442741c99016072210bcb251a5234fa0e4cbdb00390526429809f015e0d3c41340af905600141018e24813f20ac042808300f6011400780050086003459c82d3053a215c04f8319071a007c3f5409f8cda20aa048c01504ad009e0578090803b009c04f8915003a25bc0f18149119e213c1e783c9168a0abc1c888b3069623fa0bbc43507920ad451340118d2a1b0c3628011166e0ce419b82db0e19004600882d90e1a0cea04fc01d12de009c27a844f0ced009e0138875013e25ec18289150292233c4278367069e130c44a409f804e21d410b801d12de027c4ae85390391027e43a84e70292233c065801d004e252c4268ca3013e23a403c8b4b0a26072204fc01d12de30c40a488cf109e19b46478ddb112a0d3447f402790ea00744b78149119e213c585831d11d219b44ed895d12ea032c1f48ca30b561e444d18027181a142c58d40278292233c55488b2803b125c43a801d0292233c427809f12f6309c1b3834f06ca128c44a88ff1166075c2df849302fe3b3c283816115de1f640138449129a09442384027909e2bbc249801d0afa0c9c13b827b0a960934013843f014e023204fc49710ea00740bb8149119e1a9c72c809f095a24544a683590a6a22520bbc149119e1a3c2b588ff0a920d3444a409f8292233c11884b5003a213c3538e590a0625f428b864f0cda155c4a68bb311660d2c1b188ff112a10d432a833f03ae2e640bb809f0299155e0a488cf109e14d444a8363069a22cc47f82b3086a287c5aa45178462156c00e8513136219dc4ae84d508ee11a44f78a228a0700742be8669143238ec2ec894c895b05244678915184e0d5c2ff88b280cb0e340324497892e25ec00e8149119e12b448a801906b225742a38894895b052446784ad112a0d8c1a688b311fe125c4bd89750d1e00747778e590bfe25342988d1f12b912b624b897b0292233c42784ad11660d2c261c02311fd12b600e85490a6a25342b58bb2892f00740a488cf109e1a746138367069e0d9444a88ff11660acc0b9831a803b07244bd801d0292233c4278c2706ce0d3c1b2889511fe22cc2498485031206740ed8aef144e0f1a249c5bf109e124a238c22104e1085e182891482eb021c10b414584423bb2079c6d901e627ca07ac28f028a286a079c0951839007600e81c912f5007624b895d003a21d400c8915029203cc467884f069e0d9447f88b302ea121402e806100c6289c23880f482eb03cc0b780af02be05d407a8aef005e2dcc1e5416f82de)) (q (ReplayFast.packedGroup 6 0x8845cb406d8492144c44885bf00020e4c4b98045011e0e34472836f0d3a31cc78f82e7119621c44ac8b3b00da321c224860280db0c7415c80bb000219ec3308927108a081401782ed002e1cbc39b8733015a02cc4d4880b0dca200c1818af517962cbc35b86a1032e258c5cf855500da133426a84fa84932244022805d0b7e076c0c483f918e63c7c173863283eb04fc104826302be0fe2034c069080621c2078c05102a901a600e896d00d225641708891018a000429385a909ce0fa4252879113462bb2048c52715060de2034ca15012100060008911003e09144b9806913620a1c438406992da01a445785f50002244400f824512e625c44ac801910e2297433b896309aa11dc00e8e5f1c9e3adc2aa85290f8101a60008911003e25c44c4824512e609642198e5b0d4e01a476640018002232c20180f104920004465897103ea19dc32786490d4e396450a8995012238020fac249112221c40fa8959018a135407885130002232c4b8801d12da16a41f484a50f22268c3c685c104b717a41028a50835f06bc1e441f581e212a40fa40f184920004465897108661aa432986510c921a3417882ef04b603c44ee8f2281e300bc33b80f1015a090427b83cf07ee379212dc9710002232c354865305de25b434582a1115e081417880bb0c9219dc2798a5d12b208bc4b1424980020b8446541f58002232c17882f705a23c8a048c9dd002e3c8c28d4081808a0cea02ac25f04b618a2000c08112b225c40b380910766015400c800112e60914438824904ce22440668a5d003a25b44b185a907fa16ac0fa8d2d0f15099e4578b4d08660ddc353424986ae0246040895912e224441338973048a2624048832112da22bc124851308650c865d984331cb62864519409192e20204048895884cf24444ac8267012321c4065896d12220fa4273801d0b520c8428984a50f22268c75b85c10bd208141068eef115e0abc58d86a704f609cc346868b08960a5c04843219cd6169c354868b05420c82133c96d04ce29744b186a90d1a1a2c51982a1115e083411780bb019a2aec448426792da144c12488af03a2169c52e896308ee0fa426c849d0f1610dc2d4801c849329744b18477041a0fa426c849d04921e42040c97104ce02041bd82a1115e113e735893c85430b0c5d886ad0d52005c30086e081031a2c5d988af0542007433589631b4e02044b642a18d162ecc4578491003a25b433b82a11b4e020604087cc84cf25c44b9898904ce2ecc1bd843284cf25c413385a706430d2c4574267848a25cc133844f06420e4c008432186422442227ceef086617fc1bd432192e610f4438805f8642017a21ec245136110d63c6801c885b30c4465442987fa198c7224427809a2c3a1cbc66b09d635c44f041d185660f7c0e88208800b00141cb4177800a05da07ac00501e905be002816e85670014159441d800a12321ffc0050a210fe600284848637001418d43e1800a3b621efc0050869056e002815a87b700142f343bd800a19120fec00503f90e060028e34867f001441b4335800a3732194c0051d810c9e0028d8c851f0014147431f800a116218cc0051cc1008e0028022862b00145a24305800a33aa180c0050d350bee0028a1285eb001464742c7800a38ca155c00516dd0a760028730852b00142f04231800a315210bc005190508560028c0c841f00144da4209800a2bba100c00507b507ae00283e0831f00142134173800a10a20acc00507bd0526002891a827f001415540bd800a107204fc005168d02360028a1e810b00145364083800a293a03dc0050ef5011e0028a42808b00145134043800a0232020c005087e1124030815f02e62bbc4aa827b1326093419a8333080e023201cc55f031e163a01bc037003e017c3de4037800a00dc3f883b307be0f8418f8dc30406007c68087bc806f049400f87bd023e00da007c4eb001d00de34e801f00721ef2007cd4f099d003628e83e90be2052431e864107010016021800f001a001409f87ef052a1fac01b801708d21f4400e809f05f20214041807b008e0104357861117aa1f846cb8a07011217a42f885f50fe21ebc77783b11635010633a800f001a001409f87ef052a1fac01b801709d211a400e87d10b52027c33287bd023e010410081eb0fc2040c6d083fd008a0854235822b04520bd43f8836f07261c0c3b886170b4e357c3eb804b03762df40ac80bd1719010602086910d2610b2100c00f001a00143e882010bd217c435387f08403003c002800d0f7a080401b807b010a020c503801708d21f44044801c8403003c002800d0fa201ec0428083140e0fa401b813f09ee047c3f782950fd6005c2748469003a16a404f86650082182c1948257085a169c34882c10ace0dbc100878d0eae1f042e58ce68403003c00680050fa217c42fa87f117661eba09fc00f000a003401b801708d200743e885a9013e1994042808300f6010c26a84ef09e619d43f08a0717aa0ff41f4829d08ee085c3de4043801e001400680431b021ef2021c00f000a003400e8037002e020c02380430d5e2f5409f87e083d7011c02184eb0bf504fe3358b20806f003c0068005027e13d43f7807b010a020c2788a0709da1f8423b84d5013e20e401b82090fc60c7403c8e9f0fa104fe020800f000a0034618801d0fc21f441fc83150402) (ReplayFast.packedGroup 6 0x25842a0c9dd142a382428d87bc8a4f149c26a80348a4f25e41f4854112fe1b8c293854b8f22268c21ac6a70bd210d22a0c00d0a821e64221887911da0b9c00e8b6d12d5149e221852710f115062218879133a149e41f8899018a129428985271c3a25fa124c0d3021e092229dc0dd01a21ef229cc2d505ae1ef20eec55508c2128a015c1dd0085006e29d890d003600ac47b853904a914fe53c89df17b514f61b7852c80571bf4446802b06a222aa00dc02b1156006c1a988f6803700ac455801b1c0d14ee00f8961050e3bec43645398056257c3478eef09fe1aa212ac2cd078e0f2418a87fb033a1a5c19b8a99142a095229bc315079914be04f81e5000914b61e383c903a60c52295c39d062914463038395885613b2015c39512c2007c48682af072a258400f890d00560f1c1e7821f03910e561ca890d053b335414e439599ae23dc01589e90692257a0e4c27b04e6026c027408d88420f1c1ca8c13013d013e0d08510805714bc4af852b10da18042ff88670d1a1aa424b8501148200ac29687f480572904027888d03761aa42898cd711ee08945ec82ef05ee2384327802b03922584362808d050e2432046c217073602345bf41c986fe295c0e487b28a572904295452f948214b43fa82250656223466b835511ed14b616889948a573aac50787f4838b19cc0e24529883e10ac301451783a6079402143b78a560edc3d24511852e010a231c66f08c61b12285c90d003e258475c835706b2324c455804f1119141e15983c703ca0112023c69902c6011a03bc497086e01da08ac115098512861bd867688af17fc250404b87fa11a43bc879f1abe12fc260804b08fe1574369825c88ab192421b8bab00df0e3c33b401780de005a079c06f01e501e60378078837301bc0dc445380de266a125c06f0495114603785d6883301bc723441780de1caa20ac06f17a10e2e037838a882701bc4f943b780de1b3a1bbc06f0ed10cf60378418864301bc37a431f80de0cf2174c06f0dd9097603786d8827711a43088d6904ba18ba03bc01f177d01d603a80d701d236e203ac0df003203a406b8a150fdd01be09d894f0642105c20a841300ee01d4037865b05d219dc6d68383127e0c7c63442e98c6e04ec4a782e91276105c20a841300ee01d4037845508a214742718a2307d231a218fc13b129e0ba449d845308a20ddc1f486350be21d5a174c2e902760c844a742e9803a105c20a841300ee01d403786630cba1bdc4a984eb1b0105b62418d72827705b409d82e78cd60b861c1867683ef10dc356416d85c221a400e816d118604ec22b84510cd619dc4fc894709aa24ec174808901ee19942fa81f685c300740b688c3142a283c6eb877c827724fc00e866305ce251c2d482e10fa61e7c1db893b13561f6c0b688c308aa115c5ea89530d1204ec6c288a710d214246918909063e23721dbc45508a6135c6a042e7927e0b9c484801d02da230c1db8869071e078c33b83cf0c9e140e12082ee876f00743318417082a104c03b807500de0edc26a837b12760ba463443b7803a05b4461866308aa114c33b864f0c920bc435480bb0a260e4449d84db1a310b9e00f82450cee0e3c1bd82e6835f140c35483b7034606ba281c497090a06bc2bd437788aa114c228837689f70e44354424b8cca092a03cc31d00f10646330819086430c8400e442789d2109a27bc6631d210ee618e83b886eb17d41ba4175875205d2054c65d01510a1e092828689131abc24443bb8cc20eea27ac31d1cd90fee19183fa83cf15f40f344f18afa1542276c57d0a9913762be854a899b15f427b44c38afa15e225bc57d0aed12d62be854e8003169400044b18b460002256c5a10001128e2cf800083cb079400041cf839e00020e9c1d3000112662978000892f14b400044938b3a00020f1c1e3000112362cd8000890b165c00044718ade0002231c56d0001116629f8000886f14f400044038a7600020ecc1d9000107760ee800087ef150400043f58b2a00021c8c53900010e3e27a8000870713b4000437b89e200020efc1df00010b9e173886886ef11dc6c4416d82da059c190c45708a611444a3830b8be216a4695416d929e0c2c0b684d5186212dc49f84d912750c2e0b6800109c6137449d89f9127d05b60b6893b02ce251c174c45708a611442d483e91a7d05b64a7816d0dd200020b6c16d0f6626ac0b382e882db05b44a742e985c216a44a3416d88aa11442c58c470a260ba40b6888885d3115422b845102ce39ac4798d5306161a1c2f48cba85cf006449d42e188a6115c2e641fd8b7e07f41ed42a988c614842c9426397aa0072130c66d0cd60e0c487418d831a374a11bc0eb0ca22bcc2a283f5096108c62708d5e827f04fc1384197839a08c41048d94828b098409f40e5853608da036c2b10552010a034c28f046a2adc50d40178b520d045e485cd0efe0a242c3400184c6005c44883670001005e0cb806912220abc0b580e511f6005c03683c4802f065c2df8231063605840b88145002d060e1e7823105363a4a072c263069e0002023c0e5008e060a034c06911960d6c00042a1821e0a12133c2d71cd1065e0cb826380d2232a12fc15f008507860f082e884930b2c50d8499051e027c586814c832f22bc1b2800080db224402281db07220e3c2df805d00da05fc5a8832f002e)))) (q (q (q (ReplayFast.packedGroup 6 0xcd63548bb308350c96194839505ea2264192852f12f216a44fc898912c2317c35383e909a10c9600283290a5e0e54469823d1206091433b84cd0a820d2c0f4402f805e25e2188c3fd09ee130423e810108250a2e2ac8b26839f145424e40578516015a015c1cf0055066e0f4819b121a006c01188c7069623da13aca5d1bd9023e04781db056a1dbc60583c48337066c18885470d5a27ac6a983c30d1603b4303844504ea384a188c547089e07a217fc2ff12c906a62348e190039066e2a3837b05a905de36086c3073a12da0a2c14502ed03fe0da838701fd064628681a9096d03fe07f81910abe066a16ac4fb0d5a19443458eeb09550a8631482a10c4d0b1e0ef83ce8543026420b425b803a1b5c188422d844e2e1c00e40e78906121c32682cb058e0bcc07389f1063100c6507803083ef01ac19541e983d2228412d88b503ee22c400688ab13f2007473b88b7052a0f1c182839310f60d5444f41e9845a07a212dc1e9054207dc0f488b105aa226c192887b003a285421d83351156372c3c889a30636096c3c6433593ba03bc3d7432585aa226c0b58a151c06328216ac2d5113a0bd411e832510f50b560fb82d510f6007401182fb1a3a227c1b78083116e11a429f85e90d4e3764345868d174d0b560b581f705aa22b44fc8239064b0d3444f42d583d2030c0fb81bb09be0ee40a3870706de0d343db83c7070a0a542898179116d07de00e8325116a0b543538325116a0b54345868d03ee2e9a16ac5e9066a0e0c456837b115611dc0f4837d113a0b54458437d8bd20cd41bd88ab070622b426a81e9020610a4458433583d2280444e86770c9219ac4568103066a17a4458837d1156136c214437d864a13ec45a4335864a1a9c45a4325864a07a400e88b10be216a433b8a010cb619ac122889d115a19ec3088ae907fa34ac69187cd08c215543ff89b909450c961c188ad06f622ac26a81e9116217c4192889d020610a400e432780f23a7a192c383115a0dec455847703d2007416accd9147a02ec625889a854308b445042678866396c28889e8847339ac77784490a2107a642d81e9047222da0f4c01d1162007c450826703c607a44558005113a19742d4817714ba227c45682c10d0e11dc32341e9871e00144d889f90c9e193432481e90052226c070887b06ce22d4142c3911115099e52e8e76849334ac3068cf88473007433488b10b5226c445589cd14ba19dc45684d5071e00341fe847708d222d42b0823394761d5a116c01f050e22da0dbc39914561b1c34984b6826b145c1e6411787fa184435f881510261e7c3c384bb0c8202a2089c2d3080204d4494410f8e6e1cd437289a31ac903d6771888c816f08b4391833c812700141d6406980d219cc5604069800a243c07a867100d202dc47c809306ae0d7c464833512d1024e07a8005121e02dc47c8285022601a415087e105a6186434a83a3115a024c5b08b6300b6088422e827b1dca35e4193844914b502de1a18347068a23244478b9b115901a607a8005121e0b5411980b700d223e41a288ac80d303d4338826700d2186451082e5036e1f8207cc509142e2b3207ac005121e007c4b5406980a2014c3f082d50c3100be3cd88d2800b001408b8a1b04720a3c0344005805e044c50080f5003a0c545c28eaf071e13cc26a80f9000a081408782ff04920ff459e8e43063716a45f9410f940200bc1c7810f000a081400e8f0d12ca3c641f485a9119217043e486e515a20bd444742ff97aa25e2120c173031e02f427883ea805f286c147823902a608e4017838e8473001411c8053013e0c3a017ca1b051e05340028a1b051e0904017424997aa2582120c241170900be002802f0cda29342d38a2f049214e417f4249803a0c6c1568bd504910c6e29d8bd51dc90ab650e88988493001401787e104920d34464406989de054a002c0690009083e5ea87bc80d3051403441f58a0212da0e3c48702b1034634a80d119c202141d283a703aa2d420cbc1e1008905c623f8105097905be430885906fa119a0a2c2ad051d04fe52089dd0fae089428d41159bf222e204bc9e11386025c08a409b88ee0ff42b040418d3a0d3c1b389991206010444c408185660abc11e8b1b008a026c04e882c808316fc02084210856094409487bd00c2088409f4041808207d40a2816f02e2270434c816307f20174030820f010105c62df8063030a05840af87bd005e2554012827b049a11040538042828b01042df85cf063605c40b0819704421ef2020c041089227041ff8528808301046438045055e0c92020c041063614cc4b085130b7e08140a28045071a0174476817f0176071c01788d30f7a034443c8de715f61cdc37285451382107422c45458a26126420ecac512f101060b18041138105160a2841d078901062df816100821ef2299c5450a662702192c5bf156609ec139806104a21ef419289c08a8326245d98c910d51149e5078eab14821ef2221c16716290ffe29a8f08872b110c43c806500321532032c83f1232149c1ca897f1b5e01943248a99189629340568e0880cb149c165838d08862a840328135046a0ffa1cac8991232149c165844310f215045ec8a1512c2334c4bc820518961b8c059801d0a5e153c4b586730cb207c44d386ab08420e522a7c51f09b611dc689452f8a5e14b2293c5270a9b) (ReplayFast.packedGroup 6 0x19dc3278994817b29040ef8bb502f60bdc112813480d7096424889dd03ee1c5c0b983c713ba290412c80bd01de05a40f2804f00d628a205ec9dd14820bdc17882250c9e02f40c784f1094105ce10481d3039a27745208259032605a607784a9048104d605e818f09b902fe09a81730d8901962ad880b135618442d48a93077e30841458057032a1a1c19e8759071100962908c7080470074011806511a62094012885d119a060c0b484d507060dec46488c715d202fc3e640a9842a07a2012c1dd00470194469802310ba00744fb84ef0151008e03288d308d2007c45e81c110fa008c01288d1003a0bec1b7853f0bd21a9c6ec8c588047169c03288d3003e22f40e0802310f900960db8025118d07060db82a3118d06de4fc80651c26234a0bbc51d0d41055e003801c8287198c1fe8797135634240cf406580ca21746c288c7119a02a40ee84d509de2324006846911a208cc00e40c99402123a032cd8103f6032445c839900ca0e0c464837b118e135441288cd030602fc3cc8669003a07e45b340c980ca23340a18182817f0fa423b899d0f8616ac24e837315da032405f852508a1050e032838311920dec463801d16da1e643e181431199047e34a83930d850196466801d02ee0a7c26a85a900ca231c27588c907fa198c14487430fa61734658860b119207ec09288bf104a047c0db88b90206055c0d883cd06de0e4c18182c11175055e081846b02ae0a542aa855d0d8e07041744295981e35420dbcb85058a06da144c8c903f6049433488bf104a047c12b88b902ea33345c282c5036e35ec25b425787fa1de421386631b42040c114822b0095089e33183fd068232c4156406583f60a543e486e51b96019443e417783f611a426a81250cd2007408f88cd0b520a2414788d10d1205dc4e288c7099a18ac1f4878d0c161d5c3e082270d86095c2e585c9135222e41b78e8b11750a26466801d0b5211a445f88250fb61f743ef879713561f0c3ba8295118e27e44648d5f07fa198c2b1804d15960d042e6828907ce0ab667c8310852b00343c68ed311a105de2758176851f17c42a941778cd21a244e2862b0c1605dc2988432844f19a45158ccd0ca6131c53741fb850e22f20c1c183117a007c46981dd050e21720eec38f0151060e4688183071e0e0c1bd885d1192231c0ee83f71c8107760c1837b118e0e0c464838f10ba23440ee81f399b200720eec0bb018a21f40ef81890d521ab42268c58830705a40c141a78cf6200c3ef88110d42189c35a851303b905a6466801f117a280445c80a910ba007433b842d0c22193432488c902d213840818ae911a216ec3e7867b0be21f6c4088e5d0c520dbc38e417388e20c52054c0a9006a007c45e8a5d003a27dc0f183c8815302a4468817303073604469417394ba19dc3268649003a05a646488cd13ee271457482850f9a2fa446340a986de02a446641158fb619ac2418a5e815319dc52e801d048a23242d4867b07fa07ec054408f8bd23bba041c3a50671009600688cc80230e4c58d801080130df4147839b1b7d001e34e83fb02d60d3c1a9838703d20abc1638009040a001c2f8868111a600943ed8d68804b234c32e8611058e26ac4058ae71b9e020c6198cad186a023c11380051d2500262f88dd5069e1f1446987df1ad1001e00b8003000e0024012408391a60eec08a4025810600941a981e9055e018411086f11b690096041869d0646385c1578061044236d467482710a52180c0438ab1089205a41238025030d020e1a787e280cb0a541824003802e380c5da8a150fa2000c3f886810be22ed470183b31a3a0bec00e836f010601946088353053e01ac5a981828007380c50a8bb5017a05cc3e880030d521ab43298e9680070bd46fa801d0766347417d808300ca1a1c1b781a71796204c3c38dcf04521e2440787c3133a204433282c10b522ed450a8e0307a21d6c16f85130a8e1bf4164871308ee1f8452e816509ca0ed46b4831b0bea000a0d3ce03142a2ed405e83b303be14b468e801d06fa0f3c1b78065053e0abc18a8e0d00ce069c3f883f70309005e191888511260ab419a88970be21a041d382e7003a223c2d48e8f07fa02e4446862307d21e3426c84770f821d5c2148e810fd226ac232851905fa07cc00b43a786460ab419a8897074e02e650a80b8874f224c006888c866b224c50a801d0172006c19a89e90d5a1a9c44c865309f218444ca82ef086e07a410285f515190cd636f8859003a224c2f4833505ce14bc447887f09ce040c21443358bd20074449833508661aa444c86530c220bbc1028a8c866b285405c84490d4613b413c8e590d521b7c1578cd516362ecc14e83cf03422d645d281e7092d0ab6449887d070e225c00e82ad113209144c48d81074e0cd44fc89e90d52396413385ff14322e9219ac893003a36041d3846909aa223c119888d13d21aa419a8279074217640bb423387fa16a41f4823301350e9e250838f0706223442c888f01963362156c87d070e225c00e82bb0d0e0ab41d382e7111d0e9e2d4816715d21f343e186f9159a11dc0f4888d066a192425042ad803a1844357887d02ce0ab42348a5d13f2386442c888d03d2046c27480cb01120abc58d85e9079e0dbc35681c90d6e144c1028add101d0e1e1a7887c8173277405c851b0fad0df61e4852b079d)) (q (ReplayFast.packedGroup 6 0x34c071806b00ee07ec72d8433031e13b2045c155003e0914035801b00320c1c43b89e91cb61a2421982b112161404045850482ab01ac00d843b00ea0d84035801b003210ec42c80e301a61f5c10e8e0a827f10ec06f80bb00ee225c28f81bf12ee3b244f18ace823b347c44140bd8326256a046c2b10a1d01ae21d80db01de05546dc829d00d607ec0d380bc80d701ac1c38141092201dc1b881fb13ba27e404685130a8e14c42a183a106da002c52d81bb0ab6137c0bc87b3023a12a421d411d94021fb400e8103077d0236035838700ee07ec4ee89f902821ab435482fb067e194c3248679011a1f8407682ef0ab6137c09f826d03760f1c67e8d5080d7087c133849100ee169c6ab811d00d60bbc19589dd02820bdc09f865701de38fc0dd83bd0f7a1fc410184d509d61a1c291866106fe366c2ad87e0823b355c0aa807702d2169c48c82611de607a416582d511ae273c08e890e83d305a42d3891904c20bcc07780db0601069e112851a82ab10ec00f8245136203bc06d8a15006d0266009800b006d022e68686c0806f00dc3f74077813201dc33484a10cee07ec00d8383071e055410282250326022c0f487ef10ee2ed40d341e98032243c48b87eb0be22b545da87c911061b941bc408b80ee19a433b838f0942006c04c86af0dc6022a0aac0770cd219dc1c784a100360264177865302aa022e10a80190115055603b866905de0bdc33b838f0942026400d8075059a169c0fd81e902a90a4614b829102e9069e431836110b1064e0c9891282ab10bc43b407780ee026614d843a812317c433b864f0cb600741778611040a069c3e28dd480ef0f041be891902d201dc48b867b0132235c5008be107060dec441890f0122006a04cc37d0782246403b89170be219ec482816905f20b5400e82670c22169c1dd81550582205c706818b0a7e1d1404c83ed04950f060ee81fb05360bc417b82d1044a1f4214dc21f0a5a0ab41e7851716320a6c12340918be202421bec01f048a128433b838f060d01de406807706e31a2c1b84047808e0df21a4c2670b4d0b56098816883d30d24711408b811607a20e0c1c103d101ae03581e884b3096416a427984b209e211cc2590471066e12c819a805f096401743ad88ae07a2068c0d103d10a7614e81e8874f29140f443a58a0e07a209fc13f03d10e2629381e8870f15040f4437d881607a2040c08103d107260e481e883a307440f4406d80da07a21b9c25909fd0dc65d981e8867b122c0f442b3856607a219cce9503d1053e12c814e85870b0c0f441cb839607a2016c02d03d10cd677681e8821304240f443318bde07a2094c12903d10ca612c8950864716fc0f443179a4e07a2182c33103d10c0e20381e885cb0b940f442fd963607a210bc21703d10bee5d881e885eb2e0c0f44209841207a2174cb6b03d10b1e59a81e8858b2cb40f442bf94ce07a202ec05d03d1016e02d81e884a309440f4426f84de07a2136c26d03d10ac62ff81e884d309a40f442af84b2181a030c06103d1093e12781e8855b0abc0f4406784b2019a13bc27703d1018e03181e8854718040f4427384e607a213dc27b03d1088611081e8843308640f4421d843a07a2112c22503d10a2615881e8843f087c0f4428387be095415a804484e30e3c00084ad087e11ca133ccd703d1093618b8dce848325ac00f8145121d07f612681e8828b05141ef417584e207a2034c06911ad010634e80410f0505960b281e882ab0dc4534415382a602b40aa408b93d21aa424b808a82cb100c0fe415b8036231a05ac02110be08bc35385e9042a05940ba815b016a21e2117c649011907d63548e5909d905d614e8266816b21841bf80b4811b21cc04681e90042217c34788610d1221e41bf82150bea02d600e84690a7d02365d58601055e1ab45d586010d1e1a2c10a83c108962dac4d9807f010e0a5c0f383ca8043023443c868902ea0ea4726808d10f205d41d58215016a21cc01081f50865008643c801d0652218c34489f90ae221b4117885d19aa00845ce422f842a03e45eb81e910b22d3452586a682eb023443c8d81057e2d9c117807f010e05d42638d74845f21e43448b3e816b1a2405a408d842a007c4318677047a0074439861108d22f5443784eb10da02242f485f5138a07a45d582af011900860108c4a813f027c1e34215848207a41178863003e21e44f484330bfe0852120c22f10c6007c1228241094221b2120c22f10c6007c122898910f221cc2fa824110de00740a1c5a9028509061178863003e21e41c18d80845f21cc141822f03d21ab476f86a8845f0a0c120837b10da0e0c43786a90ca62eac144885d05e20bbc05d8205045d0a26106822f0176033442c8dd903be2ae2141c24106f621b41f4838310de11dc26a851308aa152c24e4241803a090435486490ced090643983f70722085422a885910da2ecc0f4836310ba0b9c6c0886f0cee21e432782f10176176a0a1c78d02861f0210ac497086e242a0fdca4103d102c617780b105e107e631882830c4d07de20783f3081107764bc801f122507060ec8c79027216fc24c845902521faa0dbc695072612220cac0150016004c1ee4193803221ca0c1c66b048a007c487417b8b5230bc6104173801a21ca0b4cef310c502f60a089dd0fde00dc3f5406b8e2e01ac05e84b50926) (ReplayFast.packedGroup 6 0x1408b822101f2091a08bc2ad000a1fc410c82bf01f31fcc13940e189de00a2050c017003e038448b80a101e3078c04540e18142005c003802f012203840e881570b4d038600b8007005e02841c780910046007c4a481d90382037407840a1805e005c0508007012203561b280228143007400b838f005e001c0488023041a19dc335807712d1024600185f501420e3c173801d012237bc4b440a1800617d4234801d01271844044402f805e13bc049838e812f014c0a98ac28003078c335866d04e2000403e80a11a8d00be0178a5d01270bfc00e402f83ba001c00b81e31402297458f801d028a169c47389650d0e0dfc26c81170aaa09c45ac8a9a80532f544b44007802e007c003890d14ba00744ab8bd503c6256c57487cd0f86024c0454007800e005c00f84f3005e059c0148917003a35c413f80d500662f5404b890e81ab13cc6c382848053005c003802f0052038400e82ad14ba0f3c4b48bd503c500a627986771afe29743268649003a13ec72c86a90d4e14c450681450052169c06a834b06e20c5c1078a5a81c3007452e896904d625da017c1410045001e00b800709de0e3c1318f0c800f1a7400b801f005e001c779890d117a038420181d90271038600b801f1de622f434e894880cf0664150402b98f200ac4a4400780ce001c4d8864d141a38a40708178800f00bc03382df003a256c00385a706ca02aa033c023047e056a017c02f00cd00ce5ea8182805f005c00f801d006600bc4894067802e007c00d890d01f2019c2d340f9803e24340ad836503a1024e0ad801d159a256a033c01d000e256a019c0170066019c2fc800300460d9c1a780110b4e0ce4070819680cf19ec350801d100a1e246b44033800a144c2918033137a004407081d71b262a5c0f0815102462e6402881ab03020ce42238066805f16a42f8867b1ad21f743e187ff15da1a841f18032802f0e544698093005e0c7443c8017087a2582019c5130a4612cc0708010802f024c1ca88d3005e0c7443c8245006625fc00b86770dc6297400e84d508d225e44b580418b5227141f487f8806703e41ca88d3012600bc18e801710f100be00e80930082258401a84f310f213ac4b5803309aa0e54469893710aa095c3e4811f072a00bc1c340338082064c4b0402b88060c8c0b283db038e03ac030833d096600ac0198290805b03ac0164193848a1282020c245008221e403780f9008221e44bf8a5d12d611a4122867709aa1b8c354851312f2026c00e4041872a234c04982b90196064c008819b09ca01044bf86e30d4e1aa42f483ff056225e41f4820d021e0bb20cdc193008225fc3718eb10d51064e4bc801912320e5446980cb03261cd44d1804112fe1b8c21a4193872a234c049836315f60d3410280811205050e0e18c53027904561ab83630336004207cc00d12f1024e049814280830e5402088d2812723b41ca82450cee03e4049887881f323b400e812501f20e1c1838325123103e64bc88ed072a007408a88d301f2064a08ac8ed072a234c08a837d03270d2c48c823d120504560a188ed048a0df44c481151231050e1ca88d3023f01044bf41158cee02a424986a8804f009c25840bf83be004205cc1ef08a50256334806e8023004400e406b812a0972008c0111106007c0358899050e361442c406b91260044441806b003e22641438859111a11a400684e3112e2974119888e80d70044441801f11320a1c42c8017848a01ba008c01d1126005c4408011015617d403580bf0cd6223c57487cd0f86084c3c680230172223205fc5f5094222343c687c113562ba4170888e81570ab41d2406b9126004400b88811132091434a8393017e007423184a1023e0a4c447888d074a17d40a14011802e22040358897028a1a3c11e801d138a02ac44c8245002102ae6b8846911262874308848f01122232035c0171102224c2f8800d111a02ac43f80050cda00741c682d300d6226412d87cb1ad101ae6b8866d00d6047c14c82648157224c006888d002e220408a8899048a06dc6c2801d13f2047c2aa88590b5202ac44741159126003444685f10cf6064c42c8f0f003a287408a8d6883270be4449800d111a049413184b9111d05e61b281d116b505561b88e528297081410682ef004504fe43b896911d603142d5878b0f2e2db400e40d38f1a0c6c2f48205041a0722064c34f06a602d60018022813321dc00c895e80ef0c6c3e487790f821e5c1f483fd192e136423b819f071e10242c08d1280eb138423b832680d713ac0644031802a0262001c43b016a000c0a586770c9e00c2001c06b003610ec05d8077016a034c03a81fb00062ebc07187d70a3e29743f084d708ee127c3c787b7042e2e5412140b5827e10ec0fd8003175e01ac00d80bb00ee216405a87ef05a20bbc1028acf0f22268c18d801c816b01d4001813f00d6006c03b822505de193c05a800d10ed04fe0018873027e10ec16881fb01c61f4209fc00303f610ec177822510e6034c3e8411d9522241c3e0829f101631041e3408b855a0f3a001c075043e2a642d3808b00ee01ac00d8d1f0005022e1a4806b003601dc21d807503f62d0c28f81bb0116295c3d9880b003a2f6c1b782fc811701d414e839480eb01ac00d808b00ee05a4489843b00ea0472045c01f00d6006c21d807502aa022c09f83890876))) (q (q (ReplayFast.packedGroup 6 0x28bc07180d101de23bc021800706960c2416b82e50fd5039e4c4866d023a047c0778b3e800f19b405d88bd131219dc6b8834b02e203ac0778043023228bc0ac80e7000d056608f84d318a20a645fb807302b104660b880eb01de010c08c830d098a131c172865902d216cc3f541718626131c08e40bb817600720b4c11f1a1a047205dc17102d2139c00189130bea0fa43c681270f92243c37280bb02ca12940068513057a245a05dc0bb05ee0bc41688f1c82cb091417041278bea1e343e4877907d2139c1fe8cd902ca049c206417182d2000c0b888d7122617d43c6816b0f821e5c5b681830ced05c60018a01122605ae2fa878d0f821f144d587df15d235a4603402f901a036c0a2802e82cb17d403e404b89be012a0b1c16b03cd05860b584ec802305fc008415f830a00420adc3f70021055e0e6801080bb0174008415382fa0042030c061002103a6074801082a3076c008414d83ae00420a5c5470021035e06b801081bf037c008406380c600420a2c549002104e60b180108253058400841238d5e0ec2090c6af0985005e3658016823f1b0400b411d8d8a005a089c6c3002d042e3638016821311c400b40f9873a005a078c39b002d03be1d4801681d70eac00b40e78ae2005a071c575002d03661c9801681a70e6400b40d18746005a066c691002d029e3388016814b1a5400b40a39e0e0c4204cc65d02f500ae194802a801f19ac007407989b601e2043c3811d8500ce0198244810b11e40e74083871a044a03ec4d9085101ce14481ca80db139c1da403d892e00f202fc65101cd014e33982a480033614000405181c62432023c01f00be005a018c543074d00b60698047005a0d64008835b06860d5c08586a705620a8c01885350865011e016835900220d0c1ab804700fa01742d3805104a20ac4036827680a3034c1ab834306b2004401685a701a20144191805311be07ac0ac8d0080a710cc01640478686169c1ac801100a200b43478357008e057c021808301a5011e1ac801100a200b42658085000100b61ac801106b60d5c1d98c79005a011c0298051003e000453180850106097c19d405386463b9c02e8053058a0754144817f014e058c21f8c60808f0ecc63c8359002200b4028835b06ae0c8c210842b04a20cc4094815f00e500b61ac801106ae0ecc63c832306b6026424880d9008e1fc40308237005a108c12880a3010e01f40af85ad066e05fc04283ae81470d5c1d98c7906b602642488359005a108c12880110646036402380738fe20184066402d86ae0d6400883b318f20c8c1ad809901b2011c3f88061067a061c0ce8073013a029405180cd0646036402387f1046e0184090825106660cbc6308303005901ce191809901b2011c3f88061030e0cf40ce80730085011e16d804681b303ac06c87f0807b1a34354403b807600f4221882881db01f4036805b044209ea071c15b06ae038a041c1fd01050396072824681c70ecc001850b004501c603880098012005a06ec1890021036e29a80108137036c07787e0812b0f9422940918b520fa43ab405180a2016604a800080a30b6c16c80510cae000402c84e308d202443f884330a26297400e87d101361f82048c00d0fa1016610087f51dc613cc257405181ba0244000805905b60b4c329864f0d8a01440a68a5d1b050166042832d00b103860b3866111710336036822102e902461f08091059a075c06683290045033606688df1cd5034e00f8016819b0f840ea864f00e2005c042840481230184039c221066901c6357800080cb03b400840478212011a000c001003900be62e800787e21a9a000c091002e007c0928065071e001c011816900de0b9c0d78000800f01c42d3809100ca00bc0038017069601cc1fb8011019a03c40694073802e024403280710b4e0d2c00f80731019034e00f8a5d0bb6243a039c38f03c629740d784ac80e302440328017003e01c4735807300460fdc1b1801080e7005c00f8125050605a2038c49b1dde125c0e883f080cb005c308802f0b52197404880070922007c06086830d0e1a142d380d30046023c071849b0a260384108820b00ca1f344d587cf133a1f0c3ed8811084a16f453c862907de11bc1bb872d054e01c40398453037216145e14065805e005c00f80070922024406086870b4e034c01186830d0a023c071849b0a2618f452e82410cba18440d285a90c72038410582110ab6135c68a83ef08a62f0c3c5879702e20192071c611041a2a32069c0031d0e08e2060c491003e04940608023000605a42fa8a0f023a08140a58e7f05ee194c16780e3031e07d2060c5a90cba007c060880f102226743e18acd01a611dc26b87130576169c1c2808f0a262a44171849e81a7297448782fd055a034c1e740c18c22197435b836f195a007c702808f0bea169c1bf82fd00d102861408628812300bc0038017003e024401181670142030433d85f102ee1ff440188051356202c3e28789003a16a43088acd0c7230845e58a790c52157c02bc05708de105a060c0170142001c01780c1003a0244011820d0bea03863088a8c8183005c00f8917126621440508007005e02440118167003a16a430880e11ae200a4271846907d219ac04481110bd217ac2f980f90092014420887f10ee21dcc0f6880b133a1f0c14580c1022f28fc22940f9855a) (ReplayFast.packedGroup 6 0xf3c0d08163142a0274046806905a227741788077016602b432489890d1a19dc0908d7109a61332046cbd901c901f650a807d13ba01a428d87d080fb007403a887300e600f400d8077131218445af407780061aa43538e5904f2058203ac05f00e2244a039c07305a20b3c5a18df70fa101ce17882ef01ae01a201ec05f122600f4021815b0d52194c281403d80be244c17389650006019c00d805910e6136c01e80c50a5a0dbc03a801d0a5e239c5b687991392267440880730d520af433c8bca80e7144c21b8aff1dae2f2c3458245086201ca03ac05f122614b41b7803d0c9e194c16686770d521a9c72c88fd092617a476b83cf0bb20a7c039868718220072039c245023e0fd433b406787220dec12c405f80060d741d9805f00ce0bc2034c22304361f42033c003059a0d1447e405f81be019405e405b8d4e1aa472c82b101b63b5a023c0470006016c02382cd0d71016e02382cd0b4e0ecc00c805100b60d1c0a5405b808e000c02382cd0d72194c3544047808e008a029c05b089210fc146827a8097052c3544043817e0f3a019c0f901e2010a015c5a70696008a012c1450d59001e003801c802f18443fe88051356202c3c489871842019c5e540079ae2009400380510096235c01988630b32123c4878da10456138408183fd004a22f40b3801700a6245c0038051120a20bc01580c917aa11ac039825707161d0c24a403380b200cc4d8404b802e2802012c05300060094166814e804b001c0588050802f0074003805106f611a4029891709d6243c26a83fd004a01d400b4025804a001c028837b08d213cc43184eb121e135409680911abd005e26a800700a20dec275890f00a6245c74d83fd00d22f54019804b0ee21e5c2dd84c10c16005a025c07709aa001c028837b09d6243c279886300a6245c74d83fd00e611a4482882f084e0c8402f876b0f3e012c0fb84c10b6217c41244073820201ca03bc025000e0144275890f07fa3a6c1bd846909e6218c26a807d046201dc096807280fb01a4003805106f613ac4878bd5006611a426a8053122e1dc4048808d0c1616ea03bc025000e0144275890f07fa0dec2348053122e13cc43184d5084e08c4096813300be1eec1544025800e0144275890f1d360dec029891709e6218c26a8905105e009403b807d1225024603b800700a213ac487806905f20ff474d837b08d2014c48b84d5120a1dc43ba879713561f7c59983410122182c2e686270ba616c42fb80b68123001c028837b08d213cc4318053122e13542758e9b121e0ff43b889ab06821e5c5998077020201a45ea8033120a20bc0468413009a070c00b8642811b1dd43db85210b16005e6408555014a034400b407d81fa0ff423485a90be21d5c69583e707da183403e87710ee61e5c4d587c31666174405c8dd480fb0ff42348427046233e409581ff014501de003805109d6243c1fe8e9b06f611a402989170c260c2c4894025800e0144275890f07fa3a6c1bd846900a6245c279886309aa01cc01280758c2616343ed815d03f101ce0da855d05290096003805106f613cc43184eb121e0ff42358e9b08d2014c48b84d5120a20bc190876b00be1de43cf8b07097e130431e80730f9a26ac3ff87db004a07dc67c85f10c1a189a039c00700a213ac48783fd1d360dec482882f068233e41f3891280bf20bc190876b00d2001c028837b09d6243c5ea83fd00663a6c2348053122e13cc43184d5120a1f4c40387e50f920d0402f80c911de029416980d100e617dc313860b0676064400b407383ee33e45914069800e01441bd84eb121e0ff474d8053122e13cc43184d5120a20bc46b81310206368412b846b04561f4c40387e50f920d04489805f8b5217c41478aed07ae0f9c1138cf908261e5c0da87b31aa1014e003805100be0074034805309d63482029c01d00be014c034406b8c220eec40b88130e8a1e1c13e8a8080d3001c02880690c9213ea034c0070942014202fc00700a200d41bd800113f22624122801d00d627c4034802300be0b2c18c865905e607c42da823b0d4a177c51084b7023d01ae00e89130b5200d4003805106f6000443189f9121e09142708989120a20bc46b813100d6095c1b7874309ea2bd401182b7016101ae08e80cf022501a61228677000e0144275890f06f62f5408a8989000e0144406808d0d4d014e003805117aa243c3648397035a048420f853102d901061df8702805f133c0d68120800f010452e800712260fa405d88bd10c6260406584e7005e17d4106810f15f500be4898053001a00bc48b405385ce01060038913017622f4482882f121e01d44318041122e17c400e84d900ee0ff403e862301220414083822b08da01aa020c0bb117a20bc003891300ea218c26c81670081001e48980bb117a059c46b800710c601a426c8053122e010613f8059003a11a40204053801a0162003c913017622f4065800703e6243a003c66d1226001c039836f00a60fa448b85f10cf6062c00e4073817622f4003866d122601cc48b85f118f20b4c00e845f04b501ce33680071226014e33b801d070605ac017c46901ee00ba003c66d122602ec45e8165001a245c4c4867701ce038c2638a2f000e0c4c1878053022635d416982350fd60a645fb88ef069601ca003c66d017622f44898165001a245c33b80e7098e)) (q (ReplayFast.packedGroup 6 0xae40b385f1003219ec00d85a90c2235a400b8cbb0fb61f9c3ee86a107ae157c4d587e90dce1f0c2c189871baa0bac012402782ce00242f8801b0006006433d817302ee139408d80cb0ffa202440188051916129c40586e70f8a1e241e983ef08f211ec600818d0286340c07980a10d6d004600e8019003e003401b895f10ee333c00d8003004621dc06580190236139449988510c22002400382ad07d211a404480290be617ac335802711d600ac00885a7021a0e7c16982f502a20aaa008c4e502ce006400482bb006230d46198010805701340e18032804f11a400480190c2202242f480cb09ca006c17c80270056016c1028034806f006400f800700360bf4045836f036200dc4368ba30a26295c3d987b910161e245e58d690cf2271201ec145008d00de00c801f000e006c17e808b034218440018009006e058c03f803d0246023c2348088807b008c11e8e1e806f006c04581b105fa0dbc00485a90032000c01182ad00d200b40a885a7009e2f6c40b880f0dce1f0c182815300c61ab416186a904de03945d5804909ca046c58440358012006c546836b0bd61d5420a4033827a2ee420840318196205c4078739133a1f0c20c8d64805700641bf8032804f002400c861108d202242f585f307d216a42728661094a32ac3c58795009a26ac40580ff130e00461458412801b009c00c801f000e006c156869d0006008c0068367029a3af417a804500ba004416380f4801b00340044027803a006413a8d71001216a400c801f000e0014013801b0006008c0b383e908d218440448d3f0bd217cc2f5803f07aa00c401580290cd613bc08880350a3e2b443c5878f13561edc4c381bd178a162a01ac0190c22002423480890bd2006c1568003004605341e2836f0066169c022805d01da0b1c3f84033801216a41f48167003218442348d3f07aa00fc04485eb0be61a1c12683bb0452203c4ce87c30592021408b40318032002406086790d4d009e52e8ed08037006400f8007003619ec01a801d0062202c29e8bca803700cc01a801b06f61284327864d0c92021c14285b8803700240198019003e001c01a801d00b200dc173801b024e25a4013852d00e60d442d34035803a0064019803513f22f5450a89dd0136321201ac033003611a400e80090bea024c00c403381aa008c01a803300ce002410680190bea00744fc8a9104a625a201ac009004600cc01a895f06ea1f044d5801d00320024574845b12d219ac33b403586c6009e00c801f000e02fc0ad80751cd61aa43458027055d00ce011800903520062013c615004d00c600480190c221f043ed80551ba9009e2268026805b0f3c1e381510089006601680030031009609e8137009a040c07d831f0901006600c803306ce008a00cc02d0006010c01288d1005a006401a800110ee091401e81bb01860ab44fc867712d2135401888eb01a60f1a018c0c7028d009601680191312344401882451312009417e80d900a5010e01680190066010c028895f199e21da028c8d103a2387a021c02d003200741928989055a0f1c122805f01b20ac435480770085011e06d8866806700cc00c403d855a00f2016c02d0032011c1a88033807a0ad418a803302ae0f22023c5a701b2095201ec3c7079e0544019402d8032008c122893d014a036403e811d07920f1c0d1807a805723ac000800d11c10066003801906ba00f200cc03d006a001c0168061005600640288065008d00ae63d8a1500550186003800901be050417b81b300a100b60168006808f31ec02382f080bf2624353405b84f609cc02e80610fe63a4a015c0d7005500d602d803500be00cc4c483c90102042c24286a8804f056c06e802702bd014e1b882dc8087396416e40358012016c01a819312be05944b4804300a6001400e8de910ed010e02181650326257c122806d00de04fa036c0bf0791010e0b2819312be034c07c803300da0c5409f8042806b016c01a807881030f241e381d300f501e61228079023a02940404035811a016c0848034811b01e402d40818192169a01ac537091a00d2036c1e500d901e602f803280db0e3c04b405b8326001c028803d00b200641af8036807b001c001802d805a008a01bc21510ed00ae0748036801300f4466800912ee0d9c0154053814e02fc06983cd062a042408e810b019a2f4a015c03d119a00244bb8365007a2334016802a8023017406e8011027204a426e82e900a6093c09a402b801225dc01e88cd0056244c02d815102ae011410483c680b70acc489402b869e23f2004c009122600f401688cc804b0c9400e4009804a016c13c800910e6007401e88cd125621240158363022a39ac347823d028a144c0ad88e71dae0c742ea85d900f22594335807d0c2204ec27280cb02ce1f6c3ee880b133a2b741458bc3094a01b4103809480fb03640894079819601e202dc025007a233415882a31dae1a3402d86a900fa020413482210291002600e805914ba25945ea800880f301e45a5407582b61ab2012c0250d161a9a012c0751dae00f446680251dde01f61a688fc80ef14040b440758d1a1a9a039c68f1cd60dcc77740698152055c0a88209013d017e0f28d1a807b00f44bb8a1500be01a43e88a9905ee23f41aa80e880bf000c01e897705a20bc41b480d6807b017c489803d00e601d403e829f078e) (q (ReplayFast.packedGroup 5 0x64003801b003e34441b889f917aa296a004c007003235c401484eb0906009c008841f02d90006003800d006e008c000800b001223aa005c01b02aa00ca004c3670009000600e80370046000400d80171a220dc400f80151216002c0ca80130012071c00787e0803f006c15185430d59005e0028035002e0d9c01f4017800200141b3847500130064003800509be156c1dc81030081001600c802f006a006c0048005123e005c49985f1001200d448f800110ca0f641e983d5000e13a4731401782961ab468882c305f60dc4151801307a1001600d8069002e00f400d80210062001400b803d0036007c01085e90032001c001811b0046007400c837f0576001c0048bdb0a7e205c23787390e8a02bc1254021802e00f40a586ac803f052c73585a6802f001400d80170006008c0b3801f0032001c01a895f004200742d380290c221a1c27484691b561b2200fc01b002e000c011801f02ce0064003803512be00842d3868708d2007430880290d9a32ea00fc009003600d400b80030046006400384390bd60edc342855909fa002400c80210b4e0aec04c801c802f001c00c867b00120ecc00d80030046059c2f880170d421ff440288071356202c3c487bb003a16a43088cd1179629e431c86290072015a00bc009002e17c400d80070006008c0b380190cf6001400e86110afe006430880090b52001c00d80030be2008c0b3867b003e11a465d401f8032006c0038003023600242f8866d004616042c1862700561f9c06485a70dce306c5264017800a0494003801b0032002400f80030046005c475812f003a00842d389cf12d213ac241866b00d5005e00d80030046005c010834f11a9008600d82ad0059005e00c801b000a000c01180e10766007400485a9063a005c01d8ccb0c71005e18e8007006a0092002c0170086001433680208087005c00e804310ee001c00c867b006a21b400485f117aa35a443787db09d60712021c005002f010c00e83b3003e01c443b885f000e006433d8009103216a400d8003004617c400b86a1069e144c0b78a970c75010e01e8043045e012a021c001007b00d400d8ba306e200f201fc95f000221da01ac491003f0034003c01b0032007c0038035017e022a01ac0350032007c003801b015500d601a85a6806f006c001403580360d3405a40338d5a00c668883ac805f007c00340279692004601784c8801b00440068019003e001c00d80030046009c01888e1003a00240b385f100321a743088d690fb63af44d5822d010500c600c801b0006003400f80110046009c436811b107a009400e402b8be2189c3ee82eb17d5009627484690012) (ReplayFast.packedGroup 0 0xe0034000801b0006008c002866d003a002c1b380088017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296177 : (runProg 6 (evenMask 217) (s2296177,get4 s2296177 0) p2296177).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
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
  intro h30 h36 h56 h58 h64 h84 h92 h116 h122 h124 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296177 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u65 Z856 65),(R (R Z1814 u100 100) u115 115),Z2799⟩,⟨⟨(R u71 Z322 71),Z3964,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1137 7),Z2086,(R u57 Z3112 57)⟩,⟨⟨Z500,Z4063,Z500,Z500⟩,Z1363,(R u101 Z2304 101),Z3430⟩,⟨Z700,Z1568,Z2437,Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3901,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z902 84),(R u101 Z1892 101),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z367 71),Z4002,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u56 Z1191 56),(R Z2141 u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z544,Z4086,Z544,Z544⟩,Z1406,Z2343,Z3505⟩,⟨(R u71 Z739 71),Z1591,(R Z2484 u128 128),Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3923,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u116 (R u84 Z1009 84) 116),(R u101 Z1934 101),(R u57 Z2926 57)⟩,⟨⟨Z450,Z4021,Z450,Z450⟩,(R u57 Z1248 57),Z2195,(R Z3258 u128 128)⟩,⟨⟨Z576,Z4117,Z576,Z576⟩,Z1499,Z2371,Z3577⟩,⟨Z775,Z1623,(R (R Z2565 u52 52) u58 58),Z3775⟩⟩,⟨⟨⟨Z290,Z3944,Z290,Z290⟩,Z1103,Z2011,(R u57 Z3012 57)⟩,⟨⟨Z479,Z4041,Z479,Z479⟩,(R u30 Z1293 30),(R u36 Z2232 36),Z3333⟩,⟨⟨Z631,Z4139,Z631,Z631⟩,(R u30 Z1516 30),Z2395,Z3616⟩,⟨Z801,(R u101 (R u65 Z1704 65) 101),(R u101 Z2740 101),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,Z871,(R (R u36 Z1839 36) u52 52),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u71 Z331 71),Z3969,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1148 7),(R u121 Z2102 121),(R u121 Z3132 121)⟩,⟨⟨Z514,Z4068,Z514,Z514⟩,Z1378,(R u101 Z2313 101),Z3436⟩,⟨(R Z704 u94 94),Z1574,Z2446,Z3703⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3905,(R u65 Z65 65),(R u65 Z65 65)⟩,Z932,(R u101 Z1899 101),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u1 Z389 1),Z4007,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u84 Z1209 84),Z2156,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z549,Z4090,Z549,Z549⟩,Z1473,Z2353,Z3522⟩,⟨(R u71 Z746 71),Z1597,(R u57 Z2490 57),Z3749⟩⟩,⟨⟨⟨Z141,(R Z3927 u114 114),Z141,Z141⟩,Z1023,(R u101 Z1939 101),(R u121 Z2935 121)⟩,⟨⟨Z455,Z4026,Z455,Z455⟩,(R u57 Z1254 57),Z2217,(R Z3262 u128 128)⟩,⟨⟨Z583,(R Z4121 u114 114),Z583,Z583⟩,(R u30 Z1504 30),Z2375,Z3591⟩,⟨Z779,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2611,Z3782⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3949,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1109,(R u56 (R u36 Z2028 36) 56),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z483,(R Z4045 u115 115),Z483,Z483⟩,Z1302,(R u36 Z2241 36),Z3376⟩,⟨⟨(R Z651 u69 69),Z4145,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u30 Z1520 30),Z2409,Z3620⟩,⟨Z808,(R u36 Z1726 36),Z2753,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,Z884,(R (R u36 Z1844 36) u52 52),(R u56 Z2811 56)⟩,⟨⟨(R u7 Z339 7),Z3973,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1163 71),Z2117,(R u121 Z3142 121)⟩,⟨⟨Z523,Z4072,Z523,Z523⟩,(R Z1389 u92 92),Z2325,Z3449⟩,⟨(R u7 Z716 7),Z1582,(R Z2460 u64 64),Z3712⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3910,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z944 84),(R u37 Z1906 37),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z4011 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u84 Z1220 84),(R Z2168 u122 122),Z3225⟩,⟨⟨Z560,(R Z4094 u115 115),Z560,Z560⟩,Z1489,Z2361,Z3564⟩,⟨Z758,Z1605,(R u57 Z2503 57),Z3757⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3935,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1058,(R u37 (R u7 Z1962 7) 37),(R u121 Z2940 121)⟩,⟨⟨Z467,Z4032,Z467,Z467⟩,(R u121 Z1271 121),Z2221,Z3319⟩,⟨⟨(R Z596 u92 92),Z4129,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u30 Z1508 30),Z2379,Z3602⟩,⟨Z790,Z1659,(R Z2618 u52 52),Z3789⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3953,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1123 u94 94),Z2052,(R u121 Z3038 121)⟩,⟨⟨Z488,Z4052,Z488,Z488⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u124 Z2261 124),Z3386⟩,⟨⟨Z680,Z4151,Z680,Z680⟩,Z1554,Z2420,Z3652⟩,⟨(R u1 Z817 1),Z1731,(R u56 Z2764 56),Z3840⟩⟩⟩,⟨⟨⟨⟨Z35,Z3895,Z35,Z35⟩,(R u84 Z891 84),(R u37 (R Z1888 u5 5) 37),Z2821⟩,⟨⟨(R u7 Z344 7),Z3979,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1171 71),Z2128,(R u121 Z3150 121)⟩,⟨⟨Z535,Z4078,Z535,Z535⟩,Z1393,Z2335,Z3488⟩,⟨(R u7 Z725 7),Z1586,Z2466,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3919,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z999 84),(R u37 Z1913 37),(R u57 Z2922 57)⟩,⟨⟨Z436,Z4017,Z436,Z436⟩,(R u57 Z1239 57),Z2185,(R Z3234 u64 64)⟩,⟨⟨Z570,Z4102,Z570,Z570⟩,(R Z1495 u94 94),Z2367,Z3570⟩,⟨Z770,(R u30 Z1609 30),Z2551,Z3761⟩⟩,⟨⟨⟨Z284,Z3939,Z284,Z284⟩,Z1076,(R u101 (R u71 Z1988 71) 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z473,Z4036,Z473,Z473⟩,(R u121 Z1279 121),(R u36 Z2225 36),Z3325⟩,⟨⟨Z602,Z4133,Z602,Z602⟩,(R u30 Z1512 30),Z2385,Z3612⟩,⟨Z797,(R u37 (R u1 Z1678 1) 37),(R u101 Z2729 101),Z3823⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3959,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1127 u94 94),(R u57 Z2070 57),Z3105⟩,⟨⟨Z493,Z4057,Z493,Z493⟩,Z1341,Z2276,Z3403⟩,⟨⟨Z689,(R Z4157 u114 114),Z689,Z689⟩,Z1560,Z2432,Z3658⟩,⟨(R u65 Z840 65),(R (R Z1761 u100 100) u114 114),(R u56 Z2768 56),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3876,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z859,(R u36 Z1819 36),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨(R u71 Z327 71),Z3965,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1139 7),(R u121 Z2093 121),(R u57 Z3116 57)⟩,⟨⟨Z503,Z4064,Z503,Z503⟩,Z1364,(R u101 Z2307 101),Z3432⟩,⟨(R Z701 u94 94),Z1569,Z2439,Z3670⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3902,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z904 84),(R u101 Z1895 101),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z368 71),Z4003,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u56 Z1197 56),(R Z2142 u58 58),Z3192⟩,⟨⟨Z545,Z4087,Z545,Z545⟩,Z1447,Z2345,Z3506⟩,⟨(R u71 Z740 71),Z1592,(R Z2485 u128 128),Z3733⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3924,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u116 (R u84 Z1012 84) 116),(R u101 Z1936 101),(R u57 Z2927 57)⟩,⟨⟨Z452,Z4023,Z452,Z452⟩,(R u57 Z1250 57),Z2197,(R Z3259 u128 128)⟩,⟨⟨Z577,Z4118,Z577,Z577⟩,(R u30 Z1501 30),Z2372,Z3578⟩,⟨Z776,(R Z1631 u64 64),(R Z2566 u58 58),Z3776⟩⟩,⟨⟨⟨Z293,Z3945,Z293,Z293⟩,Z1105,(R u36 Z2022 36),(R u57 Z3013 57)⟩,⟨⟨Z480,Z4042,Z480,Z480⟩,Z1296,(R u36 Z2234 36),Z3335⟩,⟨⟨Z635,Z4140,Z635,Z635⟩,(R u30 Z1517 30),Z2401,Z3617⟩,⟨Z803,Z1712,(R u101 Z2742 101),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,Z873,(R u36 Z1840 36),Z2806⟩,⟨⟨(R u71 Z332 71),Z3970,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1149 7),(R u121 Z2106 121),(R u121 Z3136 121)⟩,⟨⟨Z519,Z4069,Z519,Z519⟩,Z1381,(R u101 Z2316 101),Z3437⟩,⟨Z705,Z1577,(R Z2456 u64 64),Z3707⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3906,(R u65 Z66 65),(R u65 Z66 65)⟩,Z935,(R u101 Z1901 101),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z410,Z4008,Z410,Z410⟩,Z1210,(R Z2164 u122 122),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z551,(R Z4091 u114 114),Z551,Z551⟩,Z1484,Z2354,Z3545⟩,⟨(R u71 Z748 71),Z1598,(R u57 Z2493 57),Z3752⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z3928 u114 114),(R u36 Z156 36),(R u36 Z156 36)⟩,(R Z1044 u5 5),(R u101 Z1940 101),(R u121 Z2936 121)⟩,⟨⟨Z456,Z4027,Z456,Z456⟩,(R u121 Z1265 121),Z2218,Z3263⟩,⟨⟨Z585,(R Z4122 u115 115),Z585,Z585⟩,(R u30 Z1505 30),Z2376,Z3595⟩,⟨Z785,(R (R Z1656 u94 94) u128 128),Z2613,Z3784⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3950,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1112,(R u36 Z2029 36),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z484,Z4048,Z484,Z484⟩,(R u30 Z1305 30),(R u124 Z2252 124),Z3382⟩,⟨⟨Z652,Z4146,Z652,Z652⟩,(R u30 Z1524 30),Z2411,Z3641⟩,⟨Z809,(R u36 Z1727 36),(R u56 Z2754 56),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z885 u20 20),(R u37 Z1873 37),(R u56 Z2813 56)⟩,⟨⟨(R u7 Z340 7),(R Z3974 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1165 71),Z2122,(R u121 Z3143 121)⟩,⟨⟨Z525,(R Z4073 u114 114),Z525,Z525⟩,(R Z1390 u92 92),Z2329,Z3463⟩,⟨(R u7 Z720 7),Z1583,(R Z2461 u64 64),Z3713⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3912,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z945 84),(R u37 Z1907 37),(R u57 Z2919 57)⟩,⟨⟨(R u65 Z422 65),(R Z4012 u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1222,(R Z2169 u122 122),Z3231⟩,⟨⟨Z563,Z4099,Z563,Z563⟩,Z1490,Z2362,Z3566⟩,⟨Z764,Z1606,(R u121 Z2532 121),Z3758⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3936,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1067,(R u37 (R u7 Z1971 7) 37),(R u121 Z2941 121)⟩,⟨⟨Z469,Z4033,Z469,Z469⟩,(R u121 Z1274 121),Z2222,Z3321⟩,⟨⟨(R Z597 u92 92),Z4130,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u30 Z1509 30),Z2381,Z3603⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),(R Z2619 u52 52),Z3791⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z3954 u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1124 u94 94),(R (R Z2060 u100 100) u120 120),(R u121 Z3041 121)⟩,⟨⟨Z489,Z4054,Z489,Z489⟩,(R (R Z1338 u92 92) u122 122),(R u124 Z2265 124),Z3388⟩,⟨⟨Z682,Z4152,Z682,Z682⟩,Z1557,Z2421,Z3653⟩,⟨(R u1 Z825 1),Z1737,(R u56 Z2765 56),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3896,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z892 84),(R u101 Z1889 101),Z2847⟩,⟨⟨(R u71 Z362 71),Z3999,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1172 71),Z2135,Z3155⟩,⟨⟨Z538,Z4083,Z538,Z538⟩,Z1395,Z2340,Z3491⟩,⟨Z728,Z1588,Z2468,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3920,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u116 (R u84 Z1000 84) 116),Z1931,(R u57 Z2923 57)⟩,⟨⟨Z440,Z4018,Z440,Z440⟩,(R u57 Z1242 57),Z2191,(R Z3235 u64 64)⟩,⟨⟨Z571,Z4114,Z571,Z571⟩,(R Z1496 u94 94),Z2368,Z3572⟩,⟨Z771,(R u30 Z1617 30),Z2560,Z3762⟩⟩,⟨⟨⟨Z285,Z3941,Z285,Z285⟩,(R u30 Z1087 30),(R u101 (R u71 Z1997 71) 101),Z2999⟩,⟨⟨Z476,Z4037,Z476,Z476⟩,(R u121 Z1280 121),Z2227,Z3327⟩,⟨⟨(R Z621 u5 5),(R Z4134 u114 114),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 Z1513 30),Z2388,Z3613⟩,⟨Z798,(R u101 (R u65 Z1692 65) 101),(R u101 Z2732 101),Z3826⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3961,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1128 u94 94),(R u57 Z2074 57),(R u57 Z3106 57)⟩,⟨⟨Z496,Z4058,Z496,Z496⟩,Z1349,(R u37 Z2278 37),Z3424⟩,⟨⟨Z691,(R Z4160 u115 115),Z691,Z691⟩,Z1562,Z2434,Z3661⟩,⟨(R u65 Z843 65),Z1765,Z2770,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3877,(R u65 Z19 65),(R u65 Z19 65)⟩,Z864,(R u36 Z1822 36),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u71 Z328 71),Z3966,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1143 7),(R u121 Z2096 121),(R u57 Z3117 57)⟩,⟨⟨Z509,Z4065,Z509,Z509⟩,Z1365,(R u101 Z2310 101),Z3433⟩,⟨(R Z702 u94 94),Z1571,Z2440,Z3672⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3903,(R u65 Z63 65),(R u65 Z63 65)⟩,Z907,(R u101 Z1896 101),(R u56 Z2869 56)⟩,⟨⟨(R u71 Z369 71),Z4004,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u56 Z1202 56),(R Z2143 u58 58),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z546,Z4088,Z546,Z546⟩,(R u30 Z1449 30),Z2346,Z3519⟩,⟨(R u71 Z742 71),Z1594,(R Z2486 u128 128),Z3742⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3925,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u116 (R u84 Z1015 84) 116),(R u101 Z1937 101),(R u57 Z2928 57)⟩,⟨⟨Z453,Z4024,Z453,Z453⟩,(R u57 Z1251 57),Z2200,(R Z3260 u128 128)⟩,⟨⟨Z579,Z4119,Z579,Z579⟩,(R u30 Z1502 30),Z2373,Z3579⟩,⟨Z777,(R (R Z1653 u92 92) u94 94),(R (R Z2567 u52 52) u58 58),Z3778⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3946,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1106,(R u56 (R u36 Z2023 36) 56),(R u57 Z3014 57)⟩,⟨⟨Z481,Z4043,Z481,Z481⟩,(R u30 Z1299 30),Z2236,Z3337⟩,⟨⟨Z644,(R Z4141 u114 114),Z644,Z644⟩,(R u30 Z1518 30),Z2406,Z3618⟩,⟨Z804,(R u36 Z1723 36),(R u101 Z2745 101),Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,Z882,(R (R u36 Z1842 36) u52 52),(R u56 Z2807 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3971,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1158 71),(R u121 Z2109 121),(R u121 Z3137 121)⟩,⟨⟨Z520,Z4070,Z520,Z520⟩,Z1384,(R u101 Z2317 101),Z3439⟩,⟨(R u7 Z713 7),Z1580,Z2457,Z3708⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3908,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z938 u20 20),(R u101 (R Z1904 u69 69) 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u65 Z415 65),Z4009,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1213 84),(R Z2166 u122 122),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z554,(R Z4092 u114 114),Z554,Z554⟩,Z1485,Z2358,Z3546⟩,⟨(R u71 Z749 71),Z1603,(R u57 Z2497 57),Z3754⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z3929 u115 115),(R u36 Z159 36),(R u36 Z159 36)⟩,Z1051,(R u101 Z1941 101),(R u121 Z2937 121)⟩,⟨⟨Z459,(R Z4028 u114 114),Z459,Z459⟩,(R u121 Z1268 121),Z2219,Z3317⟩,⟨⟨(R Z593 u92 92),(R Z4123 u115 115),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u30 Z1506 30),Z2377,Z3599⟩,⟨Z787,(R (R Z1657 u92 92) u128 128),(R Z2615 u52 52),Z3786⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3951,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1115,(R u56 (R u36 Z2030 36) 56),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z485,Z4049,Z485,Z485⟩,(R Z1312 u58 58),(R u124 Z2255 124),Z3384⟩,⟨⟨(R u30 Z668 30),(R Z4147 u114 114),(R u30 Z668 30),(R u30 Z668 30)⟩,(R u30 Z1525 30),Z2414,Z3644⟩,⟨Z811,(R u36 Z1728 36),(R u56 Z2755 56),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3885,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z887 u20 20),(R u37 Z1879 37),(R u56 Z2815 56)⟩,⟨⟨(R u7 Z341 7),(R Z3975 u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1167 71),Z2124,(R u121 Z3144 121)⟩,⟨⟨Z526,(R Z4074 u115 115),Z526,Z526⟩,(R Z1391 u92 92),Z2330,Z3467⟩,⟨(R u7 Z722 7),Z1584,Z2462,Z3715⟩⟩,⟨⟨⟨Z87,Z3913,Z87,Z87⟩,(R u84 Z948 84),(R u37 Z1908 37),(R u57 Z2920 57)⟩,⟨⟨(R u65 Z424 65),Z4015,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1225 84),Z2170,(R Z3232 u64 64)⟩,⟨⟨Z568,Z4100,Z568,Z568⟩,Z1493,Z2365,Z3568⟩,⟨Z765,(R u30 Z1607 30),(R (R Z2537 u114 114) u115 115),Z3759⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3937,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1973 7) 37),(R u121 Z2942 121)⟩,⟨⟨Z470,Z4034,Z470,Z470⟩,(R u121 Z1276 121),Z2223,Z3322⟩,⟨⟨(R Z598 u92 92),Z4131,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u30 Z1510 30),Z2382,Z3604⟩,⟨Z795,(R u37 (R u1 Z1672 1) 37),Z2700,Z3792⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z3955 u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1125,Z2064,(R u124 (R u116 Z3086 116) 124)⟩,⟨⟨Z490,Z4055,Z490,Z490⟩,(R (R Z1339 u94 94) u122 122),(R u124 Z2268 124),Z3390⟩,⟨⟨Z683,(R (R Z4153 u114 114) u115 115),Z683,Z683⟩,Z1558,Z2427,Z3654⟩,⟨(R u1 Z827 1),Z1756,(R u56 Z2766 56),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3897,(R u1 Z39 1),(R u1 Z39 1)⟩,Z895,(R u101 Z1890 101),(R (R Z2855 u115 115) u120 120)⟩,⟨⟨(R u71 Z365 71),Z4000,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1175 71),(R Z2138 u58 58),Z3158⟩,⟨⟨Z540,Z4084,Z540,Z540⟩,Z1397,Z2341,Z3495⟩,⟨(R u71 Z733 71),Z1589,Z2474,Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3921,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u116 (R u84 Z1003 84) 116),(R u101 Z1932 101),(R u57 Z2924 57)⟩,⟨⟨Z441,Z4019,Z441,Z441⟩,(R u57 Z1244 57),Z2193,(R Z3236 u64 64)⟩,⟨⟨Z572,Z4115,Z572,Z572⟩,(R Z1497 u94 94),Z2369,Z3574⟩,⟨Z773,(R u30 Z1618 30),(R (R Z2562 u52 52) u58 58),Z3763⟩⟩,⟨⟨⟨Z287,Z3942,Z287,Z287⟩,(R u30 Z1091 30),(R u101 (R u71 Z1999 71) 101),(R u57 Z3010 57)⟩,⟨⟨Z477,Z4039,Z477,Z477⟩,Z1282,(R u36 Z2228 36),Z3328⟩,⟨⟨(R Z623 u5 5),(R Z4135 u115 115),(R Z623 u5 5),(R Z623 u5 5)⟩,(R u30 Z1514 30),Z2389,Z3614⟩,⟨Z799,(R u101 (R u65 Z1698 65) 101),(R u101 Z2736 101),Z3827⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3962,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1129,(R u57 Z2076 57),(R u57 Z3110 57)⟩,⟨⟨Z497,(R Z4059 u114 114),Z497,Z497⟩,Z1355,(R u37 Z2281 37),Z3425⟩,⟨⟨Z693,(R Z4161 u115 115),Z693,Z693⟩,Z1563,Z2435,Z3663⟩,⟨(R u65 Z847 65),(R u36 Z1773 36),Z2772,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,Z869,(R u36 Z1831 36),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u71 Z330 71),Z3967,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1146 7),(R u121 Z2100 121),(R u57 Z3118 57)⟩,⟨⟨Z512,Z4066,Z512,Z512⟩,Z1366,(R u101 Z2311 101),Z3434⟩,⟨(R Z703 u94 94),Z1572,Z2444,Z3675⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3904,(R u65 Z64 65),(R u65 Z64 65)⟩,Z917,(R u101 Z1898 101),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z386,Z4006,Z386,Z386⟩,(R Z1203 u20 20),Z2144,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z548,Z4089,Z548,Z548⟩,(R u30 Z1450 30),Z2348,Z3521⟩,⟨(R u71 Z745 71),Z1595,(R Z2487 u128 128),Z3746⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3926,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1938 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z454,Z4025,Z454,Z454⟩,(R u57 Z1253 57),Z2203,(R Z3261 u128 128)⟩,⟨⟨Z581,(R Z4120 u114 114),Z581,Z581⟩,(R u30 Z1503 30),Z2374,Z3589⟩,⟨Z778,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2606,Z3780⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3947,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1108,(R u56 Z2025 56),(R u57 Z3015 57)⟩,⟨⟨Z482,(R Z4044 u114 114),Z482,Z482⟩,(R u30 Z1300 30),(R u36 Z2238 36),Z3339⟩,⟨⟨(R Z647 u69 69),(R Z4142 u115 115),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u30 Z1519 30),Z2408,Z3619⟩,⟨Z806,(R u36 Z1724 36),Z2748,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,Z883,(R (R u36 Z1843 36) u52 52),(R u56 Z2808 56)⟩,⟨⟨Z334,Z3972,Z334,Z334⟩,(R u71 Z1161 71),Z2112,(R u121 Z3138 121)⟩,⟨⟨Z522,Z4071,Z522,Z522⟩,(R Z1388 u92 92),(R u101 Z2320 101),Z3443⟩,⟨(R u7 Z714 7),Z1581,(R Z2458 u64 64),Z3710⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3909,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z940 u20 20),Z1905,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z418 65),Z4010,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1219 84),(R Z2167 u122 122),Z3211⟩,⟨⟨Z558,(R Z4093 u115 115),Z558,Z558⟩,Z1487,Z2359,Z3563⟩,⟨(R u71 Z751 71),Z1604,(R u57 Z2499 57),Z3756⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z3930 u115 115),(R u84 Z179 84),(R u84 Z179 84)⟩,Z1054,Z1957,(R u121 Z2938 121)⟩,⟨⟨Z460,(R Z4029 u115 115),Z460,Z460⟩,(R u121 Z1270 121),Z2220,Z3318⟩,⟨⟨(R Z595 u92 92),Z4128,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u30 Z1507 30),Z2378,Z3601⟩,⟨Z788,(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z2616 u52 52),Z3787⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3952,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1121,(R u56 Z2031 56),(R u121 Z3037 121)⟩,⟨⟨Z486,Z4050,Z486,Z486⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u124 Z2259 124),Z3385⟩,⟨⟨Z679,(R Z4148 u115 115),Z679,Z679⟩,Z1553,Z2418,Z3651⟩,⟨(R u1 Z814 1),Z1729,Z2760,Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3886,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z890 u20 20),(R u37 Z1880 37),Z2817⟩,⟨⟨(R u7 Z343 7),Z3978,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1169 71),Z2126,(R u121 Z3149 121)⟩,⟨⟨Z529,Z4077,Z529,Z529⟩,(R Z1392 u92 92),Z2332,Z3469⟩,⟨(R u7 Z723 7),Z1585,Z2465,Z3716⟩⟩,⟨⟨⟨Z88,Z3914,Z88,Z88⟩,(R Z969 u115 115),(R u37 Z1910 37),(R u57 Z2921 57)⟩,⟨⟨(R u65 Z431 65),Z4016,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1235,Z2179,(R Z3233 u64 64)⟩,⟨⟨Z569,Z4101,Z569,Z569⟩,(R Z1494 u94 94),Z2366,Z3569⟩,⟨Z768,(R u30 Z1608 30),Z2548,Z3760⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3938,(R Z268 u5 5),(R Z268 u5 5)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1974 7) 37),(R u121 Z2944 121)⟩,⟨⟨Z472,Z4035,Z472,Z472⟩,(R u121 Z1277 121),Z2224,Z3324⟩,⟨⟨Z599,Z4132,Z599,Z599⟩,(R u30 Z1511 30),Z2383,Z3610⟩,⟨Z796,(R u37 (R u1 Z1677 1) 37),Z2722,Z3803⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3958,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1126 u94 94),(R u57 Z2067 57),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z492,Z4056,Z492,Z492⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2271 u100 100),Z3401⟩,⟨⟨Z685,(R Z4156 u114 114),Z685,Z685⟩,Z1559,Z2430,Z3656⟩,⟨(R u1 Z830 1),(R (R Z1759 u100 100) u114 114),(R u56 Z2767 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3898,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u84 Z901 84),(R u101 Z1891 101),(R (R Z2857 u115 115) u120 120)⟩,⟨⟨(R u71 Z366 71),Z4001,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1182,(R Z2140 u58 58),(R u30 Z3167 30)⟩,⟨⟨Z541,Z4085,Z541,Z541⟩,Z1400,Z2342,Z3501⟩,⟨(R u71 Z736 71),Z1590,(R Z2482 u128 128),Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3922,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u116 (R u84 Z1006 84) 116),(R u101 Z1933 101),(R u57 Z2925 57)⟩,⟨⟨Z444,Z4020,Z444,Z444⟩,(R u57 Z1245 57),Z2194,Z3237⟩,⟨⟨Z574,Z4116,Z574,Z574⟩,(R Z1498 u94 94),Z2370,Z3575⟩,⟨Z774,(R u30 Z1620 30),(R (R Z2563 u52 52) u58 58),Z3764⟩⟩,⟨⟨⟨Z289,Z3943,Z289,Z289⟩,(R u30 Z1094 30),(R u101 (R u71 Z2000 71) 101),(R u57 Z3011 57)⟩,⟨⟨Z478,Z4040,Z478,Z478⟩,Z1288,Z2230,Z3331⟩,⟨⟨Z628,Z4138,Z628,Z628⟩,(R u30 Z1515 30),Z2392,Z3615⟩,⟨Z800,(R u101 (R u65 Z1703 65) 101),(R u101 Z2738 101),Z3828⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3963,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨⟨Z499,(R Z4060 u115 115),Z499,Z499⟩,Z1362,Z2299,Z3427⟩,⟨⟨(R Z699 u94 94),Z4167,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1566,Z2436,Z3665⟩,⟨(R u65 Z849 65),Z1791,Z2788,Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296177 ok2296177)
