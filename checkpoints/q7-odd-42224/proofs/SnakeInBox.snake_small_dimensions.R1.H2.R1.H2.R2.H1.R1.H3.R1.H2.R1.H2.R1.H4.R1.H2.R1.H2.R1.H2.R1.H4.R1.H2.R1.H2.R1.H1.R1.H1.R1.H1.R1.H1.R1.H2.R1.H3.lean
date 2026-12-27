import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478430 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138550679928886) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 130304007577765) (lf 696393) (lf 115457101795695841518534718)) (node (node (lf 1433735) (lf 15435874383) (lf 1433735) (lf 1433735)) (lf 855784546461073558) (lf 8634112179769926238370) (lf 3309867)) (node (lf 84122707067016) (lf 140750441922736) (lf 15772442795) (lf 3219847)) (node (lf 11208532131) (lf 6241755205) (lf 1007699) (lf 16644243480))) (node (node (node (lf 4630814725) (lf 12885450816) (lf 4630814725) (lf 4630814725)) (lf 16040452263) (lf 1810525) (lf 141304358904001)) (node (node (lf 10134659219) (lf 139652204838996) (lf 10134659219) (lf 10134659219)) (lf 68723570860061) (lf 108203214782563847118798886) (lf 3506497)) (node (lf 85837127663781805736280084) (lf 97926090784102505085681668) (lf 139104396091597) (lf 10201653272)) (node (lf 15369281699) (lf 778319) (lf 8523800663) (lf 131951865233436))) (node (node (node (lf 1630343) (lf 1695939) (lf 1630343) (lf 1630343)) (lf 8855301943827497320592) (lf 1135028616763703500) (lf 3449251)) (node (node (lf 117108525703317) (lf 16644964464) (lf 117108525703317) (lf 117108525703317)) (lf 69823216705567) (lf 62129454243913) (lf 3424597)) (node (lf 10671579287) (lf 98531217821735768159698950) (lf 110621361578709332567638062) (lf 1695879)) (node (lf 88858040197222780681601030) (lf 941365585509941392) (lf 8523833403) (lf 126455112319016))) (node (node (node (lf 1155085) (lf 13422420040) (lf 1155085) (lf 1155085)) (lf 1458324) (lf 6376005665) (lf 3277079)) (node (lf 87421443301523) (lf 140200551833775) (lf 132506789388489) (lf 3285391)) (node (lf 35736342700049) (lf 745551) (lf 13577312605488242360368) (lf 85772107743256)) (node (lf 89464347826477860678582280) (lf 120960574963908) (lf 114852565098911132447113276) (lf 2031788)))) (node (node (node (node (lf 1597573) (lf 13087752250) (lf 1597573) (lf 1597573)) (lf 1062946280693907596) (lf 1794139) (lf 141304358887615)) (node (node (lf 927837191354318982) (lf 2031695) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737953443865) (lf 107598678076773038304280612) (lf 3424567)) (node (lf 32437673631771) (lf 581699) (lf 68727060930667) (lf 3441021)) (node (lf 15235080355) (lf 100344827939109294114897932) (lf 111830139851395718072385586) (lf 11544002588))) (node (node (node (lf 10000375941) (lf 13893107776) (lf 10000375941) (lf 10000375941)) (lf 62125695688745) (lf 6241820701) (lf 141303956250817)) (node (node (lf 12013723795) (lf 16644751446) (lf 12013723795) (lf 12013723795)) (lf 35738356244535) (lf 128108608643239) (lf 3211591)) (node (lf 990879889489084564) (lf 125908377215173) (lf 139104127590573) (lf 11275395112)) (node (lf 15369314469) (lf 1827023) (lf 7986667575) (lf 11544100904))) (node (node (node (lf 40134925950981) (lf 14362894422) (lf 40134925950981) (lf 40134925950981)) (lf 3691405347) (lf 1135028616360984732) (lf 3293449)) (node (node (lf 10537312389) (lf 17047683198) (lf 10537312389) (lf 10537312389)) (lf 96114251527134608856825886) (lf 62129454227497) (lf 3514795)) (node (lf 14966579351) (lf 8486466157489704943750) (lf 140203907735727) (lf 14362402902)) (node (lf 127005875298467) (lf 14698586323) (lf 16980598971) (lf 139649252048936))) (node (node (node (lf 95118293049477) (lf 125357748158536) (lf 95118293049477) (lf 95118293049477)) (lf 1499191) (lf 1585318752055590944) (lf 3522841)) (node (lf 118208171548823) (lf 9371810785588483047582) (lf 128108474212521) (lf 3408241)) (node (lf 88521357631641) (lf 1679555) (lf 9445818464107210014896) (lf 102264782405656)) (node (lf 8560081976655523119240) (lf 120960574849172) (lf 141304224653533) (lf 105565330604086)))) (node (node (node (node (lf 1597587) (lf 116560715481146) (lf 1597587) (lf 1597587)) (lf 3154468903) (lf 14832853203) (lf 1153061709118423230)) (node (node (lf 14026940557) (lf 17046683727) (lf 14026940557) (lf 14026940557)) (lf 855786745484361882) (lf 1062977070778040516) (lf 3391803)) (node (lf 102814874558611) (lf 1630403) (lf 68727060930637) (lf 3359103)) (node (lf 55528088969251) (lf 14832738501) (lf 1859795) (lf 13087506460))) (node (node (node (lf 7231862348606289805445) (lf 126456722931776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62125695639569) (lf 68725718491165) (lf 3162371)) (node (node (lf 86321931657363) (lf 131956697071716) (lf 86321931657363) (lf 86321931657363)) (lf 35738356211759) (lf 1071984270166999206) (lf 3457353)) (node (lf 4228112411) (lf 117111747289221) (lf 62129856929895) (lf 12482723847)) (node (lf 125905692565637) (lf 5436448785) (lf 2040040) (lf 11274838056))) (node (node (node (lf 79791760533807327459983364) (lf 15436636262) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1466531) (lf 8523603999) (lf 3211535)) (node (lf 7822122132367603810436) (lf 106115691372703) (lf 136904835916005) (lf 3457381)) (node (lf 18144022470681) (lf 128106595147973) (lf 9372026984762365821102) (lf 15436144742)) (node (lf 8486322024707295297670) (lf 14698569875) (lf 16846250171) (lf 1597612))) (node (node (node (lf 647199) (lf 138551887888456) (lf 647199) (lf 647199)) (lf 93696104730989123407855654) (lf 6778806307) (lf 3309861)) (node (lf 6715326495144419672198) (lf 35737953509409) (lf 8855486620552901755048) (lf 3539313)) (node (lf 864779649745649816) (lf 1925327) (lf 9445818463007429755056) (lf 109961363914776)) (node (lf 1400875) (lf 122060220809366) (lf 140754468831452) (lf 12214460470)))) (node (node (node (node (lf 2483101701) (lf 131953878499386) (lf 2483101701) (lf 2483101701)) (lf 12819243183) (lf 16846151899) (lf 141304359002353)) (node (node (lf 14027071633) (lf 126458065109076) (lf 14027071633) (lf 14027071633)) (lf 1126002723126591642) (lf 1062977070777794724) (lf 3375425)) (node (lf 120409073868947) (lf 55530505183301) (lf 130307900350637) (lf 3473791)) (node (lf 11342749859) (lf 14832738445) (lf 8389566565) (lf 116558702215196))) (node (node (node (lf 581639) (lf 139650862661696) (lf 581639) (lf 581639)) (lf 132503030833321) (lf 139103053717709) (lf 3252619)) (node (node (lf 117108525670547) (lf 131956831289446) (lf 117108525670547) (lf 117108525670547)) (lf 69823350956063) (lf 1908841) (lf 3342667)) (node (lf 86441664369572614550798358) (lf 8412670172895966150788) (lf 69826572574767) (lf 1597575)) (node (lf 30239724216359) (lf 101553901283135817486237712) (lf 8389615707) (lf 13892911144))) (node (node (node (lf 92919001391241) (lf 2031811) (lf 92919001391241) (lf 92919001391241)) (lf 12282388627) (lf 1004422578034032798) (lf 3326223)) (node (lf 47832447000599) (lf 105015911309487) (lf 136904835915977) (lf 3424615)) (node (lf 35736342732825) (lf 936859236700815496) (lf 62129856716849) (lf 2031751)) (node (lf 31339370061861) (lf 121510330785989) (lf 14020088513050675347548) (lf 14362706006))) (node (node (node (lf 1302673) (lf 14362001487) (lf 1302673) (lf 1302673)) (lf 104465887019174) (lf 15369789603) (lf 3424553)) (node (lf 1253401) (lf 11806208975238779502624) (lf 7449960547) (lf 3539315)) (node (lf 1335331) (lf 1053962173398220994) (lf 1007735) (lf 117657945423896)) (node (lf 129204227498147) (lf 712789) (lf 14093884496544902529086) (lf 125356540198966))))) (node (node (node (node (node (lf 1106053) (lf 139650191573046) (lf 1106053) (lf 1106053)) (lf 792728653582860428) (lf 696345) (lf 141304358985951)) (node (node (lf 1433759) (lf 15436734566) (lf 1433759) (lf 1433759)) (lf 35737953558569) (lf 1876069) (lf 3326251)) (node (lf 87971199107208) (lf 140750441922720) (lf 9224444023324234498218) (lf 3375485)) (node (lf 11476967587) (lf 7315497029) (lf 1007667) (lf 138548666662936))) (node (node (node (lf 10000343173) (lf 13087801408) (lf 10000343173) (lf 10000343173)) (lf 16040583343) (lf 8389369947) (lf 141304224751857)) (node (node (lf 10403094675) (lf 125358687682646) (lf 10403094675) (lf 10403094675)) (lf 68723839311901) (lf 108203214755541699262988326) (lf 3522881)) (node (lf 85837127663781805736230924) (lf 117111747322053) (lf 139104396091565) (lf 10469212167)) (node (lf 11611218085) (lf 909391) (lf 8523800631) (lf 16644276252))) (node (node (node (lf 1122313) (lf 14227767363) (lf 1122313) (lf 1122313)) (lf 8855301943827497287824) (lf 995415378645057692) (lf 3482023)) (node (node (lf 10268876933) (lf 138554572243056) (lf 10268876933) (lf 10268876933)) (lf 69823216672815) (lf 62129454243881) (lf 3318163)) (node (lf 12819095707) (lf 127008023060679) (lf 110621361574202983892762670) (lf 14227767303)) (node (lf 100616656707747) (lf 1080978823360118928) (lf 17114833147) (lf 131952670539816))) (node (node (node (lf 42333143965709) (lf 13893173320) (lf 42333143965709) (lf 42333143965709)) (lf 11946721428) (lf 761937) (lf 3326231)) (node (lf 100615582834835) (lf 140200551833759) (lf 132506789388457) (lf 3309935)) (node (lf 2214797329) (lf 876623) (lf 13577312604388730732592) (lf 92369177608216)) (node (lf 89464347826477860678565896) (lf 120960574963860) (lf 14020088509751603462204) (lf 16912842876)))) (node (node (node (node (lf 1204359) (lf 109963645616186) (lf 1204359) (lf 1204359)) (lf 1062944631225090188) (lf 6376104027) (lf 141304358756543)) (node (node (lf 1187857) (lf 2031823) (lf 1187857) (lf 1187857)) (lf 94905178124558541550665770) (lf 107598678058756990325784612) (lf 3473719)) (node (lf 32437539397651) (lf 680003) (lf 68726792478821) (lf 3473789)) (node (lf 15235113123) (lf 14027432133) (lf 2056419) (lf 100066027552796))) (node (node (node (lf 11074183301) (lf 116561118134336) (lf 11074183301) (lf 11074183301)) (lf 62126769446959) (lf 8389369933) (lf 1157564759124345024)) (node (node (lf 7748434236364146507923) (lf 138552827412566) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35738356244527) (lf 128108608413863) (lf 3227975)) (node (lf 990878240020267148) (lf 117111478853765) (lf 130307497500845) (lf 1409159)) (node (lf 125905424130181) (lf 1958095) (lf 17181909224) (lf 100066832859176))) (node (node (node (lf 22541666230281) (lf 15301640259) (lf 22541666230281) (lf 22541666230281)) (lf 3691405331) (lf 1826911) (lf 3326217)) (node (node (lf 117108525670533) (lf 139654889193596) (lf 117108525670533) (lf 117108525670533)) (lf 106115691405495) (lf 57731139051561) (lf 3375461)) (node (lf 14966841503) (lf 1646665) (lf 140203773485287) (lf 15301640199)) (node (lf 6715398561535624495238) (lf 14295916691) (lf 17114816747) (lf 12215222326))) (node (node (node (lf 112711552966797) (lf 126457259802696) (lf 112711552966797) (lf 112711552966797)) (lf 31339772698647) (lf 1859683) (lf 3391773)) (node (lf 118209782161559) (lf 1581121) (lf 136905372803273) (lf 3441009)) (node (lf 88521223381137) (lf 1794253) (lf 8892402629997261095088) (lf 105563317338136)) (node (lf 1044928033423917192) (lf 1761367) (lf 140754468946156) (lf 12214362166)))) (node (node (node (node (lf 1597603) (lf 117660227125306) (lf 1597603) (lf 1597603)) (lf 7449468971) (lf 16846135515) (lf 1153061708313116862)) (node (node (lf 10805715081) (lf 17047347326) (lf 10805715081) (lf 10805715081)) (lf 1126004372998078634) (lf 1062977070778040484) (lf 3195197)) (node (lf 120407060603027) (lf 1728707) (lf 68726792429645) (lf 3383707)) (node (lf 55528088969221) (lf 15906480325) (lf 1859763) (lf 109961632350236))) (node (node (node (lf 73735) (lf 131954281152576) (lf 73735) (lf 73735)) (lf 62126769446929) (lf 139103053766869) (lf 3187075)) (node (node (lf 10268876947) (lf 16644866148) (lf 10268876947) (lf 10268876947)) (lf 35738356211743) (lf 1044962122311188646) (lf 3162443)) (node (lf 4228112407) (lf 125908377182341) (lf 69826572574827) (lf 12483354682)) (node (lf 15369281669) (lf 62127843418129) (lf 2056315) (lf 13087604776))) (node (node (node (lf 79791760605864921497911300) (lf 16107044931) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1466515) (lf 69825364451415) (lf 3244303)) (node (lf 1237015) (lf 140200686117047) (lf 128108608659657) (lf 3539301)) (node (lf 35736342749213) (lf 110514274869385) (lf 1974385) (lf 16107044871)) (node (lf 1384489) (lf 8043744303020015894674) (lf 16846119099) (lf 13423181896))) (node (node (node (lf 647215) (lf 139651399532616) (lf 647215) (lf 647215)) (lf 93696104730989123407855638) (lf 6913024035) (lf 3227943)) (node (lf 7895918115861830975622) (lf 96716463925156082222497824) (lf 1925227) (lf 3359091)) (node (lf 864779649745649808) (lf 1794243) (lf 974965) (lf 10201194520)) (node (lf 1342130966160039970) (lf 118211594469526) (lf 2089087) (lf 13893025846)))) (node (node (node (node (lf 4630585349) (lf 16644522042) (lf 4630585349) (lf 4630585349)) (lf 12819226795) (lf 14967070875) (lf 141304359002305)) (node (node (lf 14027202705) (lf 131955623329876) (lf 14027202705) (lf 14027202705)) (lf 9224227823600260169882) (lf 1892455) (lf 3408193)) (node (lf 981871590655615122) (lf 55531042054213) (lf 139104127639725) (lf 3506559)) (node (lf 125905424130211) (lf 8707854109071898083468) (lf 8389566549) (lf 117658213859356))) (node (node (node (lf 1122439) (lf 13422362691) (lf 1122439) (lf 1122439)) (lf 132504104607917) (lf 121510330736797) (lf 3260675)) (node (node (lf 14295408787) (lf 16644882534) (lf 14295408787) (lf 14295408787)) (lf 34638576148527) (lf 62129454243941) (lf 3457357)) (node (lf 10805829787) (lf 1630279) (lf 69826438324327) (lf 13422362631)) (node (lf 56628003282983) (lf 132505178579145) (lf 8389615675) (lf 116559507521576))) (node (node (node (lf 110512261243017) (lf 16912449603) (lf 110512261243017) (lf 110512261243017)) (lf 12550824099) (lf 1144036915530023070) (lf 3457297)) (node (lf 30238650327059) (lf 140200551866551) (lf 136904835915945) (lf 3457383)) (node (lf 2214830105) (lf 1044945627757707400) (lf 62129722499121) (lf 16912449543)) (node (lf 26940786647049) (lf 121510330785941) (lf 14020088513050675347516) (lf 15302230116))) (node (node (node (lf 1433745) (lf 14362992726) (lf 1433745) (lf 1433745)) (lf 104465887019158) (lf 15772475619) (lf 3457321)) (node (lf 1677910037) (lf 11806208975238511067168) (lf 7449960491) (lf 3252619)) (node (lf 2617548835) (lf 1679437) (lf 974947) (lf 125354526933016)) (node (lf 129205167038635) (lf 712777) (lf 14093884496544902398014) (lf 126456051843126))))) (node (node (node (node (node (lf 1204357) (lf 105565599039546) (lf 1204357) (lf 1204357)) (lf 1062946280693907620) (lf 5704851481) (lf 141304358985919)) (node (node (lf 1695903) (lf 16107044943) (lf 1695903) (lf 1695903)) (lf 35737953558553) (lf 59930162274341) (lf 3359031)) (node (lf 87971199090824) (lf 140750441808032) (lf 1941613) (lf 3391869)) (node (lf 15235063971) (lf 5167947789) (lf 811091) (lf 139648178307096))) (node (node (node (lf 11074084997) (lf 109964048269376) (lf 11074084997) (lf 11074084997)) (lf 1450033) (lf 68725718605853) (lf 141304224751809)) (node (node (lf 14161191059) (lf 126458199326806) (lf 14161191059) (lf 14161191059)) (lf 1423205656064114716) (lf 108203214782563847118569510) (lf 3547567)) (node (lf 121506572230805) (lf 125907840344261) (lf 132507057627309) (lf 10470088732)) (node (lf 95119098552453) (lf 1712335) (lf 7986798679) (lf 138548935098396))) (node (node (node (lf 22541129293829) (lf 14228676692) (lf 22541129293829) (lf 22541129293829)) (lf 1466419) (lf 1135028616763703452) (lf 3547567)) (node (node (lf 117108257235077) (lf 139654083887216) (lf 117108257235077) (lf 117108257235077)) (lf 69823216672799) (lf 57731273269289) (lf 3375457)) (node (lf 14966579355) (lf 7896134315035445444742) (lf 132507192090855) (lf 14228185172)) (node (lf 100617059377319) (lf 1728595) (lf 16980599019) (lf 16644374568))) (node (node (node (lf 1207006482650996740) (lf 116561655005256) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 11946721428) (lf 6241787937) (lf 3375385)) (node (lf 118207768879251) (lf 7084410014100092207262) (lf 136904835899593) (lf 3342703)) (node (lf 4362346521) (lf 12175328519692063703106) (lf 141303419363565) (lf 11543969816)) (node (lf 128104447402149) (lf 117112082825364) (lf 141304224768237) (lf 17047060606)))) (node (node (node (node (lf 1335431) (lf 12482895930) (lf 1335431) (lf 1335431)) (lf 1062946280693858444) (lf 6376087579) (lf 1153061709118554334)) (node (node (lf 82209907429036952849055752) (lf 16912449615) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 94905178124558541550665754) (lf 107598678076773038304034852) (lf 3522871)) (node (lf 50031738724379) (lf 811075) (lf 68727060930661) (lf 3506557)) (node (lf 8338730055520019054755) (lf 14832771277) (lf 2056403) (lf 102265050841116))) (node (node (node (lf 13221666949) (lf 117660629778496) (lf 13221666949) (lf 13221666949)) (lf 35737416572945) (lf 8389369885) (lf 1157564758855909568)) (node (node (lf 1220629) (lf 139652339056726) (lf 1220629) (lf 1220629)) (lf 35738356244511) (lf 131407143526599) (lf 3342663)) (node (lf 990879889489035404) (lf 125907571875973) (lf 139104127393965) (lf 12214255623)) (node (lf 11611185285) (lf 1712209) (lf 17181909224) (lf 102265856147496))) (node (node (node (lf 40134926016521) (lf 15302418532) (lf 40134926016521) (lf 40134926016521)) (lf 1499315) (lf 8523604059) (lf 3195149)) (node (lf 14295474325) (lf 140200686117051) (lf 62129453998121) (lf 3391845)) (node (lf 8191210140627843104918) (lf 4899512329) (lf 140203773485231) (lf 15301927012)) (node (lf 8486285992611741450374) (lf 14698602707) (lf 17114816731) (lf 12483657786))) (node (node (node (lf 918820095555379332) (lf 131954818023496) (lf 918820095555379332) (lf 918820095555379332)) (lf 30239992635415) (lf 6913040483) (lf 3522845)) (node (lf 118209782145171) (lf 35738356260897) (lf 136905372803241) (lf 3457393)) (node (lf 106113677893785) (lf 1925325) (lf 9445818464107209818288) (lf 10201096216)) (node (lf 1044931881915957384) (lf 5839151175) (lf 140754468946140) (lf 13087719478)))) (node (node (node (node (lf 873787397950718084) (lf 125356808634426) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449600047) (lf 14832853147) (lf 1148555359906676926)) (node (node (lf 14026940553) (lf 117661971955796) (lf 14026940553) (lf 14026940553)) (lf 1126004372998078618) (lf 1044961022799544484) (lf 3277119)) (node (lf 120409073885339) (lf 1859779) (lf 139104396091627) (lf 3408255)) (node (lf 1315073083908046852) (lf 13758931085) (lf 1728691) (lf 10469629980))) (node (node (node (lf 188423) (lf 16644571200) (lf 188423) (lf 188423)) (lf 132503030849709) (lf 121510733455517) (lf 3195139)) (node (node (lf 117108257235091) (lf 138553766936676) (lf 117108257235091) (lf 117108257235091)) (lf 69823350956087) (lf 1071984270166769830) (lf 3195211)) (node (lf 6375596055) (lf 7822338331541218279556) (lf 69826572574823) (lf 12885426183)) (node (lf 1368103) (lf 7583965257) (lf 8523849851) (lf 109962437656616))) (node (node (node (lf 92919001325701) (lf 16107724912) (lf 92919001325701) (lf 92919001325701)) (lf 12550856883) (lf 69825364418591) (lf 3260687)) (node (lf 30238247673875) (lf 140200686117039) (lf 136905372803303) (lf 3359079)) (node (lf 35736342749209) (lf 128106595147913) (lf 62129856946225) (lf 16107233392)) (node (lf 26940786663461) (lf 1744981) (lf 9372081034554964132026) (lf 1695916))) (node (node (node (lf 9961593105864873607174) (lf 14227767375) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 93696104703966975552176150) (lf 15504023779) (lf 3375401)) (node (lf 7896026205551489900678) (lf 11806208975238779568176) (lf 7449976939) (lf 3391859)) (node (lf 864779649745617040) (lf 1925315) (lf 1007733) (lf 13892780056)) (node (lf 102816082665643) (lf 122060220711062) (lf 69827243663455) (lf 116560447045686)))) (node (node (node (node (lf 2483134469) (lf 138550948364346) (lf 2483134469) (lf 2483134469)) (lf 16040452267) (lf 14698569883) (lf 141304358969585)) (node (node (lf 1812111379) (lf 16644735060) (lf 1812111379) (lf 1812111379)) (lf 35738222026781) (lf 61029808365639) (lf 3440961)) (node (lf 981886983818403986) (lf 55531042086981) (lf 139104396091621) (lf 3539327)) (node (lf 11611185315) (lf 663631) (lf 7852564565) (lf 125354795368476))) (node (node (node (lf 1237127) (lf 13423370312) (lf 1237127) (lf 1237127)) (lf 132503030833297) (lf 139103053717661) (lf 3293443)) (node (node (lf 86321931657349) (lf 138553901154406) (lf 86321931657349) (lf 86321931657349)) (lf 69823216705591) (lf 57731273498697) (lf 3244369)) (node (lf 10805829783) (lf 56630687899719) (lf 69826438291503) (lf 13422878792)) (node (lf 56628540153895) (lf 132505178579089) (lf 8523833451) (lf 117659019165736))) (node (node (node (lf 6198790635083801870468) (lf 16913031292) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12550824083) (lf 778333) (lf 3490065)) (node (lf 47832447049751) (lf 140200551866543) (lf 128108608430249) (lf 3539303)) (node (lf 35736342732817) (lf 1044949476249747592) (lf 13577312605488510992464) (lf 16912539772)) (node (lf 89464347826477860678582308) (lf 117112149942421) (lf 14020088513050675216444) (lf 15436447846))) (node (node (node (lf 1695889) (lf 15301640271) (lf 1695889) (lf 1695889)) (lf 100617260679318) (lf 15504007331) (lf 3522857)) (node (lf 84626873552489231146975240) (lf 11806208974138999439392) (lf 16040960235) (lf 3449251)) (node (lf 3422855203) (lf 5436448837) (lf 974899) (lf 126454038577176)) (node (lf 1053944579064422562) (lf 712729) (lf 14093884496544365527102) (lf 131953610063926))))) (node (node (node (node (node (lf 1335429) (lf 12482797626) (lf 1335429) (lf 1335429)) (lf 8707655931444491223180) (lf 598041) (lf 141304358887647)) (node (node (lf 1695919) (lf 16107823216) (lf 1695919) (lf 1695919)) (lf 31339772715033) (lf 107598678076773038304280644) (lf 3408183)) (node (lf 1269787) (lf 565315) (lf 62129722712165) (lf 3416479)) (node (lf 12013854883) (lf 7315496973) (lf 811059) (lf 92369446043676))) (node (node (node (lf 13221568645) (lf 12885549120) (lf 13221568645) (lf 13221568645)) (lf 35737416622121) (lf 8389369941) (lf 141304224686273)) (node (node (lf 10403111059) (lf 131955757547606) (lf 10403111059) (lf 10403111059)) (lf 1564735) (lf 128108608643271) (lf 3178821)) (node (lf 720662262378037388) (lf 112713432342661) (lf 139104127590605) (lf 11274616839)) (node (lf 11342749829) (lf 1695943) (lf 7986798647) (lf 139648446742556))) (node (node (node (lf 22541666164741) (lf 14362001475) (lf 22541666164741) (lf 22541666164741)) (lf 3959873587) (lf 1135028616763637916) (lf 3383707)) (node (node (lf 14295441557) (lf 16913465468) (lf 14295441557) (lf 14295441557)) (lf 96111964126363120197550110) (lf 62129454227529) (lf 3490145)) (node (lf 12819095703) (lf 8486430125394151096454) (lf 140203907735783) (lf 14362001415)) (node (lf 127005875314855) (lf 14430150867) (lf 16980599003) (lf 138549740404776))) (node (node (node (lf 95118293082253) (lf 117661166649416) (lf 95118293082253) (lf 95118293082253)) (lf 1343636) (lf 663585) (lf 3473689)) (node (lf 100615985504407) (lf 9371810785588751483038) (lf 136904835899561) (lf 3375473)) (node (lf 4362346513) (lf 1695949) (lf 9445818464107210014928) (lf 100065759117336)) (node (lf 1044931881915957412) (lf 990909030104334484) (lf 141304224768221) (lf 102266795671606)))) (node (node (node (node (lf 1335443) (lf 13893058618) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 14967087323) (lf 1153061709118554302)) (node (node (lf 10805715085) (lf 16913129596) (lf 10805715085) (lf 10805715085)) (lf 94905178115550791936065562) (lf 128108474179749) (lf 3359035)) (node (lf 102815008792731) (lf 1614019) (lf 62129722662989) (lf 3539325)) (node (lf 1351717) (lf 15906513101) (lf 2056371) (lf 105563585773596))) (node (node (node (lf 13221798021) (lf 125357211287616) (lf 13221798021) (lf 13221798021)) (lf 62126769446953) (lf 68725718556701) (lf 1157563659344281792)) (node (node (lf 15944596496389) (lf 126459138850916) (lf 15944596496389) (lf 15944596496389)) (lf 69823350956091) (lf 1071984270166999238) (lf 3424585)) (node (lf 1302559) (lf 125908377247941) (lf 1957999) (lf 12214919222)) (node (lf 15369347237) (lf 7583965261) (lf 2097401) (lf 105564391079976))) (node (node (node (lf 40134926082057) (lf 15435874371) (lf 40134926082057) (lf 40134926082057)) (lf 1532083) (lf 8523604055) (lf 3244301)) (node (lf 14295408773) (lf 106115691372719) (lf 132506789404901) (lf 3424613)) (node (lf 1318945) (lf 99135754491495030974873608) (lf 8855513644349823500462) (lf 15435874311)) (node (lf 8486322024707362447494) (lf 14430134419) (lf 17114816699) (lf 12886310976))) (node (node (node (lf 647185) (lf 16644636744) (lf 647185) (lf 647185)) (lf 93694038668630720082395158) (lf 7181475939) (lf 3490079)) (node (lf 118209782210711) (lf 35738356162593) (lf 136904835670185) (lf 3482023)) (node (lf 106113677893777) (lf 1794255) (lf 9445818464106941382832) (lf 13087473688)) (node (lf 1044931881915941000) (lf 122060220809414) (lf 139105000063196) (lf 109963377180726)))) (node (node (node (node (lf 1089541) (lf 126456320278586) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 14967070931) (lf 141304359002361)) (node (node (lf 11879587985) (lf 125358553464916) (lf 11879587985) (lf 11879587985)) (lf 1126004372998013082) (lf 1062975421309026468) (lf 3350935)) (node (lf 102815008776339) (lf 1613893) (lf 132507057873069) (lf 3441023)) (node (lf 1315106069256880132) (lf 15906611405) (lf 137454121795762) (lf 13892812828))) (node (node (node (lf 319495) (lf 138551351017536) (lf 319495) (lf 319495)) (lf 97318390276241) (lf 139103053766813) (lf 3227907)) (node (node (lf 10537312403) (lf 139653278580836) (lf 10537312403) (lf 10537312403)) (lf 69823350956079) (lf 1071983720075411622) (lf 3244363)) (node (lf 6375858207) (lf 8412634141899923931268) (lf 62129856897071) (lf 12886007872)) (node (lf 30239321546787) (lf 7583965201) (lf 8389615723) (lf 11274936360))) (node (node (node (lf 110511187370117) (lf 2031683) (lf 110511187370117) (lf 110511187370117)) (lf 12282388643) (lf 140202699612375) (lf 3293455)) (node (lf 30238650343447) (lf 140200686117023) (lf 132506789404873) (lf 3408231)) (node (lf 4362346527) (lf 1044949476249747652) (lf 62129856913489) (lf 2031623)) (node (lf 26940786663433) (lf 102762974726246480931749908) (lf 2072701) (lf 14228488276))) (node (node (node (lf 1187975) (lf 14228774996) (lf 1187975) (lf 1187975)) (lf 93696104730989123407757334) (lf 15772459235) (lf 3408169)) (node (lf 7896026205551422750854) (lf 11806208975238779568160) (lf 7315742763) (lf 3424627)) (node (lf 864779649611399312) (lf 1925339) (lf 958515) (lf 116558433779736)) (node (lf 102815948431523) (lf 999917328870719638) (lf 14093884496544902529118) (lf 117659958689846)))) (node (node (node (node (lf 4630618117) (lf 139650460008506) (lf 4630618117) (lf 4630618117)) (lf 12819226791) (lf 9224371956933029675162) (lf 141304358969537)) (node (node (lf 1812127763) (lf 138552693194836) (lf 1812127763) (lf 1812127763)) (lf 68723839311931) (lf 108203214782563847118798918) (lf 3473729)) (node (lf 1286173) (lf 55531042021381) (lf 132507057823917) (lf 10200743943)) (node (lf 125905692565667) (lf 647239) (lf 8523800679) (lf 126454307012636))) (node (node (node (lf 1368199) (lf 1695811) (lf 1368199) (lf 1368199)) (lf 7084346957107568115856) (lf 139103053652125) (lf 3350935)) (node (node (lf 10537345173) (lf 139653412798566) (lf 10537345173) (lf 10537345173)) (lf 69823216705583) (lf 57731273498665) (lf 3391829)) (node (lf 12819112095) (lf 98530627489893313900199942) (lf 110620845065368920025317422) (lf 1695751)) (node (lf 56628540203047) (lf 132505178546321) (lf 8523833435) (lf 125355600674856))) (node (node (node (lf 7379454313395251101828) (lf 17047249022) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1458340) (lf 778321) (lf 3211543)) (node (lf 84023517438318590189256710) (lf 140200551866527) (lf 136905372803301) (lf 3211631)) (node (lf 4362346525) (lf 647245) (lf 13577312605488510992432) (lf 17046757502)) (node (lf 89464347826474012186542088) (lf 121510330671253) (lf 14020088513050138345532) (lf 16107536496))) (node (node (node (lf 1302663) (lf 15302516836) (lf 1302663) (lf 1302663)) (lf 104465886920854) (lf 15772442787) (lf 3195179)) (node (lf 87971199107220) (lf 106115624206496) (lf 15906726059) (lf 3187075)) (node (lf 2886000675) (lf 7315529805) (lf 1007715) (lf 131951596797976)) (node (lf 130303739125925) (lf 5839069209) (lf 14093884494345342271550) (lf 16644489270))))))
set_option maxRecDepth 524288 in
private def p2478430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16aa4efc1c304f127761978496857706e415d827093b7163435949d9865a12524ebc24d04f92756075827c93a711d41a184d3096527462d381bd04e1273e2dd82a90bb623cc17a49cd806a00dc13a49cb897e06f40ee492f8b0615f449749c9837a13140ef49c789be271631485ac9387059448085da9383028c20a811a832f093c12f417d82fa065a34ac6550dc21a524dec58d137926fe23a832909a612524dec3e10b8a171c197837893770ad417a4905920a1a3a4dcc8e90e0526de06283e4936b162c30746b386460f82319c6330d660d924d9c535089e17f24d8c7010c69233e11983b70ac513761a484dd068913e62da85da82ef0d0c4b78591096505c62d182b50a6a130c467407982e201e40bb44f589ea13e424345ff828a106c22d45fd8bfe15e42fe49af8b820a2a4d6c57d0b0617ea4d5c5bb0552177447982f88d831bf436049a98b460af413949a78b0617724d2c3290921268e29a855c9343162c2f7499f86860fda4cec4790925266e35a83649333185c2f64997849a098216ec2dd05be02224cac2bd1071264e0608991887a263e1e383e2931b198c1b2863f8c7e1ae24c5c44f0bf5262616d827a930f13ac2d54985854e0be24c1c5c50b8e0de249cc1ed030207ba36ac9390da92606165827a92ff0714044497d818204024bdc1f7040925e623a849092ef06741324975835e14a42494973833a097a335c7070cd525c64ae835b06ba0c941e1496f86860fca4b6c5bb0bb925964b2838a92d71bbc3854969865212524b3c1c304ae09f24b2c35d06b60c8c1e14963802a2586187831106b5257e09f808892bb0e941d3835c8cdb191433646cd8e0e1b324adc19904bd2566128825e92af148c2f5438b86ba0d6c1c5833892ab17ac2f885c511b5254e05d894692a3094c0598260929f14a42f5494d89ca16c233fc7010cfd252e2c785ee908b211400a49498e8a21dc0444947879602aa367c6fd0d9d251640487330029250e0638100925f24bc17a49418e220be249fc593092924f647486749277051408d49398e261b9a49bc2bd0bf524d629b8531126701d41b286510e021ad2498c377088d1a1613c827d028e03ca323c6850c8e1a6417b492b887a17b2494c5c30bd5245e26f85ac921313442d6490191e60bf210cc21910e21664434890912011b1e36486c6891f123c1f24915878e0fca480c21910e21664434883d0b36219439e890104bd242e38286e8920316541298251002a0ccc478c0cf07c9086610c892910491a2612980bb04c10866495886f043223c434487710c46240443684e702ca1ed4144890a91e323c448b49018d121dc40b2862310da086439e883d12621fbc1428901056a2452498c219049a242412f492f8e2217e248bc73d107a0a9c157880b0b92098412f82950146245a485c5750ae61344273886b0f6a14d411785f905f61c464858710925b247425046d98dfa1b62344c6891252209410c873d107a23c449680b3122e097a496c26111e3093412788f10fdd1a2649488250d1224ae439861710dd24a6312886e8d1321bc49582190aea15cc39e8863107a188c43685b109721344273834710d61ed429a85f90e2e190434486d91252233c1f980eb0fdd1a36322868c9257219c10c873d107a24ac1fc88649257031c130826704a6245a494c73d107a1654130825f014a245a10cc8690b3a219410c8595078e24843b88927818e0982492c6cb12471c4c388492187fa219a10cc8690b3a219441e892104321dc2490c0c707c60f9421c833711a300bc133421990d21674432873d107a086446887d304a609440d18015123f033c13348d184be098405d88d0923b1b6437e8716843321bc312882502ca185c439862310da1cf441e87b5045e0a2410c82fb054e0ad415787ef101609342e48293052a09ec12f82610b2e062c053802b002912a6126827a84331a64323871110d221bc31288250f6a0a2430b88730c4615d42b985b109e224743f7824d043217ec15382af04f2202c25483958b92165a10cc24d10de16c430b88730c4a16744328863107a112c227886707e20fbc07784ab094e09e42cb85c50b8e17242f285e706f20b9c1f083950432086c10487d2923b1c4434285770aea15cc15a82730bf6034c06c844b07e2219a48ac22f05f6242c48a491b8282029c078491982b20bf248bc1a10366005248ac5770aea15cc342871104e217e40da81bd0a5e21ac23a84b092031ed40d489011227164c12f4901892a097c133825304a22402488c717121f1bf4344490d8792165a485c7130d3124260d787d2920f0f1c1f749058e261c0a481c0b507960f8a480c02d002910be21785dc8de71bcc2c448ff819a09920f4c09503d123f6356865980ea18fc32c48fb8a3e06bc24948f9817e098247bc20d0412060c0fe48f585ee23ce34d87058e0e1c12478c2a9101523be36588ed8e261b52475c69911d31c4c34248e7802a0734050827c91cb061424048e389da16b2470c6fd0d39237e00080750c6a1c04328464f811618e6091812100ca042c3278637800218e431b48dd8dde1b42351c6450d45236e219843906f11afe38386be91b301e403d82e491af00041b286370df61ada46ac1a304bd234e2e585cd06f123460cc81a700290dd61ba8014919f06f414184a10b0e09c20dfc1bf0a6e1282466c32907c1) (ReplayFast.packedGroup 6 0x20f62a5847b0a05208e12e8a4b00211fb623b85968fa3097412d83728f6709744a341178f7e14343e140e184ba0f2c07081170155046620a85d30232096c14c47918b2a0f9a08cc5d306e6046412e8298823304641b9476f80221c923a2c1f503ee1a5c044473992e2239a395c00b11bd00563aa80148e031d7438046fd8e421bf237dc7590df51be639786f88def1cdc37b47258e8a211237ac7490de91bbe3a886ee8ddb1c9437646e18e9a1b8236dc75f0db51b2639486c88d871cac36146bb8e7a1aea383c5c712ed13761d384dc86f31d041bc431180820c421a4c3a706910d161d38344868f0e9c1a346978e821a5a01cc39f00710cfe1cf833e80730c2401c433f86120cfa1bcc73906f1004e0098378801300241bc401180220de200ac85500291c0642e80148dfb1dbc00a46fb90b2005237cc7ed00291bde41180148deb212400a46ef90a20052376c79100291b8642680148db7217c00a46c98f660052361c7d100291aee41e80148d2f210400a437386e60052188c31100290c4e189801486d30da400a430f861e005218ac3150029198e34b86628c971a5c32540758d8601d2000c6c30001192636186488c771b8431d46738df619ca355c6fb0d551a96380899a8c6b1c0431a46938e021a4a326c7010c9919f6352867c8cb71bf432d46af8dfa1aba32bc7070cad1a46383869082731b2409c46538d92194a1c4c6ef07110236377808c8d631bbc376466f8dde1b6a32ec6ef0d61162637c85888cb71bdc2c446578dea16221c4c6bb071104e63378138811b196c04646538cba023203ac65700e918f63298074800318f4000463b8c760002473c96112c9237e00888e6806b00d446f49a9853e26aa1b2c3a306c924f6141893c871725841c541bf8b4e06fa4bbc3c9142d137618884dc8a8709444bb4541848e26a20e0c037038114fe1d1854087730e741dc4341874614fa190c3a30a85014e1838320806700cc02940518066014201cc03906810cfe01c833e81bf00d406f49b5874a26d24e0c25112e50cd6187833480bf00ec02f405d807601721e0c3a507810f0e1d283c281e700f407940f7807a03da078c03d01e103d601e80f4839f00fc0e741cd807e07322a7c3ab0a9d072e01f81ca83a300fc0e8445b8752116a1e9c31307a50cde18783368aa30eac2a848e5862a2392240c315090111661d4845886930c441a4434586220d121a3c311068d236e2e188da824b04944e045ff875217fa48dc03d123526c629a871388da128234ac343095d195632a8074858f037c00089b10cbd04de2fc855f045217dc2af813704621a5416346358c6a00020fcc1f904091a3e389868e94ab11e40c646f381da09ea35ac7130de508d611e823501111a0e0fb829286cb0d9429f86b50e021b7a31fc1f306ca18fc3414a5388960fba528c0ef04f5293e1cb83990411234e40788d2949b0954525c5d103f60a4a1c6c38d072e15b2524c51f0931291e22a8453126529162da85dc94870d0c1fa46338c661a9a164c2c90d2b1a5403a46558dc219524dac38d07850a5e2a389b514590a4614b858f052129062098415052928fe40f844f1025019e0338126947b14942b64339861e0ce251dc4d70a8e15ba51cc0d304e928de07283f0946b0c5c05683d692ff0eac1d384b481cf09ec13c80e712fd1046208840f07dd0b8e1c8838d06ad0b8617082e3011128ce0758102829b034c0a6444988ea12ba222c44906d61112518c0d307e1234e39980889013173c40488d2945f034c22583f08dff16d42fd46318dfe18c40004a2d8a8e12ba515c47d0b2d28a61f983f5079a116a513c8bf0b4e200a2d4c8ad0b52200a512c4a311da19d2036c39900d9288e2dd8a21885a177235cc6b906c9269e2bb89a68c8f191c4de4a1f849e099250ec5b10b5e13ac31549cb88da12fc4e589ef0911286e06683e2943310f41f14a178866107a4afc27d04f6087c4af4a158b2a0992509c591096d2846131859507c9283e277805b06b50bce14282a9048e0bcc47589bc91bf035c06a88de939f0a7c4e749eb863627aa506c62911c5282e2ed89f19216158a0e1c1c30d0926f606c85a904e525ae2ec86d192d61b424c1c5990a1a176a46dc58f0ebe217c32088a10176033c00a89730fc919a62e188930b8a217c32088a111b626f2322c6450cd11946328807492ab170c449885f130627c42e1885f112619044aa88a0940f11b424f49e5819a0982320c58f0c82097a33dc69d121e274233cc4d90b55190632085c310be1d7c2c78261016e032450646438c8619ea320c5c3140e20e450587c90f4e23242008873141e1e14144815f0b92207c14e818f07aa1d7c42f858f04c216bc2d8802b0c46139426c89e501a2231445b88bf11ce1a7411788030c8219e44e54a0f8b861d7c42f858f04c200ac0598a0d802a06743f24a0b8b86163c12f8a0983461f92473c58f001e0284473827d043e09ea503c5c31192281631285ae940702841304a018dfa19e24ffc1af04c927f62678492927b091c15481bd13a224f40f049fb8c46238a4fcc1e305f62386470867893ef163c12f49f581da09f24f9c29d13e51ade35b836493e7056417b49f18a5a1f924f7c6cd0ced27b60c7825e93d711b424349e981d60fca4f3c4ef0b61279627584ef118a1f2411782fc93c703ac13d49e189ca)) (q (ReplayFast.packedGroup 6 0x2dd44088a4b15422d7c5bdc0c316f302cc4a24b778c46245a5bacaa116be02ec067894496b32d642af4b7384a2068412f4b4d898606f429a8275169a12820e1c25103852dc62e1859696df274447582fa9303130c117853513012d8e30b860e96bf2d8c408859d16be20525b6ca9d09512d8e5b1859504c12da60d3819912892d9e0d3826696c70f9440d8b5f102a166440e880f16c60c8c1f18433087a25943c689970fce279c3d68b67140a20125b3c57702be2d9c5b48283103208bc17d869911d227445b5ca7d102d2da62e2862316c12d9e15a881f16cb185c2d74b6396be0f8c1c888d1066d29be144822f14dd2d8628a85ea96bb098c508825304a22d725afc267035e1f325aec333061d2d6e3f385bb10012736159863b82ae0bda185c8e90616273413a82710c7604cc33080de95c30a7c5704b598d621a7a5abc80505421e3c1ddca9f0f9d0e6e1dd839a8d07096c3414b5584ba044414a4b538346065a5a8c02b01a126062cf81bd056a26025a7c24d095209f415381b513030bec250866f0d3d23f612682788ccf09544c04665845e06f42d386650cce23a44768643037e0784025803504ea09dc51e82b30ca106ee250849f037623f419f4b4d8cde1a2a5a5c02d066d2d262c185f8968f03ac48a4b4584ae09641874a3d8492092c31a43bd847a0ef451e4b43818e287a5a0c329092a2cfe2c883e4967b24042f14b3b8a0a14343e68815151606bc133859304a6094424b802d12892ce62da84b909ca136440a88170a1a11b42ec87030e121c2c47686cf16331ac458c8488966f13e459ac90b0abd2b8615187cd0f1a2b7c0d6819d128a2b84599c25304c12cc61268261151a06745884b2f91ba1c2c2ed4b2d8b42113c2fb4b2b8bb6242c2ae4b158b32143458a4a99850e2a62594c4b3095e088611081ca949306bc524493f835e24fc5454b2784c2099c1298251035e06cc3614b258f12298c3614b238f16032437c4b21816e099258fc24d04c524661178918963b0a1c14487e89637094c12886fa82a304240a88120926b158c2af83b7075e24d254cc2bd048e2a6448889bc953f093454682610056067454f4b1585122c5258cc5350b3e157c0ea84a0962f091c15e89d112222a4a58ac5bb053e08bc4e14b1388ea23ea588c0c9016e1c92587c5bb054210ba586c46f090d0aee12382ba9617089c15b82f496131adc355893308aa0cfa583c06902592b7e12f826704a6094456f4b0584a61bf2581c24713a12c06116816105f92bfe29985f895fb094c37c4afb873a0e8c2ae4ae388e22b8a57cc3cd0b2d237e13888df04e52bde23c831495eb11e424b4af389c20cd2578c0470326078a018c06900612bbe4478013001200443804aed889617ea575c52f0d292ba60b282f68edf21dc3b74ae78a4614b444380130012004400a4ae5854e183a162c22f0f9d0b0e16282c30ca12b8e0c8848895c302dc56fc0c912892b760da8adb831e077256cc29d02be0bda56bc1dd0032078256ac0b701921bf2239c47309452b4e1ce83a30ac12b4618983150b2d13f626984fc959f055415682f68d6b089c15582f48ca714a42f7416382c6194a185c30b061a1ad2329c04b04620edc32942c18b82114416049a19342125a566c52f09612b2e0d7852913ee17ba32dc65b0e2d2b0e3d489c11586094c3648ac981922b1e0d682669587097c13081ad15852b1628786b6958702dc3644ac1855e2a4a55fc4eb0b612af631485ae9577093414e8a8d04c21f8c3d281ad033a02dc3804ab98a6a167c2fb44618ac211842fe4ab78a66141c2af42c1858217ea55ac88b0be217b428a85210b8e239a559c40311392ac62d088a8955f0a9c17d476f80121dba319c63300a529ae4148a6a92c300244b040ef81de0fca556c699124617f2555c2b7057218f2554c5c1055e262a553c27904fa051c079c0a101e52a963f980130012004437c4aa383020732550c9c10f9903be077845b07dd2a7e05b86f6953b087c0e64a9b88ea13442494a998b82262a54bc4d10b612a56007800701a12a4e2e08a7a94b30a2452c4a9181920982547c18f151b093412f4a8b835e097a544c98b0fed2a1e25784b3044215424e9c317091513f61a1847513a612bc1108551039613f40c08492950b1414297855e95070fe43bc4a818302097a53fc4010ee1262e2d0898a94fb13642d84a7b8b3e14d42fc4a798b4e06f425f846d094529de0c2859692cb00244b24a178a4617c2473c00911cd25c64458a1712e129d644e8a7388061e02538c44d08a224ca537c04f099a078a509ca1307ed29b602381de935700244d548398c4a185c41c4a6b8026004400486f694d318943e74a67880620aa532c0c9016e1bea531c253016e0982530c0d30a81297e26c886694bb0ebc4994a5b86760fd252cc16505f5295e4088a4b88061da2340c0010d0207ca50bc5ed0be217142e3852d001126ae00880130d85266e2c883ee92ef101c3e949718bda17c42e285c70a5a239a4b2c013002225124b0c01300221bb24a3c40710c91dbe009876e91bf06e446f48e78026004437d48df836e00d201cc39f11fa00e242fc7d710bb100c3b2485985060a143b148558f120a743e648518c46213626a85aa9093168c138454b8a9612ba0a0c42d02be0482053c141014e03da422c58d07c5210611585091265) (q (ReplayFast.packedGroup 6 0xf8c060878c818b1ccc0628819070216c4275880b068e0fec5a38812870313542d843518976167c29a8a0685a312ec4d84137818e06bc5ae40c58aa603a440e813715c20bac1a887691496201c406862b0b6212e41688811018a204c1fd880b09ca13bc26c88150f5a205c286846d08c61ba43668705090e12242ed85e3070200842db85b90c65031607583c707e20314305827b04b2095c4a242d1897203a440e8ae11496109c200880b09ca136440a88170a1a11b42f187090d9e24b209bc805026e0b4222ec50d10290b4631488190c3e0d443b4880b08020fec4088813078e03ac50d85b107e22dec06282d108b613441b5840f066e0f8209bc8050c5220641a887690b62201426c8817147e04dc4f6435181d220745258a5710320d4457088050c3e207c2da8407101625342d88815097213bc26c850d0f5a205c59c846d0b3e14d422e892486a3295c40c80e9103a0d4428688150b6213945be43518b62292c074881d06a2178c38486cf0972101c405894d09b2205440b846d125915ee0b2822f05120bf21a8ca5706a21084074881d1496187c40f84f907fa100c203845d0e061c2440988111016248c36783c714ba25341f082a70b62205418b86ff097215ec2434a57880e2afc4054351884203a440e880f0e6618ac1fe8403080e10b4409881110161e341e383e307c216c401680b906a20c8c5a2894514ae20242cb81890c1609e252eca1b0ed2101c40580e9103a207c2da894d0b62205425c8a5d09d6205c40c859f08da143429a8925925a24942fb4a1b81d2203c39980eb14a216c452e8817068e13ac40c8a3f0c55121621080e9103a2cb4213842d102620443c683c7143500ce0c78317142202b405d80c7019e03343b489450f1a05e4242815901d220745708a4b100e2034324881f0b5e187440c842d0065192627c82b511e900ce0108b3d0bc608bc119822b0e1e065401a86450ce203f4324834d006512160c783170a0a121457a8814971b031c5084b8b862e121a231c22f08da24b4367856314961c2457084630bc504de13480e9103a169427288150a1a11b427787ad09721cc44068805125a1b2c36789230dd604dc5c3c81f1633187c2d741378a6a16d409b4a3f81d2207424d84b914962dec40985a5170e13bc27287ad102a16bc236850d0c3e207c51f85350b6a17dc38a87190d9a19bc58c4b8789362dec40983fb10152dee074881d1496203c39985af0c3e294440f834706aa13bc08187ad02da2ce4216878c96f30fcc1f78149014203c224fca7b0afe127a074c0e9140a20145bc87e705060a143d687690f9a068c5bd4b79940a20142d7861701d22e1c5bc880b16fe1ccc1a3880f14a203ac076876905121eb45b48a8c94a30fd41f98a290b2a052c5284b798b6203a4502880509de2de25c3c0e9140a20142d884db16f31eb414482830ed21f9c1268a8d04c21f340ce802b16f12e0653e880a96ff0fec4094ac5856e08ac17d45078a0e2b124f6c0eb102524b612689ec87db0f1c1f041bb8a6a29ec2fe85bd14e103a650288050b5e188c30b881f103216c41f681bb16fe1f9c2d18b87102e14d44968b811016101c200876901d220425c0c5350b4612e427284ef102a1eb4236822f037a2604250846711da1b9c2b040e98b5e185c1e38915120e03a422d843317012e1e2d884d109b2202c20384010ed220441e380c711a30f944688b86971311ec2cb4b8787ca0f8c21c8336818b03141f2802702012dfe50288050b5e185c31188190b620fb40dd881f16fe136452e880b080e10045a38769102212ac07583c704fa0fc412c825702960c4422d80c5170b10cc1f14b7f8972205c29a859f125a295c5a3844b101617f4277871d0e321eb435186b1045e2e1a496c81709721ccc19d83471712139427786dd102a1eb4351846d045e0bec2338b848377207c15382b50fce297440b8535103e0a9c15a87e714ba205c2cf82b7057212e43998731100e203449686e703760cec1a38b8909ca13bc36c88150f5a1c5c236822f170a2adc22f865b0b7e17da0ddc59f07d612e43988807101a295c2258b471016139427788150f5a11b41178561156e0edc32d81bb0b7e1b6438b85f6968f101c2008769168e2042496c81f054e0ad43f38a5d102e167c15b82b909721cc4403880d11da248c5c48a57089617dc2bf85bd0b7e128432d81b5125a09fc11780eb0f5a2dfc3b44b89902e12e4399833b068e127c272846d1029295e1fa890701d6295a52ec4d91016101c2008769102203ac5a384ab04fd24b62bf8579170a128419d81b504f209fc2ca825904ae03ac07783ef128a1da42078403080e2044405832b07c10fb625c881f14961cc4403880d102628fc2d083f907fa0fec40887691016139426c84ef102a205c3d6846d0a6a08bc49687e717120a9c15c82b707da1c6459685bd0b7e196c2b086e711da12840da82790b2a096412b8945065626da32dc3b714b90fb629a846d0b4219bc35884a1093e158455b81b507da0edc1d78279126609142df865b0bed2e2629a89b30e3a1c6435186b1170f0bec2338560925b14d42d082b5037a24b44d94b858daa15825c1c3b5099a15825c0c0c707c51b5636a849e96f727045bd826693db292c4f6848896ff13bc5bec40710152dd611789ba96bf08bc15a867b13752a8627284909497) (ReplayFast.packedGroup 6 0x17641a78421062e10141f68810859306f42d3828704ea274406b82c8875b03143f38033050e06f440584c5009e1b7433e81df031e0eb4215c24504bd0eb64058033018a1f9c14381bd0dba1a341ff881309361ccc1a385a704ea0e26069830b880a2454408429789aa0a5a01cc0390b610bfe128825312890a5e2a38297145a12d423e821f03950bb61e38907122a2de40a483e30567103c22d4039806600e440b84d916f900e601c881909d6202c2038032814f0acc15882870d1a19f40ef81e10326064411680350ca228f413a4039806603143f38287045e12e40de80391016013c0f08a010d3a00cc05380db82ca0bf2053c0e915c2207201cc22f018a1f9c0de85a7097200cc14380e9103a292c3988807101a0d2c27288150a1a11b44e5818f0326064433280a705620acc01c868b0e16036c13a82450b0628f42ed865105da012c13282f1815a03f206dc1bd0b4e0a1c06a80d9006a18d402586a903c20cfc5124039818a1f9c05382b30562139440a846d01d22074286822f037a12e4019828714961cc4403880d0c862374358803903c2121c2b185b70b72012c1be8932814f08bc06287e700660a1c01c858302ca2dba01cc4e5102a03a440e850d045e03143f38033050e292c57089c2806703143f38039101600cc2d38b6a806700e44058033129a2052019c0330072202c074881d0a1a029a019c039101600cc053cabf103100ce2d882f1100a03a440e80a70f5a08bc06287e7050600e44058a4b0e62201c40684b909ca136440a881715c2036c01986dd0dae1a8c38282fd08ca178a019c80d100e1cc452580e9103a03143f380a70f5a0bc44028283045e272c57080db075e0eb423681bd0072202c25084a30a620cec17f8487062e00cc1ac88110086109c0f085e30e0a19da17fc6d30d9e1a8c3848a1b0846178a178cb87014e1eb401c880b018a1f9c074881d149616d42d185b1097213ac27284d91032205440b81bd0a6a11b40eccb3909421b6438b8484814f00e44f3880a80731da401c87ad014e0bfc18c81d885df18742d641d9902a16c4276845d10322dfc1da80e9103a12f452581d915c220142d78a070c3e158440f41d9876a03a440e84bd06961ccc24d8347149610044088907140e112c2f189ed0ac21c3440f86c7163211a41788804814f1da401c87ad0616029c177881903b22c6440242ef8c3a238a0ecc0e9103a0e2457080c50fce292c3988807101a27340ec82ef05fa08cc2d8845d0bb6178c2dc842b10810bbe06287e7076a03a440e8ae114961cc4403880d05de16c425c845d01b50e2605387090d9e16bc30e8819071216c406287e7149612e426d84e7102e205423689eb090e1224019881083b30bdc0af87cd0f1a068c56f40a7818a1f9c074881d1496207c2da85a3014e118c27c870303b2248c357880488c716c422ec0e908ba2072053c0e9103a2b8440281d9014e24945068818814f03a440e85b51496029c2ec41d98e161ac423140a7884203a440e8ae1100a0314213842d140e20443c680c703b205b4053812888bb13b4273845d10310c2e3b480390f5a1a6434d869f12461c14358830b100a2c6440f84638b5e16c423184db102d118e3148819076a130449289a286170c2c06287e701d22074231881f0b6a1abe15a85f90b62136c27688170a6a2062231c0e9103a2b842d780e9103a292c30e88190712178c2138811018e118c2ca83cb16d2098a1c4c0e9103a143440a831989ce16c2185c0c50fce169c17fc81703b7136c2d841d982da030407f41338b72177206dc56313da282c3788423085616dc3518a1a807316bc3b483fb10260d2c06287e701d2207452587330b62281c0998a390072206426a861d0c52205c1a3881f100a169c0de85b5056a0a0c20085dd10221c0c48a88e901a609da01cc76907f6204c2d880e9103a281c0998a39102a12e40e9834b018a1f9c5258731100e20342a983b50a1a13c44f685e309360894117823104521c0c384870b0e1a201449186af0d9e1ac4363861f0aba207c29985b50b4600e453882fe80732b8c474831907121234243801d03b607640ea858706160d3c13a80db007128e640a84b903a60d2c06287e701d220745258731100e203457088050c3e18a440f881909e216d42d183b50a1a126c2ec87030e121c2c38689230d5e1b3c35886c70ac615741128231045214cc17f845114e200e418c834f03b6123217fc6ff08d20a9c0a782fe826703a440e83fb1026281c2d884b91496134426f881710320ed409988050c3e207c49285618b6a176448589a282670fec40985b109be20641da80c50fce134440b81bd0b4e03a440e8a070972292c3988807101a0a0c1178ae113da14242888561134e17742bf85b914361a6434e88e911da28041388275037e0784099804d1265286e17a82fd139a0ac40b389328ac308bc14181bd0b4e1c0c387870b11d21a8c33e86b105fa27340f08ad70ac2053c0b380430ca2040c51e8a38940f109c40883c708c527c6116816705f924be15a828316be14d4117892e818b03142d749ed93e2178a4d8c57f0bb124b627588188ac3130c29b8560908308ac42089330b6e176a27fc9230dfd07f6011802b03d506960d28069041a080c27f81fc924b03a459d881c8dd310841f0463381d627a41fa85950c1609ea231c421085a)))) (q (q (ReplayFast.packedGroup 6 0x174c08a8294966f09441304a37879e28da27fcae909fe1a62598c62b0b5d2cb644d8807130d108e2da838909f217742898423126506364f58279031a086c17345d595a20dd41b985d4964306740d6870096270a9c15486110b9e0762588c46d0b4606f425f84a30dba1b643468717044f26b44e840a7837a169c02780a7044d2c3e1e3890716f2052419b800501e1089e0de85a7009e1a3433e89d104ee27240f08249032608b41138034959b06d45664b098a4a145c577454583f6145c2a28502960316442484ad3934a0ca459f430986122c02267c59f099d2606141898091cf173c2e585cd11cd270e2cc89c2926b2b4c49a4b0187422c2246fc28711bd145614185148cb70e7432d40e98b4e03a2523c3a1148d25761418b6e8e73257439c49458b3225122d6c5990b59014e1838052834b001c0d2495f938a257a0e1c00d0385288e1508a22852f187414b472b85122c020a0c2a302811486002872a871316641c444bd897a14824fec47513f92c165708b5695770a7c55d41df89ae077a164c51d05912b9e0668b1095ab02fc56a4a178a362b9a41ec5cb107926ae3138a168a9711ec2a549658faa26aa473c80f12c9038644588e6816b02d407042ff849e0bfa26ec04109b90d260208348868f01041a34a2d912600245164af9898608bc0ee45898d1a162256fc62312ad29c6069814f01fd297606181a704c503de18580f694af07ec14c4a4b86520f9251fc51b0bd514562dd82a90a2928e628285de945b224c00980110db524661448918944b22741e388a8943711b425e8488882f052c20b845a9343096437d42cb8596095413c46858666125c4d08477086610e40044345938a1a1216cc0410689071612a81c505b209e22f8c43f0be1285613c8a0d8b2a0fba0fec36b081e07be4c78b4b07c1008e003802303fa00b40f78495042e11d40e841c3801e070a505c40710e128261e780ed07ed281e088812a94070fec3bc49f589da16c24f5c27d028e09e22fbc5b50bed24b63fa8285105509fe01e803f04fd07960f285ae8dab1a2406786fc8abb1b542ae45218b3a27aa0f2c6170c3e18740f287830ed61dfc290870d8ef6139c496452193ce1dc426385210e4216c426d877d068e11b438645218a422b82386c50d076a1c84200877713ea03343b0842d02be177c1fd870d0ef21b1c483844b08d127d62cc89c313bf0f2c50a89cb8332069c18947b382221eca4e1c3e507c60c5c21084870da2177a19bc3e507c60e4419b41e58b6207944e149c5807a00fc13e41e5951a09340f28199034e068c13e8a030d85270e30f895b93ce101c4ad497985421e3a4b0c2531641256e41282850fdd25162868b2f0d4d178e12b89de8bbf178c2ba85de9217242c2ec42b78b3e0adc29e85f892730e3c1e1492d8352249412f8b730b26094c24a802d0df9249613382610332069c58248e3832e2b8246ec199034e1b6a420c25112b5207e0648b66903b16642868b36818b1664062481b96621f5a40cc1a31519205e0d18266902b093c13048138dc202dc3ce48118b92118a406ca091519202e21687609013230c30b88c4900f227c311889a8f5b1f8c30b87e4818b143406286a68f2f1e5c314862511851e5e4198623106d1cce4158625113d1cc637b862900291bc61f183e101760c3a357c5490c1d1a9e2cc850d0d290b0e2d182c30ca211442fd469588da12ec2444665927207422d6c50d0b6a16b232ec59f05a118c62cd8b0e8b5b17642cf85ac8b73094c36d4187830e094c37b45b787560ea430645ad8a6a1c0c47685608b0b0ff4453456188da12ec25045558aaa156620183fd1129155654187768a432d4c3b24515848e0a7c4e889b90bb9133e38586b10e06248c25d85351346117c2fb44c184ae072413e44a58f760fe43de449d84ae0c42242c5b51441119612c89f488c7093c14a445d8f2e2582215c88b0a42145447344258b9a2be20fcc51703f10eb61958a10871316dc28585da869f16142434133884a04ca029c6310d4e014a185c105027a0402164c4cf12f1083e2678b1283bf151423d869483b300cc40d40e993a206f42c384a0818b1b4427c40398e222ba2019c0390f5a00cc4f38b7c8153052407840398072205c0198407170100e601c8805015212e426189c5103102a60548039100a2c6440f85b1125a02a4272881508da03a440e85b5018a1f9c0de85a7149614d40ec40a9807220140548abd103102a606287e700660a1c0de880b098a0ffc409804f09361ccc1a3820f0cea077c0c782c9085600cc06287e7050e02a42d38039100a2d345c3420f815203143f381bd101613142d38039100a23b42508535170d02a606287e70066126c399834710160a1c0de83ff1026161c2bf820f093a11b440a846b0b4e03e440782c904ea243c38b830b069e20441e3890716f2112c0a483e501e20cbc0548597101217dc40f434f880a00ca185c0331016126c399834707fe0c2c40942c9871200ca107c0c50fce00cc14381bd101613141ff8813009e126c39983470b4e00e440283ad094612942c3857f08da14bc40a820f03c219d4474827513a2034c15389c7103214d440f861f0c1e16341f9420f8072201410789c71031083e10780c50fce00cc26283ff1026013c01c80e9103a292c398880d0ab208c429a855505921a1c34587050cba) (ReplayFast.packedGroup 6 0x221e0e4834491070cac1f4487f84ae268243dc03d00820fca078c00f01e121de45f85a51159218e4508617113d211621c8a6a907f0f1c58783f29053170c49548238b220f6424b40a981520fba3f9c329160223323eac64111b6179c42288a08ae715e42b98a20838b0f1c466407d80fa07123dcc07d16f51dd603e8b6a8d0b01f4342474580fa2942004c07d0011004603e80108e8301f4411401380fa004a170c07d05c10b7603e82dc81cf01f4073423580fa08d239fc07d12bd1a5e03e8a28811301f404446738fd2169c41843318bfe0fc2065c0cb06620fa2338c3e1005a0f8a2b5c43308720382165c2cb03b107b604a809b03d90b8e26d84d90f69077e0ef84d70686241c171840f01c1123e2e285c701c111862e28a3e88bb27bc24543b390a2136443642918ba20ddc2ff845b02960a54148825503f61f2a1d5c89d0f4610f446343a9913e1e9421d843515dd0e9e21e843308721172120c8ab131e227a0cac25504f901f6445824100fa0fec0ca424180fa0e9c1d4887b120e21dc4f3840110c507ae0f681eb034609021d2c6250bd50dc63398aaa86df069c2db419593ce218a000c0010ce2065203ec7b900fa222a1b3c0c900d204aa17ac3b30ac50b9611782f4847f0a9c34141e7844a08320e7c2a3123105f60de82d0824b031c2d88b5d091e021e0d081b3010b0f2c189407d8faa0e9c1d4856b0b5e01f444786171126079c1d28829045e021c04287f305d20a0c15a85a302fa220c26181bd162e14d40ec85c908c6049443f85610db21c5c2304125959604945c8417d83a60e9c04383ab05ca13644e08863039612dc2c9877480fb079c1d28829045e074c41f873f010e221c3f9828311c6120c11f8883039e130c0de807d125e224c47382f50d321a744748a0113a2077456b8249049605f4000867080fb06bc3a0836f010a01f41b8836705460a7c22e81d912c2093c5c880c90d2e1d1452a48e3874a20a444387f30506079c117887f11c616640f3850d139e0764127836f06e20d9c5c7889311ce0bd434d87050bbe10b4213845d13ca21da2b5c24d151a15ac13043a58faa0e943f98887932e2a341d383a90ad725fc4a880bb141215521d2c1d3074e021c1d582690ad6220c17284d910c61f543ba859304a20e923bac25f12fe25442038774901f093c4f2456b8faa06f42b585af0c3e224c312888f03ce0dbc1b88367101e097c1308a8b12fe21fc05d80b70b5a21dc214845c901f079c1b7837106ce093c1288253101e25fc1508b1704ce11741438ad48ad709a42d7861f1126074c0f383a7010e0eac2b58593049e0944129880f03961a5c25b8883162e1f54143897f0eea16de06182668ad709a40e9856b11060b9426c8863080221dc3ea825f0d1225fa2b5c5af0c3e224c312888f0b6a079c3ea8a8b04be21fc0c789448acf136455144bd817e265a224c0bf04cd0e960e584b6847f134422441e7910e222c1d583a503ce08fc41486290ada08ec3ea423f9116079c44383a5075608fc2768b96867b188c2d7423f8f72222c443856b0fe616dc30e8893067a08fc441433d9116221c26a82e4847f0ad42b3888b110e12f411f887f074e0ea419e840110f6241c43b48e386de0dc41b382a311c61174531897e867b113c19e8b108b6f16bc445456b9116221c2db8863070215aa2dbc88b157e221a2b3c8871116159c27687b905061fcc26a84eb10c615ae3ea823f080216dc43b45678b62222a11fc07d03ce221c1d283ab1116137c2b580870ace18a45cc823f11f606bc4894b99910e222c1d583a503ce137c5cbc56b04721f525cac2b509fd239e1d483670756239a5c9c2a915b12e460d78a1e9337266c25b416782ce19625a8c1bd04dd21261238848961303344cb497f833a06b434b496b951a2d444cb46138e0a176a0f3c88b110e079c43f851f0fa9079e0f387d485cb0e9c04383ab095e25fc23e81ca83cf079c443836f142e2c24172838111050b9628282e5097b2afc43142e585ca16d41d383a9097a21dc48383fb10f516de3a08371151a09345c888e5035a067434483130b2d12f62cc842712d612f2172c5b705ca220a2dbc8930c3a16dc2c583a70756135425742e5912618742db85cf07520eac30981d3010e021424d8b9116320b925c8c58f151a06b40ce82610a421a5a0f3c8870f721f5444584ed0472068c12f81e7074e021c1d58593049a094425781d088930e9c1d5844891cf0a9c15488e70c290bce0ac82f2971f26ec5c3c8f309f1035612580d504e907164f581c501112e062cd8599112d15f60ce8a8c84ef13242cc8193063e1232137c2770afa09ba4b9c25b12e51bae476892306a22ae419d8a5288c31a74375846105f5277645988c10a1a231a0cfc19f0a5627725bfc5b513152dae28c8b6a96fb0fec4124b7b8a5a146c0094b6f833a23fa5b5c52b00252da65b48b6b115e130c4584b6b897e132445c4b698f7e1f0c25d87c096cf2d9c26484cd10d12d9e45884cb10d91236286848c96bf0cac06583e496af185c2e18b4d8bd60e5c2f6494b929609925a5c8b70c3a22c2424c2bd10912d1e001800d0d7524c61b6893096472c8c13086e3035a1f2a591c26704be09445914b3b8ade0e3c2b4421b8436080a57ec4010fdd1b8e1288afc80eb01d43714af3892e124c1c88af2967310ec21a8aa4822b)) (q (ReplayFast.packedGroup 6 0x60c0d9830e9463015405f82c989a60b243f044fd924623a427e499b848a1654518827289fb0d0c521812781a6049a137c1ad0ddd049e1378273036a160c4d685f9089614bc4cd4057948625bc2ff8595024d00c602b803089a70d0c269847509fa08845d4480d941a0992058c0b11019194e12785c90ca60982475c8eb10910576116815d05f52c8e15e8805049e097c13087cf035a02cc0ce86f695b7166c56bc2a315ad059e0af8ad905f600cc11785c90fae2b7c44d415782ae059a56bc8f514892b061278a8a955701543ff4a9d901e07624ddc599053e0aec4dd822d08452a065c8820f03b2230414f8b74898b06842624a5d817e298c130826704a21bdc0d687ce93fb06b439249ef902a2b824f5c9ef1129275e05f88149397047c05f8a631645259e41a82830ffd25060d686c8901b097407281b08a8b298c130826704a218ea1e9c5c9174e23ec23d851b0a8a27f2110c4b3095e060411042c993fe163c1644135849e0e52096c8ed11d20ad40de89d1044e2d440748249049604d429e80df0cbe19841e98634822709940d6819d0df60f3c0d880ab03b2044c14f88c716f623ec09647e7863e122a26ec699044f23a44918226898b06cc37c404d856a0abc3f34049898a222442b8757113a22cc3ff849d063611b424586cb0da623a447689230cfa274407489c90492092c4d6853d009201345d6449d976222721e9c655045a2b5a1aac1b303421bea0d8c3cf166906360348b1a81c706f417d895d0d3a09145008adb04c901f619b802f07c901565d98055101a015445081b101c60154450807d0b62071c5df818c838f0d541a340e380aa228407181b187f21004456887306862efa071c055114201f425e80e3031b0fe445640e781862ed436d40e381d62efc2548103068e04fc19a8a1c80fb01544644031865a06c4018405587a6093402a89e703b60d1c5df88d51775016612680851282253a02ac24d07a6127401d805500b202144b38bb9038e039c4eb89eb00fa038c044818d09b9021602d80550076031c13181990352021419b496787a6127402d8347177e016c4f4449d849a0f4c4a0894f093a09344a08a9d129f031c080826314ba00f40cc89cb061e0f9224ec3d31282253c075849d177e259c5d74a1982e6040a4a0c0b301c60402173c03b020109fe0608a18832b00f401f807f010209fc0ca82e687a72a0412685b10b5e0f4c26a862b09d60d1c5df892713d10f4e54084bd17660cd41e9882b0e7e2504403c3f910591cfe200882487a72a042d78623097a175c2d8833500661704157873f09b225041e9898b0e3a1a8c555815f053a0be41fc87bb045e201a555c3f90f310f4e1e987bc928316c40758bbf09520d5409f81028e7f1cfc5dc89e88e7f0d1c5df89e887a70abc45288a70f362b04117815f053a250219ac24d066a2aac2e4873f001e2a340c2818307a52efe0758744977b27145684bbb8fb20fec3e94845886621125dcc24d01d6024c3a284c101662ebe0618310953b105c4a7c8a907f2227220bc24d01d6024c2608ba2866b093455585c904be003c003847d03060cd41e9c597053210741e942c98592253a19ac0eb0e8a13041884127882e0a52087c10f024d054e585815305ee0cd417e449d81d61d140498101093a0d1a540c997175e2e8a39fc25501d62a745408194893b015c24e409381d6040407f80930e7d2b4e2708ad294130e9c3cc413f827e28241734bb78332069c39245f58afe17d42504bb593821f925d9c0c7132d2ec62ce88b2975f27043f04a9d84aa065454e827a975b18d42288650824f05a40934bab8bde17b428e862c80cf002c088806701112ea628e84e10925137618a822309b92aae12689c50b92265c329c0b301862b4231dc6f5035a1f6219ac22d1555054e0a9815d0c790ae615c863a8593194c164839106692e9e2f685ef0a4618b2164c2c9129f18b44a749fd8c5a17aa19ac2c90a3a0cd401789fc974b09845d1c0b301861bea5d0c5c90bd52e7e56c871115512e7634c8ad8973706740d686da973306640d386fa972f098c0d3833689ab16c42d784d50c550cc612c83cf01da0cc4055418d838e093423e819903192bbe420826115de097a5bdc5c517112646066899096d722842d08894910f003c4434b638176033c5684b55905a0a243de4ab19562232259ac111015528a6004801314512c3e2e585cd00252c0628c8496936f0ccc4db4a3b877e28ea577c02b0df52b2e2e684570c292a8e2e78b548a2f0ccc0d88496817b1f84292851701c100c605e803094ab15ac2f74a518a5614640704a2d85520762514c0110df924060af89010ae5289e2e18b62941301ec0b949e993d20fe44f7c40110cd27a644a83fb10c9275659a85da934308bc5c14989944e167c2d187fa92ff01ec1e145a98b52168c2d087f692bf1e142d1876689b7136c2778346825b04b403580e0925f108421683e301821e8a255c9d5095627a243bc8770b3e1684452492b8f0a167c3be487f90fe1bcc37d44dd896e137425849138a36038247dc437087e0382473cb7907c904ae19785cb0fd904a62e6832f0929023e094812b027a023c0ba48e3887210cc516449d84b21272197c333065e236e1bc88cd8022004c18748bf88f2165a449c32f0a561262065c43b0195223e2f68b4d08660382445c2551311) (q (ReplayFast.packedGroup 6 0xad408f81bd01d2229c51b805107ea01040a18033069b23ac56c40518506047c069803d16a2050c4748b9d0065006e14182b50036059c34c869b0d3a248c11386cd140217ec44c85750afe17044288033113608bc12785b1152e097c25c84d9112e063c432848b069a078a00dc33d07a6006c45c8401076616c200dc42905060ad40af80f9045e0bec34c869b0d3a1a8449186bf14021b1c2fe85fb08d20e8c29985570aea16042e085bf08020edc1d78033049e098412f80ad031e0f5c0f1830700361ae4325805087a70a0c15a81bd02e20e0c019824f0fbe09844e083098166030c00a417780be00c402a87f502ee112c22787f7146e0c24397815f023e16bc31187fd045e050c019829d009a0be434c892315260f4a0a1c5c9049e194c12f81850306165c1498299079a046e0a1811a82ef01540bb830988020c220bbc177054e01342e4824f04c20a4c12f80b3018610ae0c186f882ef05dc1e9c7fb064f16c426c8afc82ef05dc116c33d0ff905de397815f045e14d42fe871d0d460be414e80330f9627043294063845e14d455682fa80bf017c031844b089e1e6c51b878913821bb407fc0c3158d03a607f80e90b062742031c05f0f3208b415a803100c61e94213859b0dfe1c543828a450f122b84127826104be02cc061816b833a1bb2031c5af0c461e840b8879f14fa10043c9405f845a0a0c15a803100be018c44f85b502d61bfc5bf844b112a275c2d784d5143a16c4019862b11320d1c26f824707de225c5c089d1078a11b42c4416b913e21d4421874305061c7438a86a30d1a1c1405f89d700662b8459382b91376225a031c05f045a00c4031844f02d628744f5416b82d6135450e840110d505ae0ae845108960a0c15a8327093603e442d875b02d6275c45a8a1d006616742368177068e091c2e0868707de0f1432b415d8aa62cc2074c535098629ec07f891d01d1018e02f822d056a00c403183b9084e166c0ae43b989aa22f2031c283056a06f403183838b82212448885fa864f109c2cd851500c505ae46184df0b61017e018822d00be112c227816b064e0cf44534327946e02fc47c82670b5e09443118015035a1f7a0b5c44f02d602fc2a2416b85060ad4117844b146e05ac474869905f6053c05f88f904ce04141288a0d004a0c420b5c28308960ad44cd88f881ff243c38b868b0cde06f426185f514f5017e018822d05060ad44eb8033048e17042fd871d0d1a15044e880d3017e03fc1338a6304c204040b58251004a017c53e86ee81ff02fc07f41cb87160d741ad8007064e25fc0e54171856a14d42fe871d0e321a34337817086ff09740888a57002108b602a822d0f150c2650e87ee845b01544e5415d8dfe1c543828a45053e018e4eb8032806300c441a4057837a1c4a024c1bd109100c601887c4808b2d241384031913a0fe4022849d116600c402a896715560ad444e875710ae03e4454840110de012434c88e900ae112c22884fd02ee22ea02bc92311d2089c2fd89ad117616cc2e0827303b2034c02b404990de22a424e88b3113a10a415a815f15b6231c07c8ad902ba0bec0ec87e1044a08bc2e4824f1182148c0468ba304ca06c4072805711760124031408d833a25ea031c46d097e089c58886c50d960cfc23486ab0d7a0ee418e837f090d011644e83f9006201544b38aab056a2274214815f15b6231c1848699124623a434f875710ae222407c88a9080221bc26988bb044e27445a8844d08a2117c2c1824b0bf20adc06f853b0cbe198433186b9147a1954031822d008a0232184c15f15b20bec0ec87e1045e17245c881af0a5223045d580c3174611e457940318f46227401883f911510b262f685ef085618b2152c1af0fc100c63e280bf15560ad402a80f912ce227401888c70b6a109c2cd8113021e1bfc2258049146e07742cd8427148a100438184fd10dd077614f81d90fc2055e50f897302ad043e4638759017e1c5438285dd0bb21f8414f850513ba076405889730df606b4034820d021e08d2089c0bf0a3a076414f8515148a22ec38786a315021f82018c05512ce2aac44e80bf01f200c4089844b009228dc200886f0686283413287e10363150c0abc1ad0df50126228844d08961274459889d0eae215c15a88bb037a12fc236804902ee1a1c345890f0d9a190c33787170bea128425182b70a760cec0ab8489091607741c1822d061105de23684bf037a0fac4e88b510496034c06f83f50cbe0cec51e84a311de06c2024c34b00920d1c0abc18f1019044e24e88b300aa259c15a889d0eae215c44483eb02ae22ec200886f0226243c38b82c882d30e2c017835a82270d0c02a8967056a02fc15281d90b8221242a085fb036a034c38e817712de1a5c35184d70b2a05a446087e102262dd2164c5fb0b820764152c3d30fc1055e2eb82b5037a12fc236822716221a643658401067e1aa43568693036228f44e8868b121e19bc38b84a10bf614f42e08157054a0bda0d8c1930fcd00c602a80bf0362112c16480bf0fc2150c4ff81af12c21bec5068031068d147605f80b1049e0d5413241b180aa259c15a889d017e28c445d81b1121e1c5c28e840110dd06c60de89d116a2212412280d303b209940d883548a3b1d6405f85fb0bfa16cc2e0852f0a6a2eac0ec88c111f602c4127851d09c211dc28182650922) (ReplayFast.packedGroup 6 0xe842fe40c18b320a0c117850d171d00c614182b501d205c200dc031021e006c0608737026e20b41fd8a1d104904de0638176825f269c4e8412d931e0f941948347120e0fcc0a482b2821f006c06080310f5e04b4416810f018e04bc54b85b109b2059a097c0550fd204bc40282bd018e0f942eb8831026e20bc09c89b3123a05f209bc32916f9043e2ca8927003503060188834816b28bc2fd4031803601540188143016a1eac3e382b50b6a031c060878702be10b4151810f0f7a113c5bf83fb0e3a1c5438d87b50d461c1436382f90bba177c23485990a0a156c3df8ad30f85043e1e3898f07ca135450e8391068e04dc22340b58286006c0188055016a0a0c40080c7021e1e2c0ee82090fee0a8c216815f0b6a2a241fd871d0e2a1fbc351870505f217742ef822f0b3214143fe8ad30ff107761e3898f07ca135450e893107220d1c5528137881e241a087c055018e1f2c13388f9035a1b8a05ac1430062006c02a80c103ba0ad405a810f0d321a6c47489230e0a04dc5bf879b085a0a8c07189a70b3227444518a97114904de45583b9089e089a087c2b5021e03743cd80c716fe205438e803315c21a342a08a7105ed043e45587a5173e031c40a8032816b01540ee82b5078e02d434c88e91246043c1dc86ff08960fc406982730aee038c26a879e816b0f1c43d80b501ba1e24063898f09aa205409b84210f3e00cc3ce85990a2902d61e3887b0f4a031c56c8125143a02d401941dd90021e2c06381dd0413205402641dd8546057c06385b50e5e038c17b85990d321fe44918b5d15121bfc262844b146d03060188143003603044f28b2704ce165450e807c836316642114177878e2874092816780fa099a0a1c01b0286031c3d489c104ce1a244a041438062006c02a812d02860a0c3fb812f006601344e58aa90f161c740af829d0d460be4117822c828704b4018801b00aa04bc019804d0286059c0bb8b9f018e150c1338689035a1bb20bbc0c70a86099c34481ad0de9059e3ec8b9f0f11050e13f859511f104be063881482370a4c08d8298825b006c089c3c710f6031c1f282670d1209840178251061d043e4748227145e2d42028c47d00a102c627289a480a3096c1ca40318036015401880510f8a259c3ff88c711520ad45bf844f0e3a1c54351868d0e0a02c43d180dd82be0a8c17b40b1856a1f84063875710ae222405888bb150222cc4eb81d9053e0ae44dd40b1837a27445a88383048a034c0ec88ff16de06b43d986fa80a31f1455582b50062006c02a89671152113c08787a302be2e7c0ec805109ba043c3d1815f018e113c3ab8857111201544b382b50b92014434c86a111d21b1c0588923084215ac4c585fd135a11a427985bf04e609c406e81b9022502c605883e28227196c1a083650dca0ec432c40518b92259c17d87e1044a08bc5d380510a462302087c27f087a1634058c3c9059100c63e2803100360f1c02a8967016215dc3ff82b5118e166406388b3136e2c6c08786990fc206bc5c888ff03b22b643d1410f91d2248c1398a2f0dfd02c61e387ff118e0ad42da80e30f4624bc089810f0dfe112c05881d9053e291438188e9024f29841f840b1856a044c45980c70eae215c44483c707d603e4058824f03ba23fc522807d0e061c3c27e867d117612fc09640e382be10b456b40b580fa2d0a036c96f0686049a018c7c5003601544b38993078e1ffc3d182b5018e0f8c2b58031116601b445d847b16f604d40ec85c115b21a64474892315da266a036c4330f46057c06387ff056a259c0de84bf08da26043f08a1701c60894028834d03b101462b585c5018e2d0c12781fb036206b41498209016a01b403d82e880630f1c06389b7163627fc3f0401b803601543f48b23003620ac0288031143a1cfa028c0310bae006c41587af00a204e4097844b089e20b451b87cf138203fc37b41398f2e16ba097c11f00aa1fa440387370b62017c40285c10bf61c643378401104a13644a6883102fa20ba02fc143001e194a028c01b14ba1e3a00dc03100aa006c3d587bb00a2017c50e80df88021ed202fc7bb023e0ad419e87c300be112c22787bd146e16c406f8033048e170420087b505c625343e087bf1526167423687150e32195c33783c506a20cec1f740df849e037a072cad90e222a4a06fc2610286030c00686c880bf1eec19e87c30852057c08f82b50e4e1edc25283f908021ed42d88a7d129a12e43e087bf0a6a167423685fd0e3a1c5438d87190d461b34363866f08d20d442b0833b067e1ab402f81bf076e09ac32c812f02721a5c084803d01ca050c019405f82be2b6417d80330ab6093c12f818f0d29014600d8787017e099c531826104a21b240d687a8803700c402f815f02ee0ad4141801b00a2227c151842d05ee1a6434d88e90e0a12144d38b8113a22a5c44c405182be0ad4141842915b6100450e887080370a0c15a801b0896113c0288167112a1a6451b88e913361f5c4e089fd04bd014600d833d00a216c406f88b908020eca06fc44f0b62100406f886709b2229206fc15f05060ad411782fb0d3e1ac434c868f11d2113c2d884b908a211341d0844b023e03e451b899b04de2a5c26c886910762d1c55b81430066117c12385c1053a150414685630216143c4c680de84df1f744e0826f04bd0146227844b0506))))) (q (q (q (ReplayFast.packedGroup 6 0x10ac44c40378b32167c01b4451832a074c04985f305d6114400d8bb311322ee45b544518be60bac215c59f00a9105e59087e287070e542e48381830a2d8a1a7c3fb0ee10cd62cc84bf08da122c36885dc832b024c3bb8997019e02ec37e857d0ec9024e2f980070b3e168c0498781156222ec20b87fe8127001c2d185a10b3e017c2f982eb066a06540498381125621dc2d884eb068e2efa049c24d0efe229c04988b8866b1ffc4c483810ff90c9e280818b090101b6228806d0896164457585fc858f1e8c3e2884114c629940d382668587168c4748923169226f20b8c5a31312076c3d540a38be60bac15382af0585013615382b5009a204412785c9032e2054149802b014610aa09fc00900262b4202fc403000e168c2f9805f13120c9c3ff405f82e20934163800702e217cc1758195066a16842cf83d500be04fa19ac171000e168c2cf85f3066a0e0c3ff43358be6154c2314171800e17cc200834e80bf12f419a805f02e104fe175824d097a117407589e30b621d145dc813f08c11176452840114be11721c1c5530706118e1758b3088c3071c08143839562105c45d409381d613042d88093070612aa22fc2eb09a911762d888a8869f24ac3c08a7d0ee106e60cc8266808b248c47485390372011218ec31d0a1e0d3a1e9c3d304bd029e14380a68063167c01840578b4e015a21bc5c3086d029e26580a688a3168c27e410f8b3e043a0d5c2a31201008e0d58022826f0a0c09b4057897e015a226c257110d0bce14e82f282fb167c0be44498b321232196cb1d065910fe1518572887b13943f9419f88f2067a21bc7d512a90e962e483a4885f09445b74429849a1b8a168c16104660bea0e0c7e10742205a0dbc29f05461f840ec83a1172105ae12682a30766265c25e895104be030c0b5878882f7148c5d04037897614d428685b509f203140db8b2b0e0608cc115839d11da248c16885f9006e05ec15a81c0881b1dfc3b380310ef90dfe0d68a1e86cb1a340698b50869b2a6c54284b08577091c2da88e90d1e248c15d828d0bf21bfc2068364861b0d3450f4307860e0c3424342438fb62a344cb81ad033a204a106c20d041607d4121437186fe174400841c186e20702211c1810dd90f5e07584a88637131c18d433986720d621a7c34f07ad0f4e4a8819887a31f841e7c1ad033a1bea18dc59b06361434597848c8707030c0598312858f1f844e08ba48583144c52342b38b360a8c21741b78a6a12ec40e41a797321f120ccc1b7034606640d386c2836f1ea40d6819d0d9105a6474892310922b342fc40ab83422672047c111011e281c055806b0b1a0f441bf409f848e0762003c40305660bac2f98055000e100c0b4400788060f4c1c18033079e001c0c782eb0be601542118767048e1db438f85c104be099c129825115aa1bf43b08017053a2b645cf869911d21a3c49182710a820a3416081b7013e0b1a211ca8f000d0f4e003818f05d617cc02a828905062a343b343838706001a1e7c007055e0e0c0ec43a18fc20e843d142b385d617cc1594383831e065a003c5f305d60f541c1800700aa100c50e8a7e8773028c23143b385461d8457089ef071a1d921d8c3cf01da0fc21d0c97314c90e364b98ad48707015453942c3806609342e4881105860a4a1b7ca4f07320e3410e88f686bb069c0cc8014800f100c003432d92b61eaa161c99701460d72074c0e911be0cb42c182c286bb2a340ca802b03062b421a6c7870f5225cc05b80c90d910d06420826704c2069c0d182530d850cb651e88de85d3093c14942c9850a0a243ff87c5049a23543f042b992e2118447d400780aa1e0400381698ec600964f38a7e800f0154003878102d2074c1418767049a1554200877114fa1d944e0825f004a00ac06881cb81422db42324025849a097c0128ad482d30b241418043932e1d9a003c055000e1dfc15986230802261c3b84025833a1d92003c2b300aa1554200877113ce1d8c4a6877b004a0ba454687630aa61d9c018877d09b20d0c5bc8591165212cc543800703960db415c40258ef61674021831713ce1d8c2a989970ece00c43be84d906860d6c1ab8095127226d402e80251295010e4f387630ef6132411789970ece00c43be84d90686010c132859304a22ca2021c1690442010c235845d03c50ba6264822f00aa00ac53e877d006214d423687670eca067456a86fd0ec202840af8b4e859324943b142b98672017404a8356856701543c0427f8a3607ec102426f887e10dc514426b88ee124a12dc44912a22e6a116c4e50932124c1968af680ab0154073c95101ce2544133826104a2082636d81ad0fc907be420895111ba16dc36d40878652021c4df417786522844043c08707c904e605980c30db504de0de8af8821f14d44768923093d021612980b304c5016e1e48b8480ab006c02a81dd021d015609c801b00aa04dc0ed89fb02ee016c06380850b2a0c644684085818e02144a783cb0137098c0d48b9680b7016c2778a0f06ba0c8c04d41ed82ee0f1c4f38907122a0c640a4845b06d610cc0f741dd8b5e16c4276862a82e321041b789510de904e60b88139003505de26d85b081370f0c03d809b0cca07b20b8c13700361004420895106de050e4f386ba827321044a88725176e16da09bc01b021f21045d1826704c2094c5cc40e98746) (ReplayFast.packedGroup 6 0x20c2b34007800e013c05180f301da006c05a82890bae079c06587f5165a136415a85a3045e296434c88e9124601b2003c04f01e6028c00d80f90b5e2a344cb862314fa00ac0e580d11036017c003859f1171072e00781ca83af19c41f0832311b506462cf84bf08da128c0da81d503ae0a0406982f082ef2c4453c844b0dba0d941f840a38be6028c0274095899202520b0c59108fa0aea04ac6990d3a1a7c47489230586011450086b1137a14cc5788249135a092c31b845308aa18f435b850f05e90176272832906b60d5c01d809502ee033c02e40f38ab2006a041c24d154e020c10f80f3095103b631189868197079c1c040b583fa1eea051c2eb1439013e02780ca80ab0a240b087c480730abc01c40518592006a027c051009e01542f981ed032101460278055003627ec20b404f8322014402a804f03fa1eec1e380a3003603e42f98991068a03b43c381d9056e1eac4f985a3016a1a62027c19100a2015420c8b7700360a2405180f90be626441a281d90b8203b4176834709a211d44ba885515d21a6434e869f02d2280435887ef009e1ff2076c0ed083f2a5c1a34345878e0d1409a82ed08ea0d1a20cc05100aa2ddc20b801a8703226444d80310fe90146028801b067b101c3da41fd80be001c3e1859f10a21f02028c055067a006c0c880a300aa01440ec82890be6105c1e38991080e21b43c980e515b221ac34c81fd0fde168c05a41fd878e21ec12681fd0b6216bc25385970bce0aec4e087d280a3172407c85f3049e105c1e3813510f601441c0807c80a30f1c43d824f0b922a3413282ed16c601441a34417880e219402f886c807300e4554440d87aa0d3a205c3ff0f350d161e38255072a11d41a240a380aa028c026434d87ee246c20f42c187fa22a2113c0cd11fe2c1c58d41dd849e23fa0b8c0cf01761bea0aac40710dd03be3f08b91019e02ec52686fb033e05c434140b9817203ba02ac0550197055443740b992e610ec03580cb017106c608a889c82c30a143ff8115849a1a2457740ef84aa293408a80e081731bec05c8a0680ab01540aa887080ab17cc17581dd036216d402a801b01f217cc1a681d9055e0a7c07782b702c20bb41a384d108ea2ba434c81690443101c3f74161856e0a7c2f982eb05b2089c11082c081df17cc175833502c203b61e3887b122a241c07780ed081e10641f68671061e2d1445f434d81f217cc175834d066a0584176422189a211d448484af044218ac2b28a9a869b17cc175833509aa0d161e3887b04aa0d1c0968915120e03bc050840f0ba60fb4338859708f20c3a160c5f30b520a7c1578ae909fe1a6422788e90fee2c0c45241698b4605a2027c22f08ea134402784cd14de07840c781b506990ade17582850659079e02f80070b461ff202ac01b01f206c40f38055056e0b0205ac92311d2170405a8540856f2a34344841683cf0154438801b07fe22aa02ac05502aa21a202ac055053e07640d8801b03ce0adc07c82c1907e0d1c2f9845e857719c437842b7854603e41fe824f05d61f643cd897311fe0334047863a83cf06c42f981e700aa0a7c0ec8255003606c407c82a313de2a344f28689068a033c21140558362006c07c85f305d601540c88161107d089e2f985a90f7a1eac22782851729064600d815512410306066834080ab01540d8824d04c202ec0cc8a8c80b3033c05d801480ab16640d8801b051201540aa886110761cec0c887ef056a168c060816500b2038c574864916fe1e4c34c85130a16219c06682bb078e01f450f81d8832306c42f982eb0322248400d41e785d606460fe816189aa0d1a0aac4070035029e2cc850d170e246202ac01b051216642da81b101f2126c2cf8347081620fc02a883b0e761fbc43382b501b22d4434388e9121e1c1434c87170bb60e243958b0b05821bfa02ac01b009e16d425f8599085611440c883fb0fb21fdc3a3879b00aa029c066842f031e1c3c4b08a1f0bb61bd40ec850500d2079c49e405588a210ac02782890b3216d43fb8747056a2724053840d0cea1b4c387871d02aa05841138a1b0712177415b805488a30ffc423442b87fe21e20c8c3ff085606440c981590b3e0a242cc87f70e8e0ad405381bd0c920bdc38785130a161a6409988e90d6e09c41258636885705640278289081a0ffc3fb440d856a272447082f68817006c0d8849b068e17cc0fe8335880e24820fec3c7120e07f407742f18b3216d419a8a45062e1c3c1f2864505e106c60d883b38806006a1b8c4010fa50d3e133825f04a22b9a0d8c947003500be017830e832b05fc108863e82e3174c00941678f7217ba047c08f022710ec21a837080b31c7438a86a30e0a27c44e68b0b036100de14f876917221d9200dc5f305d6016401b801b02ce1ffa049c3cf04c50156289840b1265006e01b80590be60bac00d817100a9006e01b809300b217cc17581d30036044c2d44093812600dc02c85f305d61fd40b3c5a300a900de02c80930be61ddc3c081670ec600dc3c181ed0ef2279c1a7403782ce1d8c01b89f50efd00de1d9876303b61df401b870c82cf06543be8a970b6213643b883fb0ef21d941e389c10daa059a0cac5f312be126c206849b0b622afc26f8771068e20fc5014059812611440ca842b113a01643e2442b849a024c0ca8451124e17cc17587bb03b6)) (q (ReplayFast.packedGroup 6 0x170c07c881503ba093c06780bb07fa1bec454817f83ee0a6408d809d923603a2034c7c50362231c201889d0f8a05dc3ff8165013a163c2e781d9034623fc03487a31166038e2cc81d0815f068c113409d809e1f140bb81df0ffe231c201889d05d6068c07182f70d321a6c474868f0cd61c143178239013a0b041e381c0813b100c44e88570eae02b450f81d90b76091c146828b013a07c40c687a3085a10fc05785df04e213dc0bf82110d0107060d181c103b216ec123828b03e206343d1842d0246177c0308505040d063647f818d040507060d187590382062c08381408317093c50f85970532062c5b141df8ffe100c44e87c502ee068c051404f809e1f140d8c4030361013e201889d02ee013c2e180ab947e223a051c2a70552076450f868302e1013e16087c5009e05da034c58b0b9a172c528832f092d013e46387ff080622743ac80f90346038c02780a3116627742cc8069085a07442ef81d90e1e173c1278a1f0d462d8c11f80dc80d3070403481d9044a273a051c403113a068c3ac840710de028c274859312d1013e0d1889d078e1ffc3ac823900d2047c05588b30b3207440ec85cf049e287c2cb80bb16c6062c14c891b009e0fc20e8c2a9144623cc06e40ab8472068c107851f09c612642b48893015615c4194854903a207a41e0406983461e8c0e088ff0b1e01a458d41cb8c06182c2f1824d16c6026a0ddc5af0fc105de0bb87a8836f261c48b884d068e20fa0c8c4e709b620fa0c2cb61111d05de3f0816393ce25da094c58b0251055e15382db05ee076434d85bb0c25054e06683190e521ef41e3898f07ca10d4199832f0b961fb41288253061d04fe20187d6825b0324592411585460a7c3c6406980d2045430741278eea125a034c0690436069208ac069034a0874101410f8016000c00686c281e7076414e82c681df18644ab40ed93621222074c3cd08ae0fc2072c52f00ad038e14f81d905460e844f740db81120b7435740cb8a1a2cf205cc61d122d02d609183870bc1029e1e684570699024e27582ee80d723d42ed406386f2004409f404d90f2013202ac61d0b5d01461fc86f4809f106c49d404d908e1d1c4994045850a0adc3ff403983320c3201bc783006e0a8c14f87610eca0e343b4401b800e00c402283d50bae01341d587e100360a7402a401b800e006c01c87ff056a00c4022804d050a0ff4454804f0be60bac21c848f0ad61f8428d85eb0c5a077c45d8ae90d3223a4347851b0ffe014411c81a3040a09fc0f881d9048e26ba028c7ff0f8a274404a809e809b001c0188045009e17cc175804d0fc100e6018804507aa175c003804f0be60bac01c87a307561f8415c8ba70c5a1794247832300d60e6a01cc0070036047c018804507aa1d6402785f305d609343f08051009a10e4219856b091e018c0ec829d007222a4512859708fe2d8c198809280c71f8412682690be60a440fd811b07620b02026cba70b1a1acc2474031800e013c00d88c7008a0f5402681b700c61ffc14285a307fa22a451281c5084200c2031c045009e01341948007118e06dc1ea87590036093405187c50512018c57486990d36248c3828b7f115228940e283e50842033c05d85df06aa1bec2828af480c701140268007054e0abc07781d8809b001c4598007118e166400d804507aa013c02687ff050a0ad407183fd0f4628945af8b1b13c901360228007118e1f84026829f00ab02540ec404d800e1f8412688c70b32011400d85f300aa01340718ae90f461a6406688ff12460f3c5bf83311151015600387e1049a01144638599003605941ea88890eae013c1a582a7055e076405c87a300a20454526842d090a0ff43e287030e1e22a451280a711da1a8c460815301b61aac112833f00aa064403181df1175028e19484e9035212545a0858b010502561278689079e097a031c759057616341e58b6302ad0156341808d0ba61494070404d808a001c02a801a808b001c1d9889c80630ad427f8ae908961a6434d83f111d21c1406989a704e5001e02789e7009e006c07c85f30146001c01880ed078e018c15b82ed06760d0c02287ab0f821f0c15a804d025a0f1c43d89910f0e03940ec85c9049e04d4041c47916c501360b287c30f821ec439387b70f7e2da41a8810f0db21a64373871705a22b140dd83af0a1e268a022c04f129a006c0518007009e00c40b280ed00c603e42f982ed0686262419d82b7078e2da40268083045e011452c81d90d3217044748923021e17ec3fd844b024d020e45887fd02ee22e2022cb690be62624175822f14b21a6434e869f0d4223a4491810f14021ac4427874f0ff622bc578804501d2022c0258163119e27e403085050fba063c1064063800e00c402780a314fa018c2d78a8d049a265c3448095019e1b22031c04f129a028c0038031078e018c027887b01da006c2d78a8d049a265c34480cf070607642e080950106016204ac3c7030a165c2e285c70bce276c0094083845e296434c892314f61bbc036c9c10fb9018e15382af03b2172412a8395064e0a4a018c04f0036017c53e803080bf0ff43de40318146013c076801b01f2013c003834900ba17cc02f85a9056e059402680630b0a08bc0188a5911022294427874f012a22ba031c7f70ffa1fec2278062809b0134051405f951a09344cb85b1154e) (q (ReplayFast.packedGroup 6 0x83625b806c840f12c40364205896601b20fec4af00d907ee2a3806c83eb126c24041eb88ea01b20f0c49b0691040e24d834680eb2424036403f807e0e3c1c98041007601d41ac873c80eb01dc040807f0206252401f839707260fb43a483fd00e9040e20280758e420034001800b02061c9403a803f071e0e4c020803b06b1040e01f8393072e031c1f4407588021cf201fc759001a000c00581f500ea1ca408186f703c21c8401f84ef0e7a07ec03f8077007600f44be8a18807f020403b803f007607aa0f0c00d0006002c00d86db0eb2078413482b7007107a603b80410076000c39c4103800601d439481f50eb201dc020803b020607a439e41038206081a0f4c4ef0e71040e3ac8b19041901d60f4800d00ea020403f8077008200f42018949122a0ff43a4407580fe01dc01d803d0e42040c03a8ad502e507a63ac8b1903ea1d541b6836b0eb202042a8820503fa1d4426c873d00fe116c0f4820787f61d220fec1e10ebe168c3ac808100fe01dc020803d0a6a06f40fe845b0e7a13943a683f50cba1d2436c844f0e2e06942fb8206841b01fc020803d0d2d081e46983a50eb908161b582050e7a07f603f8041007a116c1fd81fc840b02040fa836d0aa2010401f84b500da1d7c3aa81e10076000c01e82050e9a081c143872112860e2a103c1e1037a197436b86cd0dba1a343ac808100fe01dc001884911a60e943ae86a7031e0bfc12f4205808200ec192835a83eb154c3ac800d0006002c0fa875f0036080e39885ae83fb0fd43a441fb88021c920fac7590c3a07b62d7875883d3010401f803d1425079e0d78477160107863978003085227120efc18f13a5072e085868083871b444c141c1884e25b20d8c25312a506962e0893680db1f74036877d12a227040d281b080db01b4201889880db01b434486ef019e0704133412787920f7409341c1834a1f720dbc2f9054e278a0d8c26701861bba0d2c1ad033a1bba0cac28d120a176a0c8c1e5007106362728b4083171dd457a41278b220f2c0938312830b06f426184a281072ad40c285c50ad5001619b83e5000a020a0c1c5c3133105fe12980bb013505de1958323119905d61bc801300120044187831307c1056611881e081d703ac44541458a56146453540db85ba036c3088145052904ee087813b0ed5055e06783e5065605320a9c833021e1dac55f814d880e209209dc95b163a1eba08ecae516a1020e0138082823708c41148932821f043c3e789c112a2099c0d686f6821f02cc06186f713821f3a030c5cf0936093c17588f912a2097c130802b00c2060c568803d007601dc03f8a1880c3093c130825f0056254447c85cf0532046c1b58377083a165c03088e515a206bc0874107877e15ba080c3ff112903f61e3859704a20aea07dc01b114203de201878480a7042c02940f3857e0a2c10985f881d300ac05d86f7033a1f3a05cc8ed124619741a88a7b157206d419d82a708962852057c0bb143d028e00d8a690fc1020e07b810080eb00f4173406985522c0a032c24d177901865878a7680bf26fc0d081b3062101562e58b88809f0e8c03a853e8073013c5b280198146017c05187c7007207642dd829f0e4e1edc027806900c2020c3df859900aa1f0c08b89830e1e1c2435186450cda1b3c5678b090f0e05644f9815705fa0aac11986510c9a16c425480af0972034c203842d03320b8c58f87c1015a11b44a2812301fa121c00c838500c9015602a804e8107013c051894d06790186034804f01461f1c01c81d90b760a7c07c87ab0552020c3df808f00c21f0a047c61d036d020e01c81d901461eac154824700d2013c1f587c70b760a7c3d887b701721f0c0b282f70d321a6c0a988e90d1e1c143c3828b051a0434216843f0bbe09c42888509032900e6034803904aa097c34481988073028c027806902ee017c12785cf0e520bac07c83c70b2e020c01c808f067a024c074408f849e173c05d817f16c500e608f80cd011e00e2041c24f01062e42047c25d011d03c628c826a81d3173c1e3887b131e0f9449883910656111c22b80e9082a1f44486890701e60d0c16f80f1090103ce2e780f31595028e027806902ee03e407d81070386279c05180cf0176101c35d410793ce0f1c2d785b110f6136c0e5890681f7013c03480fb13ce0cd207dc0f913ce06442d840f38b2e0a6c25681f50a9d02be12c86f28147068c58f409d86821eea034c4030f7601a402740798a1a225a034c40313ce251a030c98302ca23d2027c04f00d2100c44e85c30bae1f140bb82eb01f220640d187ff01460184056881504c2164c12285951636094c04e83e303b22b6434c868f11d20bac07c811f00f20a742e18403113a10cc2b585e9023a02bc0f8828b0af203ec13940af8eb220f428182051176181c304854d046e169c044814d04e5027644e87a3075602bc1b3813b02ea01ec11b81a480c30b0403081770806227403487c501f203cc1e381a31032170c3ac8815031602740e0406182ee100c44e80690f8a20643ff85c30346028c0b282f70d321a6c474868f0cd606340ec8247137a22a451282c700c215e413980d3020e0704133410781d222a2030c5c3051a0a2c08381f1036207742f7820b0842018409141dd8a5a244a0e0c0cf01762c6c37d85970f7211fc52a41b188ae1c1a0c6c8190346) (ReplayFast.packedGroup 6 0x1f7c19987a9066a1f5c1b88765045e0cf42d8821b05d6166c03f80eb038e1f345828a330382053c38786a3130a0f5a030c06106710c8e4a6837080c31d9419987a9050606ec05185d7064e0bac31587df045e0cd43eb859b0fc2143420089cf0fa60764030826a8297289c306814b06450cf61fc87d886731f6c3b28b2712a22dcc06186c2866b0b1c3b240a38fc21f8c05187ac864f0c9c3f043338fc20ccc27787d308020b1c3eb43338b621f82198c7e1003606443f243278c3a18a43f2801b0f9d069e3e286891082069c0b8826685ef144c17b43258036039a0e1c4bb08da166428685bb0386121a01ec1ed053605d401e4323881e11620bbc17702050b461e581e884b7006c32040d98176033c0ba40d7919620e43f280d704b603ea06bc2c7080e1e12032c0d901ae0b4401a86ab00c90c564aa8a3f11c617b2189c19314d9096e4a880ff13821b6a103c16502be1e1412d87a683cf06bc00385290d0a17bc47181e707be27fc2a185b882b308740f582068097012c0ac430f8b2a094c00641ef89d225a207bc0f703de2282186c2a9048e191a0f7c6891082237448f86da81ef07bc07b40a78b9a104405342e5853e091c15482830cf60b92136c0ff04d9046e02b89350a62046a179c23108210a962d7889c84db25443924089811215b211cc24d0b2d085e1e382f281fb058407e41a98d42112c36384688057006c11780390fc9001e4fb81a9054a19a4003802b140a1eba015c9f70342085c1528669000e00ac39f8a05054900ae4fb81a10366172415280330cd2001c136802b0b8e17142eb876f10561ccc39285f112a201d44e387770472226c3fa8303850e2c5a10bc2a504da27dc2e385c50b16139410b8491002200ba10bc2a504da162c10b40318062141a08dc03102350bfe01888d685ef00c449942f580621a92178c0310cb10bb6018865085a300c431e4035806200d20e6c18103990a9615289f68057163c12f85c50b8e0cbc2c6802b05a210e41f382e7834202ec0ba42d18b8a171c0d789648057171c2e2858d0056002421c83e684db171c2e285270a52259211cc997047225aa039c58704da128a038c0bf10ba02fc20180c9016e270437e4031911201c44308031080221d2038c5b1006221d4176888d084e166c25c84eb09ca086c442887d05ce14342bc890b15f501be063800500fa2c7a026c28303a100c601882f110c100c601882c70ee500c6018888913ce1edc026806f10fa12fc1738abf110901be4a68888809b09ac444403191120bb4446836306c20d7c039807100de279c3db82f5009a0b444138031051222440498885045e06ac3ca80cd1612263c3f884350b4e086c12442f58b4a09aa168c889163222442cf826a80ab0f1c02a81eb05a10b9e176888d07460e7c1ce82e685e708c41f742ed91120bb45b2889085e30b1c203877285db222400d8a05104d092611883c7049205dc1f2400b8b46002a007c21b001d06562dd819481e71704079419181f206420d2c5a303490b9e286846d0ab905a615e816885c7033c1bf42558a0a092a007c23104aa003c00642e184622de2167c465059e0732106c52f04190b7620f807e85a3109419742c988f20aba163c951018e0984133859504a200bc1f2408785060b9202fc05f0176021a0c8c1d3032106260c48278842f0c94550417f8dd609aa09ec3c710da05fc1ae84070efe031c13340978606085c09e80970101049e1e385968007000c09340db8006036a07ec00301f905de0018176805f000c01741618006058215dc0030575021e0018086845b000c11642c38006277a15fc00316c5049600181248573000c2ea42b780062b4215ac003061d0abe00183148537000c1b942358006258a0f6c00306e907a600183128233000c08c417580060da2054c00305c1022600182348103000c044407f8c6616ba03cc1eb043a1252032c33f08e5010603c889a807f000c2148ad08077000c1b4837306ea0384001804100361b6c01c8315062600fc3808b710b86100c39280f906ea0c4403282ff085200ec00683a70dea0bcc11786c315be0052020c003007e1c041898315050a10a400d8b710db500fe00180f906260c4401f800d07fa1bd201fc00308061c942eb836906e60dd4584803d888e05d201dc00306d20dcc1ba818301c1003605483f28017000c2e082bd048e0c4c18a831111d2248c424854113a226f40da80d3041a1bd41fb852f08961802001c003001a002c01f80410dea00ec01e894307fa1bf203bc24705522572020c041007a245201fc003001a002c040807f00ee25240f6829b001a000c005875903d21bdc314803f00ee0f0c3ac80410076000c157873883d301dc3ac803f008200ec00680030016006c36d861d03d20f0c157c4e506710a6e20086ba80db126c193405f80be01b202ac05500d905a60b4806c82c305840364297909a01b2043c08700d9071e24d81c6852b2dec0364293889a01b2148ca3b00d90a0624d867284ff0b8c03641db83b601b2139c49b16d109c64cf806c84d729f4036425d8cf201b212cc29700d90956594806c84972a6c03642498a9601b211fca2b00d908e624d8520846f26fc036423392de01b20e4c1c900d908c61a1806c844f11f40364225893613c210ec4d100d9086e26c806c8423135c03641cd89360732107c49b0a9d)))) (q (q (ReplayFast.packedGroup 6 0xedc34786a30cda1b3c571830701ea045c10a82ad0162043c00fc29f02be28445c680ad0e3e048c00f863881630c1c27a84870b0e02c436f86e50cfe0bd417881f30e4604341474117845e0be40af810f971a1d8207ac3070a5e0c5c1c884f5090e111c2c384090826103c17a86150dbe0a9c0588213051503060c0840c8153101c434400181362b0c000403980721d8a000c18100a6029c019809b0f8e16ec14f861d0f861c9c3d884210f0e057c0008763024a031c2d88b8d0f7e045c0428b1f04c612e41ec859913061eac122825113861c0c15489a902d211c4237868f032a0a2c1158017039500063e387270f62029c01984210032011458f80ad019e02ec1ef83db0d9216c40bc80010f7e008605185cd031500060af85bb053e101c4c1827f0e1e070c4a2866d0042000408581208137060402980a7006618740c880c10152079418c877f0ec201ae14e815f0f0616ec4f387710ef6166428683fb03a201ac3bc8767054e0f1c04d40a993ce04940ed80c7171a040c161839100de111c22b890680a706040058153021e1dac2a9862b014e00cc02987af13ce0532053c24f143e173c4b982be80a7002c0a985530c56043c3b5818100a620bc05380a9080e209405c818d09ca02ec4b48479053502a600580a7028a092c06280a9153e2c7c223819f01b103160c680bb045902a6087876b104a040c1ff882d061e04ac0a740a78792051441140538302014c2ca83db04c5014e005883702a614342dd84210b32176438188ed0992154c315810f0ed6208439a8181081a1e3c150815b080e209402980b9082602a405389c307ca11ac236890d04360314128825306a608d2053c7e90ed602ec1fe829b105a094411f80a7067629e2054c2a10a1a13242cc85bb0bb21c243678ae30e1e19b41268b1f0b2e09ac05682bf08d606244a28123090e02a40c983850c9d014e087876b106e054c3c782a1080e20940ad850d099216642dd84210bb21c243678ae30e1e19b439a83d5088e00341bd8b1f04d602b423689450242121c0c98052801b1fa4087876b106e054c28685bb084216642ec870b0d621c3c336870311da132441087350f1e111c150815b080e0dec1c8882507ca02b405d83fd02420544416810d023608c400640e387aa05a41e583e5066e0e442238377082610542cb81b108d607d417980f5028e29040198185030e06640cd877b0ec2038c3b3419b82c6024a0ccc78302c620020c3c29f053a0ea2049c01b0f56200440187f9162a024c3fe41858f1e054c41b87af105e0a84264850d138506060ce81ad001605620bac10f0ed5058e0b28285061a1e6c45580e31145056616386890dfa00ec37b400b88420bac4e085af0c3e0564163868902c606b40d78199164205d40f687310dc21b6c14d86fd0b3214342da84470bb22c244078b390e0600cc143800a82c71a241ea8267069e058a0acc9c1088a298c564815882d305d414d844682c7033c01e415982ea0a6c220414f878e239a09fc15915ba092a099c23b005504be36b87050dba1a8c21680dd13e227342ef838902660ac417b412d8d321a6c4748705025d04762ef88f3010d019623684c3037a169c34386d70cee015c0df804b062614bc032811c81d72354015409b849a178c36a809a818b165c0c3820480c3066c03040b9865623c2058c487161a11b41904097812e0c0202fc3c700bd028e12b88be80c311e40f7405f846208cc0c0890680571f8403080f901461f8c0dd83270fbe03ac30f87cf10ba0cc43eb87a900561e2406287db162a2a72015c06103761f84075861f0f9e0cc43d480f910ba1f5c19387df0172011401587cb01461f8c151842d039e06ac34c869b11da1c142ef84070a0a14343e987db00ba02c419d805f08d60612075c7e101721f2c03080eb050e058c3d440eb81461f9405c87cb0fc60184075878914c604b421084270fae0d3c066880f0332263c3e68a990fb104b6075878900c204b4592825113ca04fa096c0a30fc61f840dd832701d604b43ed85990fca16d43ef850d0bb21c0c476878901721f2c030881f01921ea4130817d0b26093c20387cd0fa6086c0b4412d8f122c9c5b9812c81d7028c3f181a1029e166407541a180c21f840dd83270fca02e43e587df0e0623b420387d313ce09ac4a687a902fa1f6a0a7c0a30fc610b40dd83270fca16d43ef8061144617640ec850d049e065c3ed82610342053c09f41818292116a05cc06101f2217c05c80a30fc6093412f899713ca053c3c4818105460a8416587ce817302e4075c7db018b01843f0840701d502e605c87cf00c20cc43d4828903760c9c3ef82c501f221743eb816501461f8c2cc850d167a2c242168788817302e43eb8b090fc206ec30f87e501461f8c0308789085a25dc3f081bb064e1f7c05187e30b62279c13584b909ca1ea429a87db103a03140ea85ac8173028c3f181bb0fc2187c3f285b5064e1f7c2cd842707f217743ec8703038e1f4c4a6826b01721f6a0e3c40500c1053e34480cf0d85028e2eb80a30375018619a87d70fc2018419187da81d725343e940618376028c3f080610f9e187c3f285b50eca0cd43eb84270b360c9c3ef83330f52143420084c90bb21f4c38187090e1623b436786b104d614d432e86a703aa157a030c7650fc201843e581bb0146175c19382eb0c56) (q (ReplayFast.packedGroup 6 0x16ba007c00f0bae015402385ae8197166411780ca80ab0bac02a816103b1015607880550153165415d406f80761bf202ac0f103e601540638125131e07fc0ee806e80ab03c400781f500aa00d416882ba80ab01540f580a881e307d40078251029e089c0ff80a900ab01543b3877b0b32024e0e8808f83ca216202ac5d7008a006402a808f012502a603c821d01e20cbc094890c812706442eb8045003216ec151811f0126073c16c8258811f10b4151811f0bae009c0b140558bae011400c85bb0546047c04783c7131e0fb41708055039e07442cc80a883eb003c2eb81f504a2053c0cd878b03fe1d840b2804500322cdc0d081d904021e6c04783c707da1e841708055162a02a2100c29f061907fe063826283eb07d415d41f9819e07de01a826683eb16540e3c58d05a20afc0e341f3857616542c682d1057e220a007c3d5058e07cc007829d03ea1e0c3d280cd03ee0ff412041f783e6003c14e81f5058e1e0c023825d141507d61ea8617125220a40c18185141107ce0ec81ed85d605860d181a102b1003e1638b650f06064416388010f8e1e0c14381d30b5e185c02388010f0605840b2830d11560f1c0078a0a83c71c14366859908da14345c581e283cf22ac1ff8870839f1d9c3c587fd0ff2260c47981ce83c7091c2dd82a10cae17841e286e883bb00d41684033806609d208bc5c5022d076e07a826104ce094c10440e781ce03ea0eacb330ded072e1968766837f06fc16881c7806a098a0dfc595029e098a0ddc29f12f106d60a7802e824703ec415402b824600aa033c06700550016002802a8017002c0154089811200aa0d8c207005506be28b802a835b09b401541ab862a00aa0bdc17b005506a60f3802a81ff03fc01541a385c600aa0d0c9730055000e001802a82cf059c01540ab815600aa0cfc1dd0055044e089802a81df03bc01540f181e200aa04ac095005506764ff802a833710bc01541958d0600aa0c6c1f90055062e3a0802a831308f40154187840200aa0c2c51b0055060628c802a82e707fc015416991ee00aa0a8c20b0055053e0ce802a829b068c015414b951600aa00ac89b08061dfc00a802a80e727445a880d314b601ca00ac95101fe270400a408d811a00aa09ec223041d016646080591066028c0c8877f13ce052c44d813d0b62139c06382c300dd052e4f3814a80b301643bf884106120d020a5c40110d9016602c80f90295016605388410d1201641ae8266827b279c09e414b88061dfa0a3c93f005505162de8afe827f14c432d413585522652096c24f026a01b414c412b8bda2d3422141238a5a189c11d836f135504864748923109217e40da820c8237185c312878500361daa08cc8190055045e51f802a821f148c0154105877a00aa033caa305be019a07ac9c1005501d62658599045e0ed428689ec80031dac000877f09be006c17787848003000418c876280031dac117807500021dda03ac2a302be0bf434d8705005610b42ef85050d7e166c31882b3080207642c08771035e2e442728a35093100063b582a302be08bc17e869b0e0a00ac21685df0a0a1a84363869f0d621a74500801b0f0a175c03a80f50ee2000421e40f586960fec1da84cd17061de4234852f0896241c081813e80eb16ac27284e700ea1dc43b1810307f60ed4117877905fa06a448340dd96a600aa062c2a3085a04b406e40c184be03a413040b1902a0762053cabd1135028e462801b02a5026e45b801b105d0216294802a80a7004c0048011062101360d7802a809714ac0154047800200aa01ec4030ef500de11382ae806b06b40154033837a13241438313009616642868ae3006a08a429b855e806323b402b852f037a197421b803107fa22b2018c6170296060a010cac100550076524802a800b0b8c057803d03ee046422383970732082a000c05300360604210861d014e00cc04d8001018200140b28289003a20243a988530f420a7c2dd8021169616642ee81d10e1e1ff4351866d0cfa093458f89f1159e2ba435a80ad00b20a9c17681210b6205e413c810b097206d418986348043029c0198421004e1ff458f83df07b6008402c4027853e0aa45c9812d0d36092c3828a38803b00742038871129a059421087a5053a246420388710d3e1ac434e8a010d3619ac42d875b045e0a2407c88b509922bc40138b1f04d602b406780bb02a2048401e810d021605e449a86370061009e3d2829d1002066403b8026803b08bc144816501f2108414f85bb162a15ec34d869d0cd61c1450085df0bba101c28285110a120864062884b0e961e7400e87f903360b94013c3c704360b841798248803b2c7c2d880ad019e02ec25c8123024200f4086810b02f20bfc00e804703c5001606080010302014c05380330c3a002c2108005024a00dc3c1877f004e1d9c58f86d507b6028c0cf8b0e804f0aa4172825502390016019861d003600143bf8b4b10121e840638599163e01343fe4005845e00cc00287830f4a031c042815f171a2c7c13183911002163c128844705062e4c03b8169081e1a7c13580270d6221c41858105134205cc29788d90c29001611780b10ef61e740638b8d163e098c1c883d90ff2111c14182a905ca2e4c20781ab04d61a6400288e9133502c62dd829f045e006c210850d099216644c189ed13aa1c0c3878709075e) (ReplayFast.packedGroup 6 0x52c03c8593000a2194081830f0201009e000800b005e00640648799006a09a4241802705d6187c314825f014e1ccc45080410b2a2e0421685b50bb21c0c20383fd10ca05fc44a402f84d2002c0008253016e100c3cc814b112e009c175861f0c52097c0538733114201040a68b81085a16d42ec87bb0e0623b4203817d04d62192013c15b01f220ac091892d0036064430e803910c6005421682a30195007e0a986290029006607c800b0002034407a807115cd002e000800b05d60d0459b881504ce09840ec803504a61b24214872500321bf42d7861f0e62076c2008303003d00660058b3704ce00d4593826104a61b8414d858f031e20540ec80010032189409585eb02da061c18240198e4a0bac38085bb04060046213859d0802143435d85d904d61c2436786948017002c0088b27166e254407f86e08023002c0008b27001f00f444b400b80160004007809d0036000445082a50c3a0054117848310c601045c089970fea0a0c008400f801e00644cb8b3712a203fc37c40198806010a007c00b0806003c1a0876312a206e2007c59d166e003c213801912a203fc40a81d90a2a100400fc26b0d75006600782830b3a003420180010e3e1db400c80150c3a009c0ec824f0b9e007c06d876103120a8c0978a7f0c3a13ac1df829101ca15ba013c61d084e167428a8296803f00340008019002a18742018b37049e173c50f8a9101b601bc03d81890222019c14c809902e615c42758a7e8033003c141859d045e1434008c9cf0161003e141800d0806003c3c1825b0236060c5ab80ef0bd61dfc2828185045e1324514826f081e1d843068b1302be14bc5ac82fa801f2cdc4a880ff16ca1c02006c01b0002039a005cb3704ce00d40ea400589ca2762000c00b0002003c00880cf017603341ed8b1902a605d4410873501d2006437b878f151a00140238837108204ec3f481d90b561ebc25c8407104a09744f08281105e078c00685cd00c900460058b190022007c0df83e4803f000459b825303ee1bda00cc00b0002007a008c99706822cdc007800b00022c640ba87af02761fa400c801104c9007e30b8929030a211200cc00100162c6439a882102ea054c1ec83170842063c026802f00fa20bc129834b0992018c023883704ba166428684490d9e1b3438480650b661762007c00b0002003c58c80c0801f165412882ba8017002c07a81f902b1002e502800f029e045400c800b05750066000815d02a5003e0cb8959001e002c054825e801f25640008175001e00462ca825302ae1bda007c263019e02ec15c40018002006c018880301ee1f2416387850512003c46582eb0022053c0cd87a7085a06840ec81d1004e166404d40118036000400782c7002200c400c801f01ee1f243c2828905d60aec21a84130b2e0afc59f8265033a01f419580e28033006c3c2825104a61b6c05c8018803f000400d80311006007c0ec81a3006e02bc0d086da806f068c01880110002006c07b87c9058e1e14144800f05d601340a7803b057602ec08980e28063006c00082c70f0a2a3407a8689006a00ea00fc01b0002003c465829f01ee1f241638785051206c41758201026a22b4574869911d201a402f8019880e21ca008c001003603dc3e482c70f0a0a2400788cb03620f1c0928115115a076454682011005003e000801b0bae06ac06b8873086e003c00880bb0db600641e483db02cd0066000801b05d606a404d85d70356035c439800f002202ec36d814f151a200c128843701ee1f2431180a3045e0b1c08d82890362165c113807703b2065409682a7123617fc17d83f100621a62008c01b00020bac2eb81ab01ae21cc00780f70f92188c051822f058e046c14481b1132e016c59b880305a200ec0f982530872238c1328295031e01dc09b81d91402062c34e8aae801f033c01a83ac800300041288253058e000e0fc806e8003018c2d780470002031c0ff8903036a0fa2000c5af00c6279401b804503b2187417580030322079402c87830ec20004035400380c616bc023861d006e049c0078003078e0062001c037008a07640318011157616bc30e800f05d603c42c68115163e033c00182bf07ba05e400f816507fa22ac45388a30f7a2d5402e80ca803f09cc3c187610eda1dec3bf876300aa16ec2cc822f0a1a260c0e189ed0e1e0df41db866d003d045601a814f05a103c601b812700c616bc023861d001e00662cb85cb0031017621682430f0e2c543d0405590161e0a00cc1d70b620f841978224802300dc02280630b5e011c0078019002101162e781250b2d006609383c7131e0fb42cb8b790b9605da008c055007216bc30e8063001e078400c805d00aa00e40ec82eb01e20114008842d009a009c11080008023004408a80f0824b068c0d082d0802304940ec40098022002403741278b9a2432031c5c30c2e24a40c18b5708660614031412580aa00e40228125008a2e4c3fb83fd0ecd049634c869b11d21c1403487f910022d6c2cc8a20806f00dc2d740f183ce1e0a02ac2eb10b2072a022c79308161d8201bc58b0c2e011c01b80f5057d00660ec80190f4a0a740cc401983b216ec08a81cf00320b943bf4019833216ec022801902c6073a01bc59107c5003e175800f006e00d40a78158806f09340ff8b1f019e02ec01b806f03920a4c13c81270c0a))) (q (ReplayFast.packedGroup 6 0x40d38ab2803f01a4099801e80a71c14366859901d900de001808f006e12fc02940058002231c21b800300ce0254002807880f7103c03d405380d604cc029409786ee01fa00fc301060a007c0314095800202aa049c0010ffd010e02f82e8804f0a9c038809f1379000e017804b0126010c0018026812700f4043c40300f3012c021405380d208440438b3b00a500fe037803e80a701ac031805300f10076270801c8007100c01e80f904a2094c001408f800222ca03cc06b00d201e2041c0fd05e60052040c4030079018e03b80750101014e2c5806500c6014c0fe40118c4e004200ac0150106085a043c211020d01f622580d304e1016e1e38015042e0b840a4805b00f9020e0a4807c80f7009409e807a80ff047c223401f82de007a03ec5f308b50096306802480f7184401240798c1e009203bc2d7004901d616a802480e7115c0124071859a0092037c2d3004901ae0fd802480d3188401240678c360092032c5cd0049018e2e5802480bf173c012405d8b4e01ca02cc28301890156000809480a3000405e404f80020f42025c0010071011e000886e808b10c405a400980960604004404380021e02020c00110ad00fe12688fd012e09ea01ec001113900ee2ca81be807303d45d1826101fe2c6a009c62700250076194801c806f000443784cb116500c62c885c1024100be00088348037000400d8834805b033400f402b878e292a014c0010f89009e13080f5002d004e0bd8012804b0004464401f80021e8a00cc1b305cd005e06380bb019e00ec36a4015878e08ca009c10f0bd60044152825b0b8a000441a802b091d00460008082801f033c0d7859303390036109804e8013004c004400b809a021424b400588060a92000c5af00160004002800d002203ec00b8015001e09341dd825f152a046401a86f7080e0284412827b04fa087c0e6826a802b005c0068001002203ec002800b0c5203d400a80190fea1ccc450881b049a2a342da8799029600d4216804117021c942ec80a10e0609ec333840712460a9c0ec8865152609aa00cc403002f00340008011000a1d9c3bb811b00321e0c3c2824d084e166c0a585b50ef6143420085d90ee2133c1354011801a001400580ad0002187c30b861d002a003c08c8017003e1ddc3c1807102d62a543b0801103b2065c2e782db006a0ee401f401182be1d8c117859b0eda1c7c0e0870f0e161a8c33686b105f2050420082ad021a1dc44a6826b0ef609cc008401f8002100c0b2889f0f76206c1448799085a0a8c20380cb10ca253444b40178002299c0ba400f8fea100c3b3400d800a002c0618429001a074c1e9400d81f200343128617064a05d2006c00b018602cc01380050016030c21480b3017e03e40568001001a05d4192861d002a003c3fa872d0fd61e2c37c87ab0b36057c151814f045e065c0ec81c10e1e1c2c351866d0d620be40a084010b620ab408687ef0972253413587f90023143449a400f801602cc06180010022003c4a682dd13d10046392831100fe0142007c001170203e40b5800b017e053c0cb81d9001e225c3df879d03820fe4117815f0e1e228c35181b6801f053c0cb81d90b7603e40b5800b017e02b4000850d13061c3c38586a30cda1ac4007874310861e643dd815f085a050411784c900ea0be4098810d13da157c43282ab027e09aa007c14f032e07642dd80f902d6260c38586b10e121b3c360870f0cda14340bc800b017e02b421385b109720c1c18e88cf002209ac0e1831f002e08bc393800f0f0d005e0a7819703b216ec07c816b13061c24360800b015a1b3c21383f90b6212e418e850d060e1c3c35180bf13da005c391874702be06da00bc0f902d6053c0cb81d903860c7c2dd89830e161ac4286800b015a0fe42d884b9119e109c387866d0d4605e405f846705f218e415389e30f3500462008427001602fc05680df0e761e4c13b800f82be18e2006c0050016030c21480b300020bac30f825f0296007c07a8139031e00440d6400580160004002801703b200840cb80f5031e00d456a800d02ea187c3148625002a003c09c8951035a1c04008c6e10b6a0042007c7770f0a1e0c3bd86fd00aa166c2da850d080202942ec87710e0605fc541400d8016001400b81d901ea2b540cb8035004203741278001001a185c30e85cf002a0adc05983b90f061d8c00780550ec20a9c151850d0239005e002800b000200940ba800d0c2e005c3bb878300e2166c0498760802f000400b800b016600a407a87248053002c05980bf000a00940ba800d0c2e000430e80150552005c014859b0376070438786a3010e03d43648401028500a600580b3004f03d43804025802e001400580010c3e18a431280f5002a2b5401281ad02722544380831103d21bb431883f90e061bd44918a530349009600580f515aa000437e87770f0a1e0c3b08253014a16d4150863104be052c1fc8703031e1dec3bc831b02fe1dc200bc247000a09a40058001002e00b401a80c9018600a43b087770e3e1db408d87830b3616ec15086310e061c3c384868f12461a8c36780190aa6009c0ba861f0f0a257c15e8025135e03cc1468a93028a1d8c0f8810b00f209ac3408b6702a21dec2828ae2804f03ec0478b9280331dfc00f861d01f50016201800b005e006401a802d01f209a40008027112e) (q (ReplayFast.packedGroup 5 0x6600a83c7006200ac05c80bb000608e4209807f01b20e5c00c8032805b29d40168015078e00c401580b90176000c0b88b1b07a200cc1cb807f0826165a01bc14d006d00461f38791038d001600080050021008e075834101ea094c01182b48017010401e800b0082001c34485ef056a0f7c59b400580020012001c2c90005007600e800280130024001400f801e000a015c02b0005002e005800280830214001403f809a000a01ec1af000500860108002807701840014007800e000a01bc1ef0005006600c800280672bd40014031838a000a011c023000500960a38002803f126400140158652000a006c4e90005001603c8003009a08dc0aa40038082021c01e801f010e00f4001801b010e000403c81a70ffe0a1c0068015118e001458b805503b1005603c80010006069c143802d011e166400a81d9009226e45114015800201e40aa800300360004016842d011e069c0de85ad118204cc03c83fd010e28942da8599097e11b400a86cb0e061764282808d02e2287c0ef83e4802b0d2c001801b000200b4216808f034e06f42d688c1026601e43ab83fd1152021c51285d7097e168c14388e911da035453c833f0d5200540bc808d0c6a14140c9831300a619da00ac8ed11d2093c0478001034e12fc03c8287005a07cc0b883e5072201fc2078a41054e0172006c0010ffe01e400688c70582000c00080790096016c0aa400d8006168c03c8001034e0a1c016808f0b320ff4454801503b2288c381800d02a90056000807907fa22a40aa80030106174c00a401f8002265c07a8170802322740258a72801b08c449188e9057a06942a0803100f9001646080111139000e0018001000a1ffc4cb806f049a09ec050804f1519001603c800108062274002802504d203e4203886f07fa22a451282e0800b00040478003000a01e404a800d005a100c44e8857003e076402f812500e2010c127806d0b2d007e1438599048e007c511402d80f200045598027805a00961338689009d007e0de85a70e061c3c384870b11d219f436786b1006500360018001118201a4099808f000a01e404a8037003e021c44e830102b610b400088c100d200fc049828702661d5c2cc85d7054e01c403b806300ea076404582a10b76011401d800d00d6015c28280510bc20194381802511d201cc01388a880af0414044809102d2025c1f1400d848e2744343868b0d2219bc145828d00ae13ec084800c808b022c000875710ae02b40b8817904a2053c0c6804500d604140708065079208fa022c2470b760a841438599037a2744343868b0cd61c143218045062618e200fc0011182007c001409580f2) (ReplayFast.packedGroup 3 0x12c03c80810002009c0018005080e0ff443780191151001600280070052004c03c80810002009c00188c70ffe07b45168058800f01e4040800102aa001c001803f0026003c00e8015006e00ec006862f0b16005c008800b0011003600a800d003d004e003802e801f006c003c007080e01e2003c047000200e4003400b800a0ddc03d4007800a00ac00380130f02002c03385eb0bda045c03d819e8017002c08c8a8d01ea00d41e882c1000a0b3c43f400b8ffe001401580131182008c01087c506060762001c04100161a240078002804700fc546800d00460092015c001009600b445483fd0f01))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478430 : (runProg 6 (evenMask 217) (s2478430,get4 s2478430 0) p2478430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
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
  intro h22 h44 h48 h60 h64 h90 h92 h94 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478430 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4048,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1115,(R u48 (R u44 Z2234 44) 48),Z3237⟩,⟨⟨(R u71 Z328 71),Z4122,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1393 u123 123),Z2537,Z3524⟩,⟨(R (R Z596 u92 92) u108 108),(R (R Z1654 u92 92) u94 94),(R u101 Z2745 101),Z3868⟩,⟨(R u65 Z840 65),(R u37 Z1910 37),(R u57 Z2924 57),(R Z3957 u60 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4065,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1174 71),Z2329,Z3299⟩,⟨⟨(R u65 Z415 65),Z4139,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1510,Z2616,Z3618⟩,⟨Z675,Z1734,Z2793,Z3896⟩,⟨(R u90 Z899 90),(R u37 (R u7 Z1973 7) 37),(R u57 Z3011 57),Z3976⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4084,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1232,(R Z2376 u112 112),Z3333⟩,⟨⟨Z479,(R Z4162 u60 60),Z479,Z479⟩,Z1569,Z2653,Z3710⟩,⟨(R u71 Z742 71),Z1791,Z2830,Z3920⟩,⟨Z938,(R Z2059 u112 112),(R u57 Z3118 57),Z3994⟩⟩,⟨⟨⟨Z247,Z4103,Z247,Z247⟩,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R u48 Z2444 48),Z3427⟩,⟨Z520,Z1597,Z2685,Z3823⟩,⟨Z775,(R u37 Z1879 37),(R Z2884 u64 64),Z3939⟩,⟨Z995,(R (R Z2164 u108 108) u122 122),Z3183,(R (R Z4014 u22 22) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4052,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1126 u94 94),Z2276,Z3246⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4126 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1411,Z2563,Z3575⟩,⟨Z602,(R u37 (R u1 Z1672 1) 37),Z2755,Z3876⟩,⟨(R u65 Z853 65),Z1931,(R u57 Z2929 57),(R Z3961 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4069,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1189,(R u48 Z2342 48),Z3308⟩,⟨⟨(R u65 Z427 65),(R Z4144 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1554,Z2624,Z3644⟩,⟨(R Z701 u94 94),Z1752,Z2797,Z3900⟩,⟨(R u90 Z905 90),(R u101 (R u71 Z1999 71) 101),(R u57 Z3015 57),(R Z3980 u22 22)⟩⟩,⟨⟨⟨Z157,Z4088,Z157,Z157⟩,(R u57 Z1250 57),(R Z2381 u112 112),Z3357⟩,⟨⟨(R u90 Z483 90),(R Z4166 u60 60),(R u90 Z483 90),(R u90 Z483 90)⟩,Z1577,Z2660,Z3763⟩,⟨(R u71 Z749 71),Z1817,Z2841,Z3924⟩,⟨Z958,(R u121 Z2096 121),(R u121 Z3138 121),Z3998⟩⟩,⟨⟨⟨Z290,Z4108,Z290,Z290⟩,Z1341,(R (R u48 Z2459 48) u64 64),Z3439⟩,⟨Z526,Z1604,Z2689,Z3827⟩,⟨Z785,(R u101 Z1890 101),Z2907,Z3944⟩,⟨Z1019,(R (R Z2169 u108 108) u122 122),Z3198,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1141 7),(R u101 Z2307 101),(R Z3260 u123 123)⟩,⟨⟨(R u71 Z364 71),Z4130,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1494 u94 94),(R Z2588 u122 122),Z3591⟩,⟨Z631,(R u101 (R u65 Z1698 65) 101),Z2767,Z3880⟩,⟨Z868,(R u101 Z1936 101),(R u121 Z2942 121),Z3967⟩⟩,⟨⟨⟨Z87,Z4074,Z87,Z87⟩,Z1201,Z2349,Z3317⟩,⟨⟨Z467,Z4154,Z467,Z467⟩,Z1558,(R Z2642 u123 123),Z3656⟩,⟨(R u7 Z719 7),Z1756,Z2807,Z3907⟩,⟨Z909,(R u48 Z2026 48),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z3985⟩⟩,⟨⟨⟨Z163,Z4094,Z163,Z163⟩,(R u121 (R u90 Z1270 90) 121),(R u48 Z2392 48),Z3384⟩,⟨Z488,Z1585,Z2675,Z3780⟩,⟨Z759,Z1847,Z2856,Z3930⟩,⟨Z969,(R u121 Z2109 121),(R u121 Z3149 121),(R Z4004 u22 22)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4112,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1363,(R u57 Z2497 57),Z3495⟩,⟨Z540,Z1623,Z2696,Z3832⟩,⟨(R Z807 u112 112),(R u101 Z1896 101),Z2911,Z3948⟩,⟨Z1023,(R (R Z2219 u108 108) u123 123),(R (R Z3210 u94 94) u122 122),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4061,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1163 71),(R u101 Z2316 101),Z3292⟩,⟨⟨(R u71 Z369 71),Z4135,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1498 u94 94),(R Z2593 u122 122),Z3614⟩,⟨Z644,Z1724,Z2786,Z3884⟩,⟨(R u90 Z892 90),(R u101 Z1940 101),(R u57 Z2951 57),Z3971⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4078,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1221,Z2372,Z3322⟩,⟨⟨Z473,Z4158,Z473,Z473⟩,Z1563,Z2647,Z3670⟩,⟨Z728,Z1763,Z2815,Z3914⟩,⟨Z922,Z2034,(R u57 Z3111 57),Z3989⟩⟩,⟨⟨⟨Z184,(R Z4098 u60 60),Z184,Z184⟩,(R u121 Z1277 121),(R Z2430 u112 112),Z3390⟩,⟨Z503,Z1590,Z2681,Z3787⟩,⟨Z770,(R Z1866 u108 108),Z2869,(R Z3934 u60 60)⟩,⟨Z981,Z2148,(R Z3179 u64 64),(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4116,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1389 u92 92) u123 123),(R u121 Z2523 121),Z3510⟩,⟨Z546,(R Z1630 u64 64),(R u37 Z2712 37),Z3841⟩,⟨Z811,(R u101 (R Z1904 u69 69) 101),(R u57 Z2919 57),Z3952⟩,⟨Z1056,(R u48 (R u44 Z2224 44) 48),(R Z3233 u64 64),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4049,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1123 u94 94),(R u48 (R u44 Z2236 44) 48),Z3240⟩,⟨⟨(R u71 Z330 71),Z4123,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1399,Z2541,Z3525⟩,⟨(R (R Z597 u92 92) u108 108),(R (R Z1655 u92 92) u94 94),Z2748,Z3873⟩,⟨(R u65 Z843 65),(R u37 Z1911 37),(R u57 Z2925 57),Z3958⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4066,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1175 71),(R u48 Z2332 48),Z3301⟩,⟨⟨(R u65 Z418 65),Z4141,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1516,Z2618,Z3619⟩,⟨Z678,Z1749,Z2794,Z3897⟩,⟨(R u90 Z901 90),(R u37 (R u7 Z1974 7) 37),(R u57 Z3012 57),(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z141,Z4085,Z141,Z141⟩,Z1233,(R Z2377 u112 112),Z3335⟩,⟨⟨(R u90 Z480 90),Z4163,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1571,Z2654,Z3756⟩,⟨(R u71 Z745 71),Z1799,Z2832,Z3921⟩,⟨Z945,(R Z2061 u112 112),(R u121 Z3132 121),Z3995⟩⟩,⟨⟨⟨Z262,Z4104,Z262,Z262⟩,(R (R (R u90 Z1338 90) u92 92) u122 122),(R u48 (R u44 Z2446 44) 48),Z3430⟩,⟨Z522,Z1598,Z2686,Z3824⟩,⟨(R u48 Z776 48),(R u37 Z1880 37),(R Z2885 u64 64),Z3940⟩,⟨Z996,(R (R Z2166 u108 108) u122 122),(R Z3184 u64 64),(R Z4015 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4053,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1127 u94 94),(R u37 Z2278 37),Z3247⟩,⟨⟨Z334,(R Z4127 u60 60),Z334,Z334⟩,Z1469,Z2565,Z3577⟩,⟨Z605,(R u37 (R u1 Z1677 1) 37),Z2758,Z3877⟩,⟨(R u65 Z856 65),(R u101 Z1932 101),(R u121 Z2939 121),Z3963⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4070,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1191,(R u48 Z2343 48),(R Z3314 u112 112)⟩,⟨⟨Z436,Z4145,Z436,Z436⟩,Z1555,Z2630,Z3645⟩,⟨(R Z703 u94 94),Z1753,Z2798,(R Z3902 u22 22)⟩,⟨Z906,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3982⟩⟩,⟨⟨⟨Z158,Z4091,Z158,Z158⟩,(R u57 Z1251 57),Z2382,Z3359⟩,⟨⟨Z484,Z4167,Z484,Z484⟩,Z1580,Z2663,Z3775⟩,⟨(R u71 Z751 71),Z1818,Z2843,Z3927⟩,⟨Z964,(R u121 Z2100 121),(R u121 Z3142 121),(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z293,Z4109,Z293,Z293⟩,Z1349,Z2488,Z3452⟩,⟨Z529,Z1606,Z2690,Z3828⟩,⟨Z795,(R u101 Z1891 101),Z2908,Z3945⟩,⟨(R Z1020 u92 92),Z2170,(R (R Z3206 u94 94) u122 122),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4057,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1145 7),(R u101 Z2310 101),(R Z3262 u123 123)⟩,⟨⟨(R u71 Z365 71),Z4131,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1495 u94 94),(R Z2589 u122 122),Z3599⟩,⟨Z632,(R u101 (R u65 Z1703 65) 101),Z2770,Z3881⟩,⟨Z880,(R u101 Z1937 101),(R u121 Z2943 121),Z3968⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4075,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1202,Z2361,Z3318⟩,⟨⟨(R u90 Z469 90),(R Z4155 u60 60),(R u90 Z469 90),(R u90 Z469 90)⟩,Z1559,(R Z2644 u123 123),Z3661⟩,⟨(R u7 Z722 7),Z1758,Z2808,Z3908⟩,⟨(R u90 Z910 90),Z2027,Z3105,Z3986⟩⟩,⟨⟨⟨Z164,Z4095,Z164,Z164⟩,(R u121 (R u90 Z1271 90) 121),Z2394,Z3385⟩,⟨Z493,Z1586,Z2676,Z3783⟩,⟨Z761,Z1848,Z2859,Z3931⟩,⟨Z970,Z2112,(R u121 Z3150 121),(R Z4005 u22 22)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4113,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1364,(R u57 Z2503 57),Z3501⟩,⟨Z541,Z1627,Z2700,Z3833⟩,⟨(R Z808 u112 112),(R u101 Z1898 101),(R u57 Z2914 57),Z3949⟩,⟨(R (R Z1046 u5 5) u22 22),(R (R Z2220 u108 108) u123 123),Z3211,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4062 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1169 71),(R u101 Z2317 101),Z3294⟩,⟨⟨(R u71 Z370 71),Z4136,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1499,Z2594,Z3615⟩,⟨(R Z647 u69 69),Z1726,Z2788,Z3885⟩,⟨Z894,Z1957,(R u57 Z2952 57),Z3972⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4079,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1223,Z2373,Z3323⟩,⟨⟨(R u90 Z476 90),(R Z4159 u60 60),(R u90 Z476 90),(R u90 Z476 90)⟩,Z1564,Z2648,Z3675⟩,⟨(R u71 Z733 71),Z1765,Z2817,Z3915⟩,⟨Z924,Z2049,(R u57 Z3112 57),Z3990⟩⟩,⟨⟨⟨Z187,Z4099,Z187,Z187⟩,(R u121 Z1279 121),(R Z2432 u112 112),Z3395⟩,⟨Z505,Z1592,Z2682,Z3789⟩,⟨(R u48 Z771 48),(R Z1868 u108 108),Z2875,Z3935⟩,⟨Z982,Z2150,(R Z3180 u64 64),(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4117,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1390 u92 92) u123 123),(R u121 Z2525 121),Z3512⟩,⟨(R u44 Z550 44),(R Z1631 u64 64),(R u37 Z2716 37),Z3854⟩,⟨(R u1 Z814 1),Z1905,(R u57 Z2920 57),Z3954⟩,⟨Z1058,(R u48 (R u44 Z2228 44) 48),(R Z3234 u64 64),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4050,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1124 u94 94),(R u44 Z2238 44),Z3241⟩,⟨⟨(R u71 Z331 71),Z4124,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1400,Z2560,Z3572⟩,⟨(R (R Z598 u92 92) u108 108),(R (R Z1658 u92 92) u94 94),Z2753,Z3874⟩,⟨(R u65 Z847 65),(R u37 Z1912 37),(R u57 Z2926 57),Z3959⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4067,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1182,Z2339,Z3303⟩,⟨⟨(R u65 Z422 65),Z4142,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1525 u22 22) u26 26),Z2619,Z3620⟩,⟨Z685,Z1750,Z2795,Z3898⟩,⟨Z902,(R u101 (R u71 Z1988 71) 101),(R u57 Z3013 57),Z3978⟩⟩,⟨⟨⟨Z153,Z4086,Z153,Z153⟩,Z1235,(R Z2378 u112 112),Z3339⟩,⟨⟨Z481,Z4164,Z481,Z481⟩,Z1572,Z2657,Z3758⟩,⟨(R u71 Z746 71),Z1813,Z2833,Z3922⟩,⟨Z948,Z2064,(R u121 Z3136 121),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z4105,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R (R (R u90 Z1339 90) u94 94) u122 122),(R u48 Z2450 48),Z3432⟩,⟨Z523,Z1600,Z2687,Z3825⟩,⟨(R u48 Z777 48),(R u37 (R Z1888 u5 5) 37),Z2887,(R Z3941 u22 22)⟩,⟨Z1000,(R (R Z2167 u108 108) u122 122),Z3186,(R Z4016 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4054,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1128 u94 94),(R u37 Z2291 37),(R Z3258 u123 123)⟩,⟨⟨Z360,Z4128,Z360,Z360⟩,Z1470,Z2567,Z3579⟩,⟨Z609,(R u37 (R u1 Z1678 1) 37),Z2764,Z3878⟩,⟨Z859,(R u101 Z1933 101),(R u121 Z2940 121),Z3964⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4071,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1199,(R u48 Z2345 48),(R Z3315 u112 112)⟩,⟨⟨Z440,Z4146,Z440,Z440⟩,Z1556,Z2632,Z3651⟩,⟨(R Z704 u94 94),Z1754,Z2799,Z3905⟩,⟨(R u90 Z907 90),Z2011,(R (R (R Z3100 u92 92) u122 122) u123 123),Z3983⟩⟩,⟨⟨⟨Z160,Z4092,Z160,Z160⟩,(R u121 (R u90 Z1265 90) 121),(R u48 Z2385 48),Z3373⟩,⟨(R u90 Z485 90),Z1583,Z2666,Z3776⟩,⟨Z754,(R u44 Z1833 44),Z2847,Z3928⟩,⟨Z966,(R u121 Z2102 121),(R u121 Z3143 121),(R Z4001 u22 22)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4110,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1355,(R u57 Z2490 57),Z3458⟩,⟨Z535,Z1609,Z2691,Z3829⟩,⟨Z796,(R u101 Z1892 101),Z2909,Z3946⟩,⟨(R Z1021 u92 92),(R u44 Z2172 44),(R (R Z3207 u94 94) u122 122),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4059,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u7 Z1149 7),(R u101 Z2311 101),(R Z3263 u123 123)⟩,⟨⟨(R u71 Z367 71),Z4132,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1496 u94 94),(R Z2591 u122 122),Z3610⟩,⟨Z635,(R u101 (R u65 Z1704 65) 101),Z2781,Z3882⟩,⟨(R (R Z885 u22 22) u26 26),(R u101 Z1938 101),(R u121 Z2944 121),Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4076 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1212,Z2362,Z3319⟩,⟨⟨Z470,Z4156,Z470,Z470⟩,Z1560,(R Z2645 u123 123),Z3663⟩,⟨(R u7 Z723 7),Z1760,Z2811,Z3909⟩,⟨Z917,(R u48 Z2028 48),(R u57 Z3106 57),Z3987⟩⟩,⟨⟨⟨Z181,Z4096,Z181,Z181⟩,(R u121 Z1274 121),Z2401,Z3386⟩,⟨Z496,Z1588,Z2678,Z3784⟩,⟨Z764,Z1854,Z2863,Z3932⟩,⟨Z971,Z2117,Z3155,(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4114,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1365,(R u121 Z2516 121),Z3508⟩,⟨Z544,(R Z1628 u64 64),(R u37 Z2703 37),Z3835⟩,⟨(R Z809 u112 112),(R u101 Z1899 101),(R u57 Z2915 57),Z3950⟩,⟨Z1051,(R (R Z2221 u108 108) u123 123),Z3225,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4063,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1171 71),(R u101 Z2320 101),Z3295⟩,⟨⟨(R u1 Z392 1),(R Z4137 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1503,Z2606,Z3616⟩,⟨(R Z650 u69 69),Z1729,Z2790,Z3886⟩,⟨(R u90 Z895 90),(R u37 (R u7 Z1962 7) 37),(R u57 Z2954 57),Z3974⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4080,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1224,Z2374,Z3325⟩,⟨⟨Z477,Z4160,Z477,Z477⟩,Z1566,Z2650,Z3691⟩,⟨(R u71 Z736 71),Z1773,Z2824,Z3916⟩,⟨Z926,Z2053,(R u57 Z3116 57),Z3991⟩⟩,⟨⟨⟨Z188,Z4100,Z188,Z188⟩,(R u121 Z1280 121),(R u48 (R u44 Z2436 44) 48),Z3397⟩,⟨Z512,Z1594,Z2683,Z3792⟩,⟨Z772,(R Z1869 u108 108),(R Z2880 u64 64),Z3936⟩,⟨Z992,Z2152,(R Z3181 u64 64),(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4120,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1391 u92 92) u123 123),(R u121 Z2529 121),Z3515⟩,⟨Z567,(R Z1632 u64 64),(R u101 Z2729 101),Z3861⟩,⟨(R u1 Z819 1),(R u37 Z1906 37),(R u57 Z2922 57),Z3955⟩,⟨(R Z1075 u69 69),(R u48 (R u44 Z2230 44) 48),(R Z3235 u64 64),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4051,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1125,(R u48 (R u44 Z2241 44) 48),Z3245⟩,⟨⟨(R u71 Z332 71),Z4125,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1402,Z2562,Z3574⟩,⟨Z599,(R u37 (R u1 Z1666 1) 37),Z2754,Z3875⟩,⟨(R u65 Z851 65),(R u37 Z1915 37),(R u57 Z2927 57),Z3960⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4068,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1187,(R u48 Z2341 48),Z3305⟩,⟨⟨(R u65 Z424 65),Z4143,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1553,Z2623,Z3632⟩,⟨(R Z699 u94 94),Z1751,Z2796,Z3899⟩,⟨(R u90 Z904 90),(R u101 (R u71 Z1997 71) 101),(R u57 Z3014 57),Z3979⟩⟩,⟨⟨⟨Z155,Z4087,Z155,Z155⟩,(R u57 Z1248 57),(R Z2379 u112 112),Z3341⟩,⟨⟨(R u90 Z482 90),(R Z4165 u60 60),(R u90 Z482 90),(R u90 Z482 90)⟩,Z1574,Z2659,Z3762⟩,⟨(R u71 Z748 71),Z1814,Z2837,Z3923⟩,⟨Z952,(R u121 Z2093 121),(R u121 Z3137 121),Z3997⟩⟩,⟨⟨⟨Z287,Z4106,Z287,Z287⟩,(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R u48 (R u44 Z2453 44) 48),Z3436⟩,⟨Z525,Z1603,Z2688,Z3826⟩,⟨(R u48 Z778 48),(R u101 Z1889 101),Z2906,Z3943⟩,⟨(R Z1018 u92 92),(R Z2168 u122 122),Z3187,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4055,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1139 7),(R u101 Z2304 101),(R Z3259 u123 123)⟩,⟨⟨(R u71 Z362 71),Z4129,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1472,Z2583,Z3589⟩,⟨Z628,(R u101 (R u65 Z1692 65) 101),Z2765,Z3879⟩,⟨Z864,(R u101 Z1934 101),(R u121 Z2941 121),Z3965⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4073,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1200,Z2348,(R Z3316 u112 112)⟩,⟨⟨Z451,Z4153,Z451,Z451⟩,Z1557,(R Z2641 u123 123),Z3654⟩,⟨Z705,Z1755,Z2806,Z3906⟩,⟨(R u90 Z908 90),(R u48 Z2025 48),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z3984⟩⟩,⟨⟨⟨Z161,Z4093,Z161,Z161⟩,(R u121 (R u90 Z1268 90) 121),(R u48 Z2388 48),Z3375⟩,⟨(R u90 Z486 90),Z1584,Z2674,Z3778⟩,⟨Z758,Z1841,Z2855,Z3929⟩,⟨Z968,(R u121 Z2106 121),(R u121 Z3144 121),(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4111 u60 60),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1362,(R u57 Z2493 57),Z3465⟩,⟨Z538,Z1614,Z2693,Z3830⟩,⟨Z798,(R u101 Z1895 101),Z2910,Z3947⟩,⟨(R Z1022 u92 92),(R (R Z2217 u108 108) u123 123),(R (R Z3209 u94 94) u122 122),Z4038⟩⟩⟩,⟨⟨⟨⟨Z35,Z4060,Z35,Z35⟩,(R u71 Z1161 71),(R u101 Z2313 101),Z3291⟩,⟨⟨(R u71 Z368 71),Z4134,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1497 u94 94),(R Z2592 u122 122),Z3613⟩,⟨Z637,Z1712,Z2783,Z3883⟩,⟨(R (R Z889 u22 22) u26 26),(R u101 Z1939 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3970⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4077,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1220,Z2365,Z3321⟩,⟨⟨(R u90 Z472 90),Z4157,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1562,(R Z2646 u123 123),Z3665⟩,⟨(R u7 Z725 7),Z1761,Z2813,Z3910⟩,⟨Z919,(R u48 Z2031 48),(R u57 Z3110 57),Z3988⟩⟩,⟨⟨⟨Z182,(R Z4097 u60 60),Z182,Z182⟩,(R u121 Z1276 121),Z2420,Z3388⟩,⟨Z499,Z1589,Z2679,Z3786⟩,⟨(R u48 Z768 48),(R Z1865 u108 108),Z2865,(R Z3933 u60 60)⟩,⟨Z976,Z2142,Z3158,(R Z4008 u22 22)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4115,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1366,(R u121 Z2519 121),Z3509⟩,⟨Z545,(R Z1629 u64 64),(R u37 Z2710 37),Z3837⟩,⟨(R Z810 u112 112),(R u101 Z1901 101),(R u57 Z2918 57),Z3951⟩,⟨Z1054,(R Z2222 u123 123),(R Z3232 u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4064,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1172 71),Z2325,Z3297⟩,⟨⟨(R u1 Z398 1),Z4138,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1504,Z2615,Z3617⟩,⟨Z652,Z1732,Z2792,Z3895⟩,⟨Z897,(R u37 (R u7 Z1971 7) 37),(R u57 Z3010 57),Z3975⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4082,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1229,Z2375,Z3328⟩,⟨⟨(R u90 Z478 90),Z4161,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1568,Z2651,Z3708⟩,⟨(R u71 Z739 71),Z1787,Z2829,Z3918⟩,⟨Z935,Z2056,(R u57 Z3117 57),Z3993⟩⟩,⟨⟨⟨Z190,Z4102,Z190,Z190⟩,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R u48 (R u44 Z2440 44) 48),Z3424⟩,⟨Z515,Z1595,Z2684,Z3820⟩,⟨(R u48 Z774 48),(R u37 Z1873 37),(R Z2881 u64 64),Z3938⟩,⟨Z994,Z2161,(R Z3182 u64 64),(R Z4013 u22 22)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4121,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1392 u92 92) u123 123),(R u121 Z2532 121),Z3519⟩,⟨(R (R Z595 u92 92) u108 108),(R (R Z1653 u92 92) u94 94),(R u101 Z2736 101),Z3866⟩,⟨(R u1 Z823 1),(R u37 Z1908 37),(R u57 Z2923 57),Z3956⟩,⟨Z1109,(R u44 Z2232 44),(R Z3236 u64 64),(R Z4047 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478430 ok2478430)
