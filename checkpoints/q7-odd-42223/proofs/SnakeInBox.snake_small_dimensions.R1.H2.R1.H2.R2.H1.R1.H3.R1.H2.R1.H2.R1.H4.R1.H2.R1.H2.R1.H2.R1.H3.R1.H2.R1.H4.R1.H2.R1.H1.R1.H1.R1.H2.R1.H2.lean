import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2446871 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 2007205) (lf 136904835899561) (lf 17046683655)) (node (lf 10134659219) (lf 963883583311200390) (lf 9445818464107209818288) (lf 15033983072)) (node (lf 6241296397) (lf 121510330671253) (lf 70927023808609) (lf 16644014200)) (node (lf 8486322024707295297670) (lf 123710025162911) (lf 3490133) (lf 8486322024707295297670))) (node (node (lf 11074183301) (lf 1414164371814563866) (lf 7584194667) (lf 10201563160)) (node (lf 14295408773) (lf 1794243) (lf 2040053) (lf 14362992726)) (node (lf 2214846489) (lf 999917328870719638) (lf 17248952545) (lf 2214846489)) (node (lf 1044931881915957384) (lf 123710025179297) (lf 3285391) (lf 1044931881915957384))) (node (node (lf 84122371432581) (lf 140200551833775) (lf 69826572574823) (lf 139649252048936)) (node (lf 7895918115861830975622) (lf 778319) (lf 136905641238745) (lf 123159530176596)) (node (lf 12013854883) (lf 14832853203) (lf 3473689) (lf 12013854883)) (node (lf 11879702699) (lf 1876069) (lf 3375485) (lf 11879702699))) (node (node (lf 1302673) (lf 1859779) (lf 13577380161132323242032) (lf 1695802)) (node (lf 720660063086346376) (lf 1008921229322190992) (lf 2089087) (lf 131956428636256)) (node (lf 1368103) (lf 123709890978005) (lf 3440955) (lf 1368103)) (node (lf 62125695639569) (lf 128108608413863) (lf 1105999) (lf 62125695639569)))) (node (node (node (lf 1597573) (lf 11437260579666835849238) (lf 1117020816129425576) (lf 10201022488)) (node (lf 1220629) (lf 180325276237832) (lf 2007267) (lf 15436636262)) (node (lf 1279072873855746060) (lf 9002984002601856041108) (lf 70926889525345) (lf 1279072873855746060)) (node (lf 10920724715757726105608) (lf 140202699579551) (lf 3440993) (lf 10920724715757726105608))) (node (node (lf 319495) (lf 1414164371814563866) (lf 7584194661) (lf 11274838056)) (node (lf 47830836387863) (lf 7315529805) (lf 1040505) (lf 15302516836)) (node (lf 123705863954585) (lf 136904298930391) (lf 3350935) (lf 123705863954585)) (node (lf 7181131819) (lf 123709622460577) (lf 3457393) (lf 7181131819))) (node (node (lf 684626317392527492) (lf 1564833) (lf 140203907735787) (lf 12214460470)) (node (lf 18143619751945) (lf 1827023) (lf 140754200461528) (lf 136353669906516)) (node (lf 55528088969251) (lf 16846151899) (lf 3227943) (lf 55528088969251)) (node (lf 12819226795) (lf 195719848296484) (lf 3473789) (lf 12819226795))) (node (node (lf 1433735) (lf 6778691653) (lf 13577380161132188794928) (lf 15301640250)) (node (lf 972865490711117960) (lf 14295916691) (lf 140204578693311) (lf 126459138850916)) (node (lf 88859811084653856798556166) (lf 123160135155916) (lf 3342663) (lf 88859811084653856798556166)) (node (lf 11879653521) (lf 1071984270166999206) (lf 14362402902) (lf 11879653521)))) (node (node (node (lf 1597587) (lf 100617260679318) (lf 15906726115) (lf 13892780056)) (node (lf 5704458261) (lf 876623) (lf 2056403) (lf 16644595832)) (node (lf 10805829783) (lf 122610110881991) (lf 141304358969569) (lf 10805829783)) (node (lf 92919941079177) (lf 1843297) (lf 3539297) (lf 92919941079177))) (node (node (lf 1368199) (lf 69823216705591) (lf 8389501005) (lf 116559507521576)) (node (lf 100615582834835) (lf 14832771277) (lf 1040487) (lf 16107823216)) (node (lf 15100813465) (lf 123709622493337) (lf 3211535) (lf 15100813465)) (node (lf 7315267597) (lf 9445746397715736690848) (lf 3375481) (lf 7315267597))) (node (node (lf 106501) (lf 2105521) (lf 140203907735727) (lf 123157516910646)) (node (lf 10330428900450345598984) (lf 7583965261) (lf 17114816731) (lf 125358687682646)) (node (lf 11342749859) (lf 1810525) (lf 3506473) (lf 11342749859)) (node (lf 8781505959783715651750) (lf 130307497435301) (lf 3211649) (lf 8781505959783715651750))) (node (node (lf 10805715081) (lf 125908377247941) (lf 132507192107185) (lf 1015866)) (node (lf 120407194820755) (lf 1744981) (lf 1153061709118423230) (lf 139653278580836)) (node (lf 127005338443943) (lf 53332690034775) (lf 3490121) (lf 127005338443943)) (node (lf 1080961229026295952) (lf 132506789404901) (lf 15435874311) (lf 1080961229026295952)))) (node (node (node (lf 10000343173) (lf 66524279136297) (lf 16846282987) (lf 125354526933016)) (node (lf 14295408787) (lf 1794253) (lf 1728691) (lf 17047249022)) (node (lf 14966579351) (lf 999917878962176198) (lf 17249067233) (lf 14966579351)) (node (lf 128104447385737) (lf 12987084341976450596896) (lf 3457381) (lf 128104447385737))) (node (node (lf 2751537157) (lf 12819292319) (lf 130307833233612) (lf 126455112319016)) (node (lf 100615985488019) (lf 15906611405) (lf 843831) (lf 1695868)) (node (lf 2886000675) (lf 1008925627905638552) (lf 3326223) (lf 2886000675)) (node (lf 1351139265060569100) (lf 15369789603) (lf 3473785) (lf 1351139265060569100))) (node (node (lf 647199) (lf 581699) (lf 9372026984762365821102) (lf 136351656640566)) (node (lf 119307817394327) (lf 132506252353741) (lf 208915800236124) (lf 14362312790)) (node (lf 15369314469) (lf 6510321741) (lf 3359031) (lf 15369314469)) (node (lf 62125695688745) (lf 9003074083391570215076) (lf 12214919222) (lf 62125695688745))) (node (node (lf 14027071633) (lf 1026932878448541828) (lf 132507057660081) (lf 14228676692)) (node (lf 6241345549) (lf 186922681532436) (lf 70927023841401) (lf 139653412798566)) (node (lf 127005875298467) (lf 69825498701855) (lf 3457357) (lf 127005875298467)) (node (lf 12282388643) (lf 132506789404841) (lf 16643981319) (lf 12282388643))))) (node (node (node (node (lf 1106053) (lf 2007189) (lf 136905372803241) (lf 17046757502)) (node (lf 12013723795) (lf 1035941177349128326) (lf 9445818464106941382832) (lf 15301640259)) (node (lf 1279072873855795220) (lf 9003002018649834406084) (lf 70927023743073) (lf 139654620758136)) (node (lf 1384489) (lf 140202833862815) (lf 3539285) (lf 1384489))) (node (node (lf 13221666949) (lf 172627486793770) (lf 7315742821) (lf 139648178307096)) (node (lf 954846693886673028) (lf 1925315) (lf 16443547861) (lf 15033172047)) (node (lf 2214797329) (lf 123709622509781) (lf 3195139) (lf 2214797329)) (node (lf 1044931881915941000) (lf 123710025113761) (lf 3309935) (lf 1044931881915941000))) (node (node (lf 92918464454789) (lf 140200551833759) (lf 69826572574767) (lf 12214288438)) (node (lf 7896026205551489900678) (lf 909391) (lf 141303956185305) (lf 125358553464916)) (node (lf 8338730055520019054755) (lf 16846135515) (lf 3490073) (lf 8338730055520019054755)) (node (lf 11879702695) (lf 195720318328900) (lf 3391869) (lf 11879702695))) (node (node (lf 1433745) (lf 1613893) (lf 13577312605488510795824) (lf 14227767354)) (node (lf 972865490711134356) (lf 1080978823360118928) (lf 141304358985967) (lf 136354475212896)) (node (lf 30239321546787) (lf 123709890928845) (lf 3309887) (lf 30239321546787)) (node (lf 11879702697) (lf 127008828350631) (lf 1695879) (lf 11879702697)))) (node (node (node (lf 1204359) (lf 105015642742935) (lf 1117024664621465768) (lf 10201096216)) (node (lf 1677893651) (lf 180325276221448) (lf 2007251) (lf 16107044931)) (node (lf 2080595991) (lf 9003002017000365523092) (lf 70926621089889) (lf 2080595991)) (node (lf 10920724719606218145800) (lf 8265145767599913156766) (lf 3473761) (lf 10920724719606218145800))) (node (node (lf 581639) (lf 1564735) (lf 8389533805) (lf 13087604776)) (node (lf 47832447000599) (lf 7315497029) (lf 991335) (lf 15435874383)) (node (lf 15100813471) (lf 123709622509721) (lf 3482023) (lf 15100813471)) (node (lf 11678343330) (lf 9445746397716005191888) (lf 3482023) (lf 11678343330))) (node (node (lf 756683911430455428) (lf 2105535) (lf 132507192090799) (lf 13893025846)) (node (lf 10330320810210796666888) (lf 1958095) (lf 136905574121688) (lf 14228095060)) (node (lf 6778298403) (lf 14967070875) (lf 3408169) (lf 6778298403)) (node (lf 12819226791) (lf 1603340847750348836) (lf 3506557) (lf 12819226791))) (node (node (lf 1433759) (lf 5704818693) (lf 132507192107241) (lf 15435874362)) (node (lf 3959676955) (lf 14698602707) (lf 140203773386943) (lf 131956697071716)) (node (lf 100616656707747) (lf 121510666338508) (lf 3408201) (lf 100616656707747)) (node (lf 16174686377) (lf 1044962122311188646) (lf 15033491552) (lf 16174686377)))) (node (node (node (lf 1597603) (lf 104465886920854) (lf 16846266603) (lf 116558433779736)) (node (lf 46730922074117) (lf 12175328519692063703106) (lf 2056371) (lf 1015875)) (node (lf 12819112095) (lf 122610110881943) (lf 17249067257) (lf 12819112095)) (node (lf 128104447402149) (lf 12987084341976450695248) (lf 3375461) (lf 128104447402149))) (node (node (lf 1630343) (lf 69823216705567) (lf 132507057873125) (lf 117659019165736)) (node (lf 100615985504407) (lf 15906513101) (lf 1040471) (lf 16643981391)) (node (lf 15100813457) (lf 136903762026649) (lf 3244303) (lf 15100813457)) (node (lf 7315169293) (lf 9445746396616225063072) (lf 3408249) (lf 7315169293))) (node (node (lf 630797) (lf 2105505) (lf 140203773485287) (lf 125356540198966)) (node (lf 10330428900450345582600) (lf 7584096337) (lf 139654822969562) (lf 126458199326806)) (node (lf 125905424130211) (lf 8389369947) (lf 3522857) (lf 125905424130211)) (node (lf 1450033) (lf 9003074085041039229124) (lf 10200743943) (lf 1450033))) (node (node (lf 11879456905) (lf 125907840311429) (lf 132507192074417) (lf 17046683706)) (node (lf 14631026843) (lf 186923151433796) (lf 1153061708313116862) (lf 131956831289446)) (node (lf 127005875314855) (lf 69825498701915) (lf 3195211) (lf 127005875314855)) (node (lf 1499315) (lf 136904835916005) (lf 15436144742) (lf 1499315)))) (node (node (node (lf 11074084997) (lf 66524279136281) (lf 16846250155) (lf 126454038577176)) (node (lf 10268876933) (lf 1925325) (lf 1126034062429536434) (lf 14227767375)) (node (lf 14966841503) (lf 999917878962176150) (lf 141303956250849) (lf 14966841503)) (node (lf 792726454291169416) (lf 12987084341976316379168) (lf 3506533) (lf 792726454291169416))) (node (node (lf 22541666230281) (lf 17114325175) (lf 1957999) (lf 131952670539816)) (node (lf 118209782145171) (lf 15906480269) (lf 712759) (lf 17046683727)) (node (lf 11208532131) (lf 1117015867454554264) (lf 3211543) (lf 11208532131)) (node (lf 7449485359) (lf 15772475619) (lf 3506553) (lf 7449485359))) (node (node (lf 647215) (lf 1614019) (lf 9372022478413690945710) (lf 12214829110)) (node (lf 119307280507017) (lf 123709085556881) (lf 1711438235534458972) (lf 139652339056726)) (node (lf 125905424130181) (lf 8389402717) (lf 3227961) (lf 125905424130181)) (node (lf 3288670225) (lf 1892455) (lf 475143) (lf 3288670225))) (node (node (lf 14027202705) (lf 1630279) (lf 141303419314353) (lf 14362001475)) (node (lf 2214764557) (lf 119311307530437) (lf 70927023841393) (lf 136355548954736)) (node (lf 127005875364007) (lf 123710025195735) (lf 3391829) (lf 127005875364007)) (node (lf 12282388627) (lf 136904835915945) (lf 16644104312) (lf 12282388627))))) (node (node (node (node (lf 1204357) (lf 134152365310100) (lf 1117024664621465828) (lf 92369177608216)) (node (lf 14161207443) (lf 180325276237892) (lf 9445818463007429755056) (lf 15302418532)) (node (lf 1279072873855795212) (lf 8117540287063797563540) (lf 70926889590897) (lf 17046683772)) (node (lf 10920724719606218145828) (lf 140202699612375) (lf 3318163) (lf 10920724719606218145828))) (node (node (lf 13221798021) (lf 172627486793754) (lf 8389501035) (lf 100066832859176)) (node (lf 1237015) (lf 1925339) (lf 2007269) (lf 15034081376)) (node (lf 6509830169) (lf 136903762043093) (lf 3227907) (lf 6509830169)) (node (lf 3959808043) (lf 123709890961617) (lf 3408241) (lf 3959808043))) (node (node (lf 92919001325701) (lf 1144019320927797406) (lf 110621361574202983892762670) (lf 12214362166)) (node (lf 7896026205551422750854) (lf 1712335) (lf 1153058410180968664) (lf 126458065109076)) (node (lf 1351717) (lf 14832853147) (lf 3522841) (lf 1351717)) (node (lf 12819243183) (lf 195720318328868) (lf 3416479) (lf 12819243183))) (node (node (lf 1695889) (lf 5704884293) (lf 111225898279995991998988336) (lf 14362001466)) (node (lf 972861642219094152) (lf 14430150867) (lf 141304358887615) (lf 15033401440)) (node (lf 30239724216359) (lf 1008927827197329612) (lf 3547567) (lf 30239724216359)) (node (lf 132503030849705) (lf 131407143297191) (lf 14228185172) (lf 132503030849705)))) (node (node (node (lf 1335431) (lf 104465887019174) (lf 1925227) (lf 13087473688)) (node (lf 5704425491) (lf 647245) (lf 2007219) (lf 16107724912)) (node (lf 6375596059) (lf 9003002018649834291348) (lf 14167680482238152966240) (lf 6375596059)) (node (lf 10920724719606218129416) (lf 9371954918371161129118) (lf 3490145) (lf 10920724719606218129416))) (node (node (lf 1122439) (lf 34638576148527) (lf 8389501029) (lf 11274936360)) (node (lf 84023517546408279781031942) (lf 100344827939109294114897932) (lf 991319) (lf 15436734566)) (node (lf 10805780625) (lf 136903762043033) (lf 3514795) (lf 10805780625)) (node (lf 15704899755) (lf 9445746397716005191840) (lf 3506545) (lf 15704899755))) (node (node (lf 756688309476966532) (lf 17248542897) (lf 140203907735783) (lf 116560447045686)) (node (lf 10330428900450345598996) (lf 1712209) (lf 140754200363224) (lf 139652204838996)) (node (lf 2751766533) (lf 14698569883) (lf 3424553) (lf 2751766533)) (node (lf 16040452263) (lf 130307766132901) (lf 3539325) (lf 16040452263))) (node (node (lf 927837191354318982) (lf 6778560517) (lf 141303419363565) (lf 16107044922)) (node (lf 3959644179) (lf 14430134419) (lf 1153061709118554334) (lf 136354743648356)) (node (lf 127004935774371) (lf 123160135106764) (lf 3424585) (lf 127004935774371)) (node (lf 132503030800529) (lf 1071984270166769830) (lf 15301640199) (lf 132503030800529)))) (node (node (node (lf 873787397950718084) (lf 855784546461073558) (lf 15906726059) (lf 117657945423896)) (node (lf 10268876947) (lf 1695949) (lf 1859795) (lf 1597564)) (node (lf 14966595743) (lf 119311441649815) (lf 141304358904033) (lf 14966595743)) (node (lf 128104984289447) (lf 12986944728738600452128) (lf 3391845) (lf 128104984289447))) (node (node (lf 1122313) (lf 11732696719070564040734) (lf 132507057823949) (lf 123156577386536)) (node (lf 118208171548823) (lf 14832738501) (lf 1040439) (lf 16644694136)) (node (lf 1008894837821472912) (lf 136904298930329) (lf 3260687) (lf 1008894837821472912)) (node (lf 1351139265060618276) (lf 15504023779) (lf 3424633) (lf 1351139265060618276))) (node (node (lf 13691363460) (lf 140750240481440) (lf 140203773452463) (lf 126456051843126)) (node (lf 88520954929301) (lf 6510223377) (lf 1711438235534458972) (lf 131955757547606)) (node (lf 15369281699) (lf 68725987057749) (lf 3391789) (lf 15369281699)) (node (lf 3288719401) (lf 9003074085041039229092) (lf 10201653272) (lf 3288719401))) (node (node (lf 14026940553) (lf 125908377182341) (lf 132507057856721) (lf 1597519)) (node (lf 2214813717) (lf 1531274456545656852) (lf 1148555359906676926) (lf 136354877866086)) (node (lf 100617059360931) (lf 69825498701911) (lf 3244363) (lf 100617059360931)) (node (lf 1466531) (lf 128108608659625) (lf 16107044871) (lf 1466531)))) (node (node (node (lf 13221568645) (lf 66524279021593) (lf 9224444023324234498218) (lf 131951596797976)) (node (lf 117108257235077) (lf 1794255) (lf 16712114405) (lf 14228774996)) (node (lf 8191210140627843104918) (lf 972895731106496662) (lf 17249018097) (lf 8191210140627843104918)) (node (lf 1044931881915957412) (lf 123710025212113) (lf 3539301) (lf 1044931881915957412))) (node (node (lf 2751602697) (lf 17114325167) (lf 62129856929895) (lf 136350717116456)) (node (lf 118209782210711) (lf 663631) (lf 2039929) (lf 17047347326)) (node (lf 12013838499) (lf 1794139) (lf 3408153) (lf 12013838499)) (node (lf 3154468903) (lf 15504007331) (lf 3539321) (lf 3154468903))) (node (node (lf 9961593105864873607174) (lf 1630403) (lf 1974385) (lf 139650191573046)) (node (lf 88520954912905) (lf 132505178579089) (lf 208915598770268) (lf 125359358771296)) (node (lf 15369281669) (lf 8389369941) (lf 3277113) (lf 15369281669)) (node (lf 7583703081) (lf 131407277777095) (lf 1105978) (lf 7583703081))) (node (node (lf 7674638256168252833928) (lf 6912925767) (lf 9445818464107210014928) (lf 14362894422)) (node (lf 6241394709) (lf 121510330785941) (lf 70927023841377) (lf 16107143280)) (node (lf 6715398561535624495238) (lf 140202833862875) (lf 3424597) (lf 6715398561535624495238)) (node (lf 1466533) (lf 136905372803301) (lf 1015815) (lf 1466533))))) (node (node (node (node (lf 1335429) (lf 1499191) (lf 1080992019110461608) (lf 100065759117336)) (node (lf 7748434236364146507923) (lf 180324605132808) (lf 2056437) (lf 15435874371)) (node (lf 1279072873453092876) (lf 9003002018649834406036) (lf 70926889590881) (lf 1279072873453092876)) (node (lf 10920688686960707141640) (lf 140202699612319) (lf 3408225) (lf 10920688686960707141640))) (node (node (lf 188423) (lf 172627285327898) (lf 68727060930661) (lf 11274764328)) (node (lf 47830433718291) (lf 1053962173398220994) (lf 2007253) (lf 15301640271)) (node (lf 10805829785) (lf 119311441764505) (lf 3293443) (lf 10805829785)) (node (lf 3959775267) (lf 123709890896033) (lf 3441009) (lf 3959775267))) (node (node (lf 92919001391241) (lf 1564849) (lf 132507192090855) (lf 13087719478)) (node (lf 1253401) (lf 1695943) (lf 140754200461544) (lf 131955623329876)) (node (lf 2751766563) (lf 14967070931) (lf 3522845) (lf 2751766563)) (node (lf 16040468655) (lf 1603340847750348836) (lf 3441021) (lf 16040468655))) (node (node (lf 1302663) (lf 6778626117) (lf 13577380161132323012656) (lf 15033172026)) (node (lf 972865490711134344) (lf 14698586323) (lf 140204578824415) (lf 139653010145376)) (node (lf 56628540153895) (lf 123160135155924) (lf 3211591) (lf 56628540153895)) (node (lf 16174686383) (lf 1071984270166999238) (lf 14362001415) (lf 16174686383)))) (node (node (node (lf 1335443) (lf 104465887019158) (lf 16040960235) (lf 10201194520)) (node (lf 1677893637) (lf 745551) (lf 2056419) (lf 16643981379)) (node (lf 4228112407) (lf 1761367) (lf 141304358969585) (lf 4228112407)) (node (lf 97318121824421) (lf 9371950412022486253726) (lf 3514795) (lf 97318121824421))) (node (node (lf 1237127) (lf 34638576148511) (lf 7315693645) (lf 13892911144)) (node (lf 87421443301523) (lf 14027432133) (lf 991287) (lf 16107044943)) (node (lf 123705863905425) (lf 136904298930389) (lf 3547567) (lf 123705863905425)) (node (lf 15704875170) (lf 9445746397716005126304) (lf 3252619) (lf 15704875170))) (node (node (lf 139277) (lf 17248542881) (lf 132507192058031) (lf 117659958689846)) (node (lf 10330428896601853558792) (lf 6510223437) (lf 17114816747) (lf 123159664394326)) (node (lf 6778331173) (lf 16846119067) (lf 3457321) (lf 6778331173)) (node (lf 16040583343) (lf 128108474179749) (lf 3383707) (lf 16040583343))) (node (node (lf 1187857) (lf 55531042086981) (lf 132507192107217) (lf 16643981370)) (node (lf 6107389979) (lf 14698569875) (lf 1153061709118554302) (lf 15301836900)) (node (lf 100617059377319) (lf 1826911) (lf 3457353) (lf 100617059377319)) (node (lf 16174686353) (lf 1071983720075411622) (lf 15301927012) (lf 16174686353)))) (node (node (node (lf 1089541) (lf 31339772715033) (lf 16040943843) (lf 123155503644696)) (node (lf 117108257235091) (lf 1679555) (lf 1859763) (lf 17046683715)) (node (lf 12819095703) (lf 122609976533143) (lf 17249067249) (lf 12819095703)) (node (lf 128104984289445) (lf 12987084341976450695200) (lf 3424613) (lf 128104984289445))) (node (node (lf 22541666164741) (lf 12819292335) (lf 131957302051020) (lf 125355600674856)) (node (lf 118209782161559) (lf 15906480325) (lf 843863) (lf 1015887)) (node (lf 1335331) (lf 1117015867454570708) (lf 3293455) (lf 1335331)) (node (lf 1351139264657915916) (lf 15772459235) (lf 3449251) (lf 1351139264657915916))) (node (node (lf 647185) (lf 565315) (lf 8855513644349823500462) (lf 131953610063926)) (node (lf 119307280507029) (lf 62128917192721) (lf 208915800236140) (lf 136353804124246)) (node (lf 11342749829) (lf 6510321749) (lf 3522861) (lf 11342749829)) (node (lf 7583703087) (lf 9003056068993060733092) (lf 11275395112) (lf 7583703087))) (node (node (lf 11879587985) (lf 954875284410613892) (lf 132507057856689) (lf 1695939)) (node (lf 6241394715) (lf 186923151433748) (lf 2105473) (lf 15436054630)) (node (lf 127005338427555) (lf 53332690001951) (lf 3342667) (lf 127005338427555)) (node (lf 1466515) (lf 136905372803303) (lf 16107233392) (lf 1466515)))) (node (node (node (lf 11074117765) (lf 1405189058262794264) (lf 1941613) (lf 136349643374616)) (node (lf 14295441557) (lf 1925327) (lf 16712114389) (lf 14362001487)) (node (lf 1318945) (lf 999917878962077846) (lf 17249018081) (lf 1318945)) (node (lf 1044928033423917192) (lf 123710025212065) (lf 3260783) (lf 1044928033423917192))) (node (node (lf 2751668233) (lf 17114325151) (lf 69826572574827) (lf 11275305000)) (node (lf 6715326495144419672198) (lf 647239) (lf 206716776947768) (lf 117661971955796)) (node (lf 11476983971) (lf 14967087323) (lf 3424537) (lf 11476983971)) (node (lf 7449468967) (lf 15772442787) (lf 3219847) (lf 7449468967))) (node (node (lf 1187975) (lf 1728707) (lf 13577380161132323242064) (lf 1597498)) (node (lf 119307280490633) (lf 132506252353681) (lf 1711438235534458972) (lf 126458870415456)) (node (lf 1026913085091496068) (lf 8389369933) (lf 3359035) (lf 1026913085091496068)) (node (lf 7583703057) (lf 131407277777063) (lf 1597575) (lf 7583703057))) (node (node (lf 1204243) (lf 98531217821735768159698950) (lf 9445818464107210014896) (lf 15033172035)) (node (lf 6241394701) (lf 119311307415701) (lf 70927023808625) (lf 139654083887216)) (node (lf 8486285992611741450374) (lf 140202833862871) (lf 3473749) (lf 8486285992611741450374)) (node (lf 1351829) (lf 132506789388457) (lf 1106044) (lf 1351829))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x198c383c26905e5 0x5cc0d047098cd2 0x17142d9470b87f2 0xa941b5470d8b86) (w 0x16bc2ba470f8872 0x149600082930a4a 0x16622bac5c50af5 0x16fc29847118b56)) (q (w 0x1c4e000805d0a46 0x40c02880ed01d6 0x100c26347158212 0x14007815e8e2f) (w 0x68c03a84848e33 0x156238dc3ff03da 0x56438d45598b9e 0x1c7624f84c88e37))) (q (q (w 0x17142e1471f8666 0x1c8e25087168e43 0x1212296c52d0b01 0x4cc036472583a6) (w 0xd6c1cb47278256 0x17429485388e53 0x136229cc5690a53 0x171429e456986ba)) (q (w 0x1cb617283188e57 0x83a2dac5b70b69 0x1c842d2472f83e6 0x1cce172831c8e63) (w 0x170c39ac5c50b0d 0x132a1cbc3970b87 0xf3c18447378666 0x163c2c647398986)))) (q (q (q (w 0x1cee1f984c68b1b 0xbee24a82fb07ad 0x83410881170181 0x14c42df8572892b) (w 0x132239ec05d0526 0xfcc262473f864a 0x1d0e0f581a08e83 0x197e32f85dd0029)) (q (w 0x21a2cbc5b70b2d 0x1a74036474585d2 0x19e400a47478bca 0x1cd639a857a8cf3) (w 0x2643a247498736 0x15562e285548e8b 0x16523a5c2e7060d 0x17162d285958b8a))) (q (q (w 0x1b23a6c4690796 0x14bc2a3474f83c6 0x78c0b781a08a8f 0x1d4e089806c8ea3) (w 0x163c2e541c5838a 0x1d5e11b82128eab 0x16ac2bf475982de 0x8ec277475b8b32)) (q (w 0x5ac0fc82108ebb 0x1d862d585c88ebf 0x16e23b1c42d09ad 0x127426547658a56) (w 0x1da6121820e8ecf 0x1b23b5c3b507a5 0xd541cd476d82de 0x4ec0d1476f8a12))))) (q (q (q (q (w 0x1b23b8c1eb0342 0x8123b9c23d047e 0x15cc149477582b2 0x1dde1dc83d48ae7) (w 0x68a3bcc44108bd 0x16dc2be477b83d6 0x11a23bec5c70afb 0x16fc29142d785ae)) (q (w 0x1dc0e3806c8eff 0x7bc0f3806c8f03 0x1e1624784ee8f07 0xf4a3c3c17307d5) (w 0x1b23c4c433076e 0x106424d41e583ca 0x1e36059806c8f17 0x1e3e22383bb07cd))) (q (q (w 0x128c0ad827507ad 0x10040ad819e8f23 0x1e5638684d68f27 0x1e5e09681e904a9) (w 0x12741fe851d098d 0x1e6e0b381888f33 0xa223cec0b70421 0x141c25f479f85a6)) (q (w 0xadc00e82768f43 0x56c0cf83d507ae 0x163c2a147a38f22 0x3343d2c5bb0a87) (w 0x1e9406747a7897e 0x6323d2c03f097e 0x5ac10647a9829a 0x1eb60f584848f57)))) (q (q (q (w 0x1be23d7c3f507a9 0xfc06947b18956 0x13223dac1250f67 0x2dc10747b7865a) (w 0x1eee13482f48f73 0x1eea3dec26905f1 0x9a41e547bf86ae 0x1f0e2ca854a8f83)) (q (w 0x15022bdc72b0af5 0x1972395c54f0b56 0x2ec10847c5895e 0xf243ad82f88f8f) (w 0x1f2e169839a8f93 0xf523e6c0910f69 0x16dc2a647cf87e2 0x1f460b9820c8a9b))) (q (q (w 0x153a0e0c1c10359 0x1d942a7452b8a56 0x1d960c284bf0a9f 0x1512298c53100b9) (w 0x16dc29f452f8a5e 0x151621384d68a7f 0x13542ccc7610b31 0x1f4e092839a8ec3)) (q (w 0x1bc23eac40107ad 0x5ac24a47d7884e 0x1f6e39884688fb3 0x1f5c37f47dd89ae) (w 0x1c5a3ebc4030802 0xca426447df8a3a 0xbda3f1c51f0fc3 0x1f9e26e87e58efa)))))) (q (q (q (q (q (w 0xbda3f4c2690785 0x1d6c1e147eb86aa 0xf123f6c26905f2 0x122c18647ef8b32) (w 0x16241cd4305860a 0x81424c8308861b 0x1df426c47f1894e 0x1e5425f477d8fd6)) (q (w 0x1d4a3f5c4270f2b 0x1d4e108820f0396 0xa4a144c2d50511 0xd6c26c42938aee) (w 0x6406e804885ab 0x12e432e40dd80e2 0xbac1c645778df2 0xf9a3f9c31d063e))) (q (q (w 0x2ac06747f5889a 0x1e1e24487868fef 0xd9a3fcc3b50fe9 0xf9a1b3c36d0532) (w 0x10ac375436d876a 0x1d5426f47fb885a 0x90c03645818b02 0x7a43a747558482)) (q (w 0x1ff624884ec8e9f 0x1ffe11c823700d9 0x1db23d8c4a90f61 0x1db6107820d0166) (w 0x88a400c01d07ad 0xdd433248038352 0x193a402c6670ce6 0x1f12403c4ad095e)))) (q (q (q (w 0x1e143fa48098952 0x168429a4785889a 0xa5414e836a8a6b 0x1c3638684d89017) (w 0x203616482c50761 0x203e28b844d08fd 0x12020a0c1410935 0x1b9a408c2b10572)) (q (w 0x1f9426c48138476 0x141427c86fe902b 0x2066249820c902f 0x83a40dc53d0199) (w 0xbbc043481d817a 0x2ec10740af815e 0x71603b81c4903f 0x1cf22afc5cf0abd))) (q (q (w 0x117c234843f03c2 0x208613482868b9f 0x2411c0430335 0x5c40e845238a46) (w 0x43bf853a83a3 0x14d629a805c8a77 0x1dfe11d851704a9 0x13206ec02d01b9)) (q (w 0x127439d404d805a 0xa0e12e82828e77 0xa0222dc2cb08b5 0xb241c5428184ba) (w 0xe3e164838e8717 0x9e222cc2cb08b1 0xb241c6427984b6 0x6060188180871b))))) (q (q (q (q (w 0x115a0bec03102f9 0xc40bf44578596 0x30e01780c282ff 0x31205fc02f017d) (w 0xbc06040c5805e 0xb8616282e08183 0x122171c2c505c5 0xb40254049805a)) (q (w 0x9de12d82768097 0x1d02412c49f0e7d 0xb2c3c04741893a 0x209e24f87368f03) (w 0x2b2414c4a1098d 0xac13f40ad804e 0x1116161844484ff 0x1ce20b4c02902d1))) (q (q (w 0x8743d24739893e 0x1fae28287ea8f4b 0x23d1c0090f45 0x14cc02e40018a4e) (w 0x17629b805c8a4f 0x15ba156c5790559 0x16ac2d445338b56 0xab62d582ac8a6f)) (q (w 0x15b22b7c58f0ae1 0x15942ab456d8b6e 0x154e2b285528aaf 0x15ca291c5bf0a45) (w 0x16bc2a445658b7e 0x156e2d7855a8a93 0x22b8c5a10b3d 0x161402e40018b0a)))) (q (q (q (w 0x986130801480bb 0x5212dc25b0029 0x97c00a4297852e 0xa8e151801484bf) (w 0x5212ec25d0029 0x19d400a42a18542 0x15e633b80148ae7 0x522c2c62b0029)) (q (w 0x1a1400a458f8d32 0x168634480148b3f 0x522d4c67d0029 0x1a4400a45ab8c8e) (w 0x16de30680148b5f 0x522dfc6950029 0x1a3400a460d8d02 0x4600882a6802b))) (q (q (w 0xa9a004c009054d 0x177c15340138026 0xafc12c827e854f 0x15e62f1857884ff) (w 0xa02141c2c70505 0xcc12e4281858e 0x15ce2f0857284bb 0x1612153c5e3054d)) (q (w 0x180c2c745858bae 0x167e2f7859e8b1f 0x16a22d0c5f30b41 0x179433c45a98bd2) (w 0x16ae2ec85aa8baf 0x16da2d7c5fb0b5d 0x17fc2df45b78baa 0x17562f5860c8b7f))))))) (q (q (q (q (q (q (w 0xc2a00ac5f70029 0x442eb45df84b6 0x121c24883088bc3 0x179625183d88bc7) (w 0x12a43d881790b1d 0xae415b830a8bd3 0x121c24883068bd7 0x17de0a7818c8bdf)) (q (w 0x1312301c06103e1 0xadc13b44c587ee 0xed4306c3d707aa 0x14e413f462b87e6) (w 0x7742344539857e 0xb4c29f830c8c8f 0x9ae13582f4861b 0x16ba29fc1a50e25))) (q (q (w 0x178233ac0130022 0xc343e645e18026 0x131a186c12506ae 0x7d42df467787ee) (w 0x19f621487c08cf3 0x1a060ed804f0371 0x19d2342c03f0319 0x5840c446758012)) (q (w 0x1a362b685a68d13 0xf9c131827b0509 0x119c20f843b07a6 0xed4299853708d2) (w 0x16b42c6839a8d23 0x71e0e384568b5b 0x77421482d30e99 0xfac0e684588d2b)))) (q (q (q (w 0x1c051469987ce 0xf52415c00f0e9b 0x5fa416c3b507e6 0xd5c17b482f8396) (w 0x16b423348318122 0x2f41c683188b5b 0x72c09d817e9067 0x442d548358422)) (q (w 0x20de32580130012 0x45c41cc0810181 0x33a41dc20d0422 0x8141088089014a) (w 0x6340c5814502c2 0x53c1e2483d83e6 0x21064158204907f 0x20f62a9852f1079))) (q (q (w 0x210e29e85750f75 0xf24422c5950ad5 0x21261348847850e 0x2441ab88430f99) (w 0x20ce419831c8f9b 0x8560b080a50429 0x178218ac3150421 0x12cc36b45e18012)) (q (w 0x212e08c80c09087 0x21360f9824b0419 0x4941ab82d30b59 0x4c00885848b5b) (w 0xde429c484f8012 0x213e317884e90a3 0x119a056c53b0159 0xfc0c5446785a6))))) (q (q (q (q (w 0x97c130849a8a77 0x215601f818890a7 0x520a4c1490789 0x1ac400980090022) (w 0x21660ed818c90af 0x16fa2f0c69d0bc1 0x1ae400980090022 0x217611d820c90b7)) (q (w 0xee41ec485f83e6 0x51c0b1818490c3 0x1ea601b87a890c7 0x1a9c34185ed0e79) (w 0xaf4161845e90cb 0x43c085822890cf 0x43e0fb85aa8217 0x8a615e82c10725))) (q (q (w 0x1c842d5c42b09ad 0x21ae11d820e90d3 0x21b630086970e79 0x21be1de817907d1) (w 0x21c622484cf09d9 0x6fe0df81bb0309 0x21ce2e3857d05e5 0x21d62e3857d05e9)) (q (w 0x21de17781f70935 0x8b6117822d0a4d 0x8be2e385970785 0x21e6213826909ae) (w 0x1354145856d0b8d 0x131a43dc35505a6 0x1104428487d8a26 0x117c1c981d903c2)))) (q (q (q (w 0x14dc2c6879f08d2 0x171c2e485cb0ada 0x21ea0ecc2d309aa 0x1e7e213803f04d2) (w 0x1dbe16981250edd 0x21460fb81f50b5d 0x1dbe2b485c30edd 0x81243dc5330afd)) (q (w 0x1f8c369487f83e6 0x7743ee48818dbe 0x15ec06747dd8856 0x7340be457b85f2) (w 0x22161f583e71107 0x1c1a443c42d107d 0x1364444c5c70afa 0x1cc422f488b86aa))) (q (q (w 0x115a447c4d7111b 0x224627984f1099e 0x224e38885c909ad 0x225e4438895885a) (w 0x226626b873108c1 0x1c4a44dc37f0e59 0x42a054c0a9014e 0x7cc108410b834e)) (q (w 0x83c0bd878c913b 0x34a3c6c7ff041a 0x9e201bc037011e 0xc0c069c3070046) (w 0x228608880be913f 0xfec451c4b90ded 0x160c29787b50c7e 0xf7c0e68456914b)))))) (q (q (q (q (q (w 0x13cc2498419041a 0x140c382823b09e2 0x1bf41ca839b06de 0x1c440a783c8914f) (w 0x1bbc3dd82690afe 0x24438b83fd0c7e 0x130626084c306ae 0x8ec37b84b10e09)) (q (w 0x294377820f07e6 0x14bc2ba80cb0f76 0xb4c45385910b0e 0x2440f986fd007e) (w 0x13042618357024a 0x1eec39a88a69153 0x130c20086ef05a6 0x20d439748ab8dfa))) (q (q (w 0x22b60f9887f106b 0x24445588a90c7d 0x1b942608357024a 0x24445287ba9153) (w 0xfcc45148a586ae 0x85c45288a38dde 0x1c4421483c2914b 0x1bbc3dd82690afe)) (q (w 0x196c452863f0802 0x24426086fd1152 0x1322260c6e506ae 0x15f42c4839b09ee) (w 0x1bf437782d30f76 0x18fc25084030802 0xc7c36c48a5842e 0xe5405280ab06de)))) (q (q (q (w 0x15f42978589019a 0xa0c16987bb0b06 0x17fc20183fb0dfa 0x128426440cd914a) (w 0x3343e6863e872b 0x4941ab84c1114a 0x33645180910dca 0x162445384f70735)) (q (w 0x117416987bb0afa 0xd5c09280910bff 0x228e066865b0dca 0x1c1422081dd0b59) (w 0x132431f84f70a26 0x228c377849d0802 0x1bba2d6c4c10dca 0x16b437b83f30bfe))) (q (q (w 0x1b941ab81250122 0x1322066c0cd0cb6 0x33437e84a10a3a 0x53c3e440cd8982) (w 0x1bbc260c2690122 0x16b620183fd0c7e 0x101a2ffc4a10fc1 0x14b417c47c987b6)) (q (w 0x53c33e48a38122 0x9a4451859b0cfb 0x1b622d6c5ad0dfa 0x17fe2ff88a3896e) (w 0x1bbc1f986f7019a 0x7cc10645ad8b5a 0x33428f85ac914b 0x17fc28f80cc8b5b))))) (q (q (q (q (w 0x16b431f83fb0dee 0x46444840cd819a 0x7922d6c06b047e 0x1d6c1e541e583da) (w 0xc620f6c2690f76 0x73427745ff8916 0xc9439648918396 0x2441ae8814914f)) (q (w 0x136c39884649153 0x136e13a825a88cb 0x136a455c3b507d5 0x8143f881f703ea) (w 0x1cae39580d089b7 0x100426348af831a 0x1f660fa87d89163 0x22ba459c2e50935))) (q (q (w 0x1322457c2170156 0x28432f48b5865e 0xbc438448b78132 0x22e6201866c8e13) (w 0x22ee2ce85530d09 0xf0c45ec75b05e5 0x1de62818778917f 0x9da460c3fb098d)) (q (w 0x7407248c3804a 0x126a04ec09d0612 0xb9418148c58776 0x1cd639a82f2918f) (w 0x20b4461c8c307a5 0x126408d881c9193 0xc7e18f831d0fe6 0xc6408c8081017d)))) (q (q (q (w 0xb4c1cc47f3863a 0x144c141831e8733 0x19842ee84c90fc6 0xa0c18e48cb865a) (w 0x177419688cb0916 0x233625b86649197 0x19ca467c09f0fe1 0x199428988d18966)) (q (w 0x13542e1839291a7 0x197c02080e691ab 0x7ec0fc824f0ffe 0x232c1f082110426) (w 0x19842ee8513063e 0x93e26588d3016e 0x234a18fc8d10cc9 0x93e28f824f065a))) (q (q (w 0x199a132c2650509 0x19c427b851f0ede 0x762330c24f0c12 0x19a4465c42706b6) (w 0x189c33886730bb6 0x234e258866a91a3 0x189c01f88d107e6 0xc94265824f0c12)) (q (w 0x199c27b85130ce6 0x234a468c6650a3e 0xc9426588d107f6 0x234633285130ce6) (w 0x234e2138441111d 0x198646886610cc5 0x1984468c51d0cd9 0x235e1fd83ec8cc3)))))))) (q (q (q (q (q (q (q (w 0x1ca246cc42b0ce1 0x172c2c68729824a 0x182427b88d909ae 0x199c28e866d049e) (w 0x1984187851f100a 0x1de2127c6710a26 0x170c26c466185a6 0xe5e1cb84d8900b)) (q (w 0x93a3bec3550ef9 0x13ec26b424f8942 0x12741fe84c691b7 0xfec3c388c091bb) (w 0x1f6e3ed84de8f0f 0x1da2458c49d1161 0x1d7427984930232 0x8ec3c1847311bf))) (q (q (w 0x22dc04c87d891c3 0x64c42e45dd8bba 0x12cc33985dd10fe 0x7cc38f88250cca) (w 0x177612788290942 0x14b4134809105f1 0x177433187e90b36 0x22c43348671084e)) (q (w 0xd54384485d849e 0x182419a86670e13 0x1fa42cd852d10ba 0x19a421385dd0cc6) (w 0x128426486711162 0x7743ed459b849e 0xd542cd86270bbb 0x1c7c33182d30a12)))) (q (q (q (w 0x93c26483350cce 0x19c421586710942 0xd743f284de90bb 0x22de46c86710fcb) (w 0x238e169835b0fb5 0x22dc331832f0cce 0x93c25084c90ce2 0x16b441c48b791b2)) (q (w 0x19cc3f1823b0e5e 0x22dc28484fb0cce 0x19c443f808903ba 0x166c313885d0942) (w 0x16b6127873b0cda 0xd74472c0910fcd 0x199c197866311cf 0x132433888e98a12))) (q (q (w 0x217430484a1049e 0xb4c3ed48eb91b2 0xcbc185866706a2 0x2444568663010a) (w 0x19c447588b70112 0x182412784a10992 0x189c0ee88d910ba 0x5741e7865f0b36)) (q (w 0x20a439d85ad02aa 0x198a2d6c66d049e 0x1324338832f10f2 0x1f7232fc24f0942) (w 0x197c33387db85a6 0x23a42cd86270ce2 0x132433885ad0cd2 0x217430484a1049e))))) (q (q (q (q (w 0x221a2cdc66d11b2 0xd543dd857f0e22 0x199419286630122 0x12842648671096e) (w 0xfdc33587230c4e 0x166c46e86691052 0x21ec17c45ad849e 0x9f41348091050e)) (q (w 0x1f8c19786650cc6 0x132401f85ad0cce 0x19a439186270942 0x166c1fb866b11ba) (w 0x23322d6c24f1052 0x19ac2d68609065a 0x20a4264859b07ee 0x1cf2127c24f0942))) (q (q (w 0x190a1b8c37706e2 0x1c7a2cdc24f0976 0xff426645ad8a26 0x1d9a42ec51b0cbf) (w 0x1474266487987e6 0x22de28f839490f7 0x1994466c32d0729 0x1de2474c51f0b36)) (q (w 0x19aa475c4d50e62 0x93c32183f30972 0x166c332832d0996 0xb4c21385dc91db) (w 0xd6c476866909ee 0x182447486670ce2 0xcb41ca84a111a2 0x166e304859b0cca)))) (q (q (q (w 0xccc33387090cc5 0x1de2384c671066a 0x19b433382d311b2 0x19aa3bcc51d0a3e) (w 0x1324265877907f6 0x1c2426447798942 0xc7a384c4c70802 0x10043b3431f865a)) (q (w 0x13ec45c84cc8ecf 0x1de245cc67109ee 0x21ea3bcc5c90a6e 0xc7c46c866d0806) (w 0x21ec3bc84d690f7 0x19c4339831f1172 0x1de62878722863f 0x1c24334875b0fd1))) (q (q (w 0x236428984010cc6 0x1de4336887d0b5a 0xa1218fc31f0942 0x189a384c3c3108a) (w 0xc7e304859b063e 0xe522cdc50f098d 0xcfc1c646098a26 0x1ccc3f98119060e)) (q (w 0xb94192849f114e 0xef40e5817c8eb7 0x11343c287f507da 0x93c25c8642908b) (w 0x9a4048857a90f7 0x19b446586728af7 0x19a427b851d0a26 0x19c42ed88790992)))))) (q (q (q (q (q (w 0x199401f87e30cce 0x22e618f887b0cd6 0x19b433485090f3d 0xc7c33883f707e6) (w 0x762334c87b0cd6 0x1474339866d11b2 0x19a4263887d09ee 0x22e4192866306aa)) (q (w 0x176c3f18667007e 0x1284332831f0ce2 0x5940b1871283b3 0x190c25d81d882c7) (w 0xa0c3ad4165849e 0x2094265851307f6 0xbda0ecc49f064a 0x6c024431f86ba))) (q (q (w 0x93c25a86428bb7 0x190e3468468849f 0x135a331c49f1169 0x21ec3354665884a) (w 0x19cc28984a11182 0x59612781650c4e 0x2292127c3250995 0xfc43fc462782de)) (q (w 0x111c1dd83e88ccf 0x19b60f5819c8cd3 0x19c6074811101c9 0x1a3622a823d09dd) (w 0x1d8a389c35309b1 0xc9c399475b8fde 0x2cc109479f816e 0x78c3ff806d0ff3)))) (q (q (q (w 0xb4c1c9487b83d2 0xb2c3fe83209173 0xe4a3fec2c70592 0x213446047358e6a) (w 0x9741f5484d82e6 0x232e1da815b02a6 0xeec10684e508b1 0x7ec3e348d1892e)) (q (w 0x23443c584588f8f 0x73c2728211010a 0xe5a042c1fb041a 0x1cc0cf44e586b6) (w 0x1284426478b833a 0x1b9427d86e0909b 0x7e412e48d18dce 0x38c00c80e691b3))) (q (q (w 0x23b602580e691d3 0x23be0fc81790421 0x23c61dd844707dd 0x13c2479c0b9041d) (w 0x1b43b98255022a 0xb2c16484ec91eb 0x1ffc479806c91ef 0x1c842b448f383f6)) (q (w 0x23e628e86c68ad3 0x1bfa47dc51d0dc1 0xf1247ec5130a3a 0x144c41448ff884e) (w 0x8f422884ee9203 0xd7421687e69207 0x225447f49058122 0xc0c04c825a912b))))) (q (q (q (q (w 0x147436a48ff860e 0x242628e86fc920f 0x163a3f2c0910fc9 0x1212485c15102ae) (w 0x56c0d1490d856e 0x24460b98210921f 0x244e263848709e1 0x245617480810615)) (q (w 0x126a3d5c1f90f55 0x6c0d04917882e 0x5141024919833a 0x5bc120820c9237) (w 0xe6c2e184de8483 0x8421cdc12506b6 0x9e248ec02f0062 0x247e1848307056a))) (q (q (w 0x98c1a887610785 0x97a490c309060e 0x812491c15102ae 0x249617489230932) (w 0x249e1aa87610fd1 0x1134140831109d9 0x8bc26e43118fea 0xb4c284839a845f)) (q (w 0xbc01882129253 0x24b625c865a9257 0x1b0a3b7c5090edd 0x109c494492f91ce) (w 0x24ce25c86569263 0xd5449ac269045d 0x24e62758254926f 0x1c8a2edc5db0339)))) (q (q (q (w 0xc54140493b8a3a 0xc563c381730066 0x1e1e10881170419 0x9b6133826d0a49) (w 0xc82127c49f049d 0x1f6249ec2ed0176 0x2443df47d9801e 0x4941ab87490f7f)) (q (w 0x24fe20784368e93 0x25060f480430345 0x67e3c58049033d 0x250e3ff881d00d9) (w 0x251603180490ea1 0x2322140c0330501 0xf9c34c829b081e 0x247424a48c9876a))) (q (q (w 0x251400d819c892b 0x78e3a8816f03c6 0x13523a8c3f51155 0x7a441148ab8e42) (w 0x1d460b987509047 0x1b5a4a2c1fb0b5d 0xb8a4a3c6c905ca 0x442c74949855e)) (q (w 0x12a4a5c6bd0026 0x253607180e500e2 0x18402380c501cd 0x25462158928929f) (w 0x137a4a9c59909b9 0x100c26649558a12 0x25660ab820492af 0x70c0c0495b8136))))))) (q (q (q (q (q (q (w 0x1e4e02287930346 0x252a4aec08101cd 0x19ba4a5c6bd0012 0xcc141466f82ca) (w 0x19d635a86748507 0x21fa416c49d1059 0x1284265495f8942 0x23ee28f88fa92c3)) (q (w 0x14e22f4c5e91011 0xed43e7402b8056 0x1f3e28b89028a73 0x1f62481c471127d) (w 0xfd446547d9801a 0x225627d88949197 0x21b23a9c91d0ea5 0x128c26d486d8d76))) (q (q (w 0x23ce00588f289b7 0x226247fc4a711fd 0x9c054496389f6 0xa601481628153) (w 0x9b20b1c2c106e1 0x11ec470426d84ae 0xdc624e88c88583 0x173a23dc8f711e9)) (q (w 0x127431545cf90ce 0x1a560a786948c57 0x2fa433c04701c1 0x1fcc08c891f000a) (w 0x216a3f9c2e50e5a 0x5f2464c4350866 0x123c1de875d0d1a 0x22d21f6c3ed07ce)))) (q (q (q (w 0x134a346c49f0a3e 0x22d642982a30542 0x24d2470c43307a9 0x87431248f5885a) (w 0x43e0fa810e926b 0xc824b2c35505e9 0xacc23f49678506 0x9a434a49698906)) (q (w 0x169e2d384608d2b 0x153e25f854f0d09 0x22ae25f88ab0b65 0x2302144c03d0511) (w 0xcb4140496b8942 0xf2e21383ca92db 0x1c024b7c4fd11a1 0x25c637686fb084e))) (q (q (w 0x25bc37f850911a1 0x25be127828091a3 0x25ce1ff81590cd9 0xdb616382cb06d9) (w 0x25d635681730c95 0x25de28b84a90d79 0x1ab24bcc09f09b5 0x12a425586bd0cce)) (q (w 0x12bc4ba497b858e 0x8ec27949758956 0xa541e0843892fb 0x1e64354497f853e) (w 0x20324bfc6b112fe 0x25ec358480d8262 0x10e24bdc97f0d6a 0x25ee4bd829f052a))))) (q (q (q (q (w 0x25fe16482cb12f9 0x1ff4247820b07dd 0x192c35084f311ee 0x12bc25686bd0d5a) (w 0xb2416584a90956 0x1ac44bb820b858e 0x1c3638684be8ffb 0x23de25f84f70415)) (q (w 0xb2c4bbc51712f9 0x12bc325497d8592 0x1ff63fe86b49303 0xb1c165848f07dd) (w 0x261605b83209307 0x11f24c3c93d0d41 0xb1416583fd0a3a 0x26263fe897b0d62))) (q (q (w 0x25f444b84fd0d79 0x147423e84030c5e 0x1ac416582c512f6 0x25f64c486a90ffa) (w 0x25f44c5c4b90c95 0x147423e83f70d5a 0x1ff416582c512f6 0x17fa4bec6b90d62)) (q (w 0xb1c16487e30652 0x1a34424869c8bff 0x2624354814f007e 0x1a8413e84030c5e) (w 0x1ab44be86a50bfe 0x25ec28e847d07ee 0x1ac43fe82cb058a 0x203619a880c8bff)))) (q (q (q (w 0x25f435285ff0c22 0x17fe3fe86b10a3a 0x1cd21b6c3f306d9 0xbca358c26906ae) (w 0x160613484270b02 0xb4c35c85090fb9 0x203435247358bfe 0x92439747fd8e6a)) (q (w 0xeba406c0cb014a 0xb1616282c91016 0x1f8435084b70d59 0x14bc406480b8942) (w 0x9a404882f90b06 0xb1408f868d0d3a 0xfc405836d0d52 0x85c32582c58d1a))) (q (q (w 0x1cd435287fd0c22 0x77441e85908e6b 0x229c35083750732 0xb2401f830d0d3a) (w 0x1a942818735058e 0x25fc35e85ff058a 0xb1435281250942 0xb143fe8610858b)) (q (w 0x229c186869c858b 0x1ae428484bb0d42 0x192c39a82c70592 0x1ff430885ff058a) (w 0xe66331830d8d4a 0xdb42ba87bd0d51 0x12e406786ad0a7a 0x2ac39a8091007e)))))) (q (q (q (q (q (w 0xe6434e82c50c96 0x128418687e10d42 0x17fa162c7fd0c22 0x147c35284f70fb6) (w 0x97a162c2c50d72 0x5540ae830d85d2 0xccc41384db0e72 0xb244c24399813e)) (q (w 0x12b44c34591858e 0xb1c16484af0c96 0x1a8234ec2c50d6a 0x8743088591095a) (w 0xb1435a82190c96 0x5740aa85788b23 0x1cd41e286a88e6b 0x16442458205028a))) (q (q (w 0x10ac26b85c70b2e 0x1ae434e85ff0a0a 0x1ad410c864b03e6 0x141444b4591858a) (w 0xb1435a85ff0e6b 0x9dc1ec47398d72 0x1aa40aa83b9086e 0x15e42ff845d0e72)) (q (w 0x164404f869d0136 0xb1435a821d0c22 0x16441018295053e 0xa5611d84f48407) (w 0x82c35e824b09e9 0x1ad416482cb0952 0x1c8416a420b858a 0x1a9447b85798b66)))) (q (q (q (w 0xa7c269897f0a32 0x1ad435c8505053a 0x82c10185ff058a 0x18bc16286b51302) (w 0x142421389268407 0xa761ad84de8417 0x1af214fc4b10d59 0xdb443e86ad0962)) (q (w 0xb1625082030802 0x68c00c80df0091 0x132c032820504a2 0x6610184a1098e) (w 0x6424b83e7053d 0xb1c165887d0d7a 0x25fc4c540198942 0x1f8c35240658a26))) (q (q (w 0x12cc44786a105a6 0x19435e84fb0882 0x80c00c83fb0d5a 0x1aa42ff84270942) (w 0x19435e4019858a 0xb1435485ff112a 0x13dc3ad4065828a 0x51403286ad12d6)) (q (w 0x17fc21382030032 0x23aa00cc2c50d52 0x19616983550a12 0xa7e00c84a90d69) (w 0xa52162c32712f1 0x12bc356864b1306 0xb2416589750956 0x1af400c86b50406))))) (q (q (q (q (w 0x117a00cc6b9053e 0x1cda101c7e90b8a 0x100c379429587f6 0x123418a429f8dea) (w 0xf22163c8c1099a 0x10a441f42c98f86 0xc561a4849a8597 0x1ba21a4c3fb0995)) (q (w 0x18da1b6c6390ece 0x67a1e4c3fb07e6 0x16461da88cb0f46 0x223a2e2c1d30345) (w 0x8c18345ff884e 0xfd42c846118606 0x1b600c806c8b23 0x1e0a317c0190e4d))) (q (q (w 0x643a9464b8032 0x1a8600c876c8d3b 0x1d52352c0190ee5 0x640e246a98032) (w 0x1ab600c87fe838b 0x42009c0190025 0x6400440118032 0x79600c81e48013)) (q (w 0xb0235ac0190f19 0x644a142c18032 0x1af600c88f28d73 0x1d3a393c01910f5) (w 0x106c0a140198032 0xb943f9831c8e6f 0x1b3c25d8650863b 0x193a39cc325065e)))) (q (q (q (w 0x12ec36a464f896e 0x195425d86d28e9f 0x193e25c864e8ea7 0x1d5636884b70dd1) (w 0x18ca3b6c4b70d9d 0x12dc36a4773896e 0x194c25d86d08f07 0x1ef6268884e8f1b)) (q (w 0x194a3a9c64f0ea5 0x11341f447c38972 0x1fce25b86be8fc3 0x1ff60e982cd0909) (w 0x19423ffc13b02f9 0x12dc36d480b8972 0x147c28986e6901b 0x203640686f89093))) (q (q (w 0x5fa427c7e90db9 0x83c10981f91122 0x21ee11d84f10626 0x2512465c45100d9) (w 0x16cc25f48eb83f2 0x23de0bc849491e7 0x1d72493c3b90935 0x11343ae494388a6)) (q (w 0x4c12d49458a2e 0x9d413882a70022 0x4400985a8854f 0x133c4a149758012) (w 0x23660fd88d89287 0xf5a4bcc2ed0935 0x246446c497b854e 0x236624b817307d6))))))))) (q (q (q (q (q (q (q (q (w 0x246636b84b70de9 0x246425584ad0da5 0x25f640487029233 0xfba4bfc7b10e05) (w 0x206427849818502 0x16424c1c1730476 0x5cc10681fb091a 0x23ac40f85ae930b)) (q (w 0x12c425986d2930f 0xfec141480d901a 0x12c425a86549313 0x3a22bbc5771317) (w 0x1aa4350498d8082 0x1ec23f498f923a 0x168a4c8c47d00f7 0x4c2cf40018002))) (q (q (w 0x1b22d1c0090022 0x38c07480b5008e 0x56c0a985ae9327 0x13441c284ec82a7) (w 0x10d42198674932b 0x266600e891e932f 0x12cc36a499b8612 0xb34145499d8dfe)) (q (w 0x26861608254933f 0x268e096812700d9 0x23ac2d781790419 0x1c9e0b98726934b) (w 0x13ca3b4c0b30ed1 0x95432589a78712 0x268c0bd87569353 0x1e7c04e825c9357)))) (q (q (q (w 0x1c0a04ec0b7064e 0x284429479f9086 0x3c47b48438132 0x26b625986be91ef) (w 0x129c1028157123d 0x5440ab85ae935f 0xdc61f983709363 0x12a45cc5031171)) (q (w 0x2542eb49b380c2 0x26ce00d89b2936b 0x26de04a809b0b5d 0x1afa025c01b0095) (w 0x22724dcc6d70666 0x97c2ef482f905e 0x227604d82048bbf 0x26ee0a881570bad))) (q (q (w 0x26f60a881570ba9 0x39407180710d39 0x7940d04071816e 0x2c4072469d8806) (w 0x96c18449bf812a 0x256c01781511246 0x27c25380e5040a 0x248e29985b881cb)) (q (w 0xc3448f4287850e 0x129c102815102b2 0xc36022802d013e 0x7cc18689bf01c9) (w 0x247c012830892b7 0x1c09d862a937f 0x27061da888507d6 0xfac1f3813b1105))))) (q (q (q (q (w 0x27061f989c09107 0x270e0aa815d0b41 0x27160aa815d0b5d 0x9924e3c2811381) (w 0xdd445c42658056 0x27260b683ea9173 0x26ba069c0d3118d 0xba44d7c20502b2)) (q (w 0x39604f830d01ca 0x1e4a186c4a71249 0x25410247938802 0x1c3c9492583ee) (w 0x272e24b82048f27 0x27261fd83bd1391 0x1d22163c3fb058d 0x2ec18d474985a6))) (q (q (w 0x5543bb49cd85da 0x273e4d8863c8eef 0x27460aa815d0029 0xf2a4e9c161030d) (w 0xf2e13484271126 0x261a449c04701d1 0x4e40b449d58f56 0x5a619a885c8273)) (q (w 0x34242ec1d308fd 0x2f40364215842a 0x7cc08740bd805e 0xa5624f8294821f) (w 0x219a3bbc4a50eed 0x128c17d4867825a 0x23de0fc88f685f7 0x22b24ebc4fd05a9)))) (q (q (q (w 0x8742a748ad8942 0x210e25388428a9f 0x26a204ec2e50139 0x129c4d749a98a2e) (w 0x56e0ad8792935f 0x812072c4a701c9 0x198a3c9c09b02ba 0x11448f451b8a36)) (q (w 0x2766012825a8cc7 0x1d6a470c3b711c1 0xcfc069475b885a 0xb9445388330532) (w 0xc72419c49f064a 0x524edc49f064a 0x23fa4eec0a10132 0x1d417146118c22))) (q (q (w 0x28404c85d493bf 0x278e21a83d293c3 0x28404c826107ad 0x132c0ac895f05fe) (w 0x8124f2c49d0802 0x109414949e7894e 0x2642d742938862 0x1f644f244258142)) (q (w 0x1f6607582248b5f 0xf524f2c1f30f71 0x69c11148c39186 0x1b5c3bc8632834f) (w 0x19ec2f3873c93d3 0x27ae252860c8bcf 0x232a4f6c0910ef9 0x145427884ef0706)))))) (q (q (q (q (q (w 0xdfc24889669197 0x179e34f85e692cf 0x166a3fac3f70fe9 0xe1c27849ef87ee) (w 0x232e35488ca870f 0x259c27984510179 0xc7a05ec37f0d52 0x1aa62ba831f8122)) (q (w 0x1ba24b3c4a10e01 0x129437649f1894a 0x14f406849f38942 0x226e191889a93eb) (w 0x27de36083250d9d 0x197c262828313b5 0x278a32fc49f064a 0x7ec40f49db854e))) (q (q (w 0x1d9c4c4831c903f 0xc76192849f049e 0x121232fc50f0cbd 0x4f410649e3886a) (w 0x124c120413d8276 0x1dfc099862f1196 0xffc0d1462f83d6 0x133c46248cb82b2)) (q (w 0x27e608880c0918b 0x97a4acc1f312b1 0x247a4fdc15d02aa 0xa9421c49fd8666) (w 0x7540da49ff8532 0x1a0438a8a01834a 0x13742e685470aae 0x4941ad8715885a)))) (q (q (q (w 0x281619687669407 0x137a3bac1f30ee9 0x240c0d14a078856 0x10ac44c427384e6) (w 0x248617289209207 0x1832504c4b311f9 0x16644434a0b8772 0x24e049826a8b33)) (q (w 0x211a135c1f31069 0xb243cd483584fa 0x14b417a42c984d2 0xd7426a85cb0122) (w 0x7260e4841c8a5b 0x10561df84150285 0x211e06a80811141 0x2286267891709dd))) (q (q (w 0x245e0fb8099135d 0x16b437f84b10de5 0x283e39089d6941b 0x16b437f84b3120d) (w 0x7412980e89423 0xb9404f8309123e 0x127c50688791422 0x2836363871f0666)) (q (w 0x221c4a9c42d12a5 0x284e28e871e9423 0x14741fb844d07d9 0x24ac06c89a0942b) (w 0x182428e823b0e5e 0x24ac25d864c9257 0x18242cd832d0d7e 0x23b647488ec9257))))) (q (q (q (q (w 0x1b341ca832d1359 0x284c28e84a11256 0x3b429f492b941a 0x14fe112822301d6) (w 0x9d40ae89cb0bc9 0x2c410749a1894e 0x142450349ad8476 0x8ec4f249cb86b6)) (q (w 0xfe446c87d0941b 0x51c0a6852491b3 0x5361da87ae828f 0x221a3d7c72109b9) (w 0x10d40044a138b2a 0x144c2784a178866 0x1e6450886e89433 0x286e4a8835b0de6))) (q (q (w 0x1c7c1cc851d080d 0x18e450d861b104e 0x256a413c6f70be6 0x24c414f495b8666) (w 0x60c25e896106da 0x1bca14fc95b0c36 0x16bc37489310fbe 0x256c30d829f064a)) (q (w 0x12842f986f7104e 0x1e6447a86e8853f 0x209e28487da8b5f 0x18e41ab85af0de6) (w 0x8ce11987d892b7 0xdb60c188f506d9 0x1be437485131161 0xcb436984b30b02)))) (q (q (q (w 0x14241b6876f0c36 0xd5c4ad87df0de6 0x128414f86c50dee 0x1f9c21586f2853f) (w 0x24437b835d0b5e 0xa7c36f83350c36 0x1b7c250851f0992 0x1a34362436d853e)) (q (w 0xa7e14f86df06da 0x3c058882f041d 0x284c479436d83e6 0x16044e186e88b03) (w 0x1bd450687b08d1b 0x141c27247d9853e 0x1be444d86df024a 0xa0c396836f0952))) (q (q (w 0x1bd437b87d90c36 0x53c501482f853e 0x168405089589137 0x87411d86390f56) (w 0x24f43d084a912fe 0xe5c2e3836f0b6a 0x49414184a705aa 0x1bd428387d90c36)) (q (w 0xc8c36f835b053e 0x20ac3d0c6f7105e 0x22a430d482b8fb2 0x20be3d086c50fb2) (w 0x1be436f862f0de5 0x20bc27c85070a0a 0x18be14f86f50be6 0x13bc36f80bd0de5))))))) (q (q (q (q (q (q (w 0x17cc27b85070a0a 0x18c0e688a9017b 0x1be411d88a502fe 0x20ac37b862f0952) (w 0x1f6430d87a10d8a 0x1be2415c29f0dea 0x18c0e684a9017a 0x18e40bf821d0d1a)) (q (w 0x207c09e85a102ae 0x1bd43ec861b114a 0x1bdc0f98205053e 0x12a437c40bd9056) (w 0xa7c37a80bd0476 0x1bd411d87b0817b 0x18bc37b45a1853e 0x1bcc28b84ee8c5f))) (q (q (w 0x73425487eb0df2 0x1bdc4f8848702fe 0x8742d088a5017a 0xa7c37a862f0c72) (w 0x1c52346c7d90c36 0x192c3bf811f029e 0x12a43f586f90de6 0x17cc2f8809106ba)) (q (w 0x1e8436286ab0d0e 0x1bd410e81f3103a 0x19ac09b861b053e 0x18bc3ec86390d1a) (w 0x2f437b85a113e2 0x10e205ec29f1232 0x101c26341378bd6 0x4260918108853f)))) (q (q (q (w 0x1e64203c4af0de9 0x24ec31c45a18dd2 0x1f342d045eb842e 0x16863ef86390bd6) (w 0x168436288250ea5 0x1b122d0c6550a3a 0x1ba421688e70a36 0x12842d086df0f32)) (q (w 0x195420386f7017a 0x12bc32a4407817a 0x1edc369451b817a 0xccc2d786c48b43) (w 0x1bd4250851d0992 0x186c37b835b0a36 0xd7447a45af880e 0x5a4374892b0bd7))) (q (q (w 0x186c22e86f70dea 0x12bc2d786df080e 0x262a0b4c0bd0caa 0x1dbc3624407817a) (w 0x22042d088250c36 0x146c37a84a10a26 0x1bdc36984070df2 0x195425d81690de6)) (q (w 0x1ac09a40bd817a 0x10ac323416980c6 0x146e0fb8744880f 0xc1a1ccc3990e3d) (w 0x243a2d0c2e5064e 0x3643ac45af808a 0x73c22d40d99346 0xc087891c839f))))) (q (q (q (q (w 0x87425f410f8bb2 0xcfc04f85a08bb3 0x17c601f879a8b43 0x34230dc4af021d) (w 0xffc242462f81fa 0xb43a1463983d6 0x186c2fd84030062 0x195625c810e805b)) (q (w 0x2352335c4b90179 0x19aa343c3550856 0x186c2fd866b92d6 0x186c2fd851f021e) (w 0x186c48085fa8d1b 0xc1604f83048d57 0x60c25c89c10be5 0x17ec08782070066))) (q (q (w 0x1cec05e45f38c36 0x102e1ed840a8d8b 0x2f21fbc3f70179 0x1c2c05e43f187e2) (w 0xa0e1ed82828da7 0x116a202c3db0809 0xed405e445b87b6 0xeee1dd80bc876b)) (q (w 0x2f21f1c3e30179 0xf9c05e444d889a 0xfae1f580bc87cf 0x2f21f4c3e90179) (w 0xf6c0c043ef87de 0x115e1ed84568303 0x10220bfc3db02fd 0xfec05e440987b6)))) (q (q (q (w 0xfd61fa80bc87f7 0x2f21fcc3f90179 0xf7405e43f387e6 0x5ce0b980bc87bb) (w 0x2f21dec3bd0179 0x114c05e4447888e 0x115622a80bc88a7 0x2f21efc3df0179)) (q (w 0x5e405e444f889e 0x5b60b680bc82f3 0x2f21f0c3e10179 0x5c405e43e587ca) (w 0x5ee0bd80bc82e3 0x2f20bbc1770179 0x74405e46df8e82 0x1a4634880bc83a3))) (q (q (w 0x2f2374c86f0179 0x203c05e46f3905a 0x1bde1ed88ac8deb 0x2f235ac6b50179) (w 0x199c05e46f9910a 0x1c2e43c80bc8ccf 0x2f238ac8c10179 0x14e405e473b91ae)) (q (w 0x19a633480bc8a73 0x2f234cc6990179 0x211405e47418f0a 0x1d1642680bc8e87) (w 0x2f2188c3110179 0x18ac05e4085810a 0x1d4e47880bc8c57 0x2f23c2c96b0179)))))) (q (q (q (q (q (w 0x164405e43ed87da 0xb1e16380bc8b23 0x2f21e4c3c90179 0x260405e4295852a) (w 0x1e864a280bc8f37 0x2f23d8c9a50179 0x250c05e476b8ed6 0x1f664c180bc8f9b)) (q (w 0x2f23f5c3db10f5 0xf6c406480f9356 0x15de1ed8576901b 0x2f2415c3db12fd) (w 0xf6c48c482d930a 0x211647b80bc905f 0x1d52393c7270179 0x23bc05e475587b6))) (q (q (w 0x21be4e080bc909b 0x2f21b8c3710179 0x220c05e4879938e 0x56e1ed815a90f7) (w 0x2f2440c9c90179 0xd2405e47518ea2 0x1f463e880bc8693 0x2f2441c9110179)) (q (w 0x1e3c05e44c5898a 0x1fd63fa80bc8f1f 0x2f2442c9ef0179 0x285405e47e18fc2) (w 0x230646c80bc915b 0x2f2462c8c50179 0xf6c135414d829a 0x2f633b80bc84d7)))) (q (q (q (w 0xa7a1b6c3db06d9 0xf6c0e3429f87b6 0x73e1ed81ce838f 0x22dc1edc61b0bf5) (w 0x85c2bd859e8bf7 0x1a342c285f3007e 0x16a43a385b70156 0x17ec194832f066a)) (q (w 0x17c00680030016 0xf6c087806900ce 0x167c3cc83da8b6f 0x167e001800d0016) (w 0x23d42cf88270029 0xc00585d50b7e 0x17541ab85b7001a 0x34001800b0b6e))) (q (q (w 0x17c03480670e8e 0x3400580030b0a 0xbc1928732802b 0x16a2017c3db0066) (w 0x54087802f0976 0xe006800b0006 0xfac20b86ab08b1 0xcc01883fb0e76)) (q (w 0xc01683db00d2 0x8f427940038caa 0x774230400b88a2 0x14742618698801b) (w 0x9e01380ac802b 0x12741da83f307ad 0x12bc0f98656805b 0xc60e1817c805f))))) (q (q (q (q (w 0x192a019c00300d9 0xc3c0405f8006 0x1a600186a080cf 0x712036c0030d49) (w 0xc35640ad8006 0x7160018296821f 0xa8a12fc00304bd 0xc15042978006)) (q (w 0x98600182608543 0x214a12dc00304b5 0xc26d42a38006 0x79600181e487b7) (w 0xb02230c0030d69 0xc0ec42c18006 0x11ee001847a83b3 0xc4226dc0030d71))) (q (q (w 0xc47f43118006 0x167e00188b48b0b 0xb1200cc0030031 0xc42142c58006) (w 0x17ce00189a88b6f 0x264a2fdc003101d 0xc4d1461b8006 0x195600187268c97)) (q (w 0x1a722efc0030bbd 0xc18646778006 0x18460018610861b 0x27ea346c00313b1) (w 0xc1cc46998006 0xe00180d88733 0x36637d892b0c39 0xca34ec49d0fa9)))) (q (q (q (w 0x27c071407780ee 0x93c4c487328d43 0x1fec37e46a5864a 0xe342d081d88d57) (w 0x1a9430481191066 0x129c19288a70fc6 0xc9412787671312 0x29e05380ce83b3)) (q (w 0x14b2006c43b0019 0x622d0c42704d2 0x952352c24d0ff2 0x11c08746ad821e) (w 0xa041f546b59182 0xef40fc849a8d73 0x4b411b80688e4f 0x1a2399c4990c96))) (q (q (w 0x11c0734747821e 0x14fe0d3853e8f03 0xe1e03683870065 0x2504411818107f1) (w 0x1f5622684ec8303 0x1f023c9c1f30f25 0x7dc2ea47e39176 0x12c4373480f83ea)) (q (w 0x1b9c258870a9047 0xc943b648338c12 0x812429c8331087 0x1be401681f505fe) (w 0xc9414084a110f6 0x52453c3b507e6 0xbea45ac4e30832 0x229a17dc2e90d32)))))))) (q (q (q (q (q (q (q (w 0x126c0f9880f0f22 0xf9c36288b505f6 0xa0442983f3076a 0x20ce2508833064a) (w 0x1942429c1f30e71 0x61c10b8161092a 0x229e01f80c70bee 0x3fc0d280a90195)) (q (w 0x6d40dc81490202 0x16543d785430d02 0x229c2a585510aaa 0x1400b81dd02ca) (w 0x1b84213867f0d46 0x8140a2803f0dca 0x2784102815f0942 0x18d441986dd0942))) (q (q (w 0x5c4228738802f 0x27dc06383f707f6 0x2a6429832505e2 0xf9c2a6843b0b4d) (w 0x5c00783bd114e 0xa0417889f70dc2 0x1b942168853064a 0x20cc36e8635029e)) (q (w 0x128405484c709ee 0x5c22e88fa802f 0x5e05484a1098e 0x5c0ee88fb098d) (w 0x5e31a80a90942 0x278410281450eb5 0x5c3c2888109ee 0x1b94192828110a6)))) (q (q (q (w 0x5e41986dd0942 0x1d6a054c4a10691 0x53c37284c909ee 0x18d425088330dba) (w 0x208a00bc0170152 0x5c42180170c12 0x3fe2f586e4802f 0x59600b81018d82)) (q (w 0x1f7c37088d10b41 0x18320dac6c10dca 0x21f441141b98802 0x59436e84a10802) (w 0x98c296454d8c6a 0x13dc0ac842b005a 0x18d42a6878511f6 0x154637280170d82))) (q (q (w 0x144c2a881b50db9 0x128431a854d0f0a 0xd7411741b5802e 0x23ec05e422f84d2) (w 0x7744b1454d8dc2 0x212447d84410856 0x23920dac1b50dca 0x1b942a8c35d0856)) (q (w 0x1b822aac0170d82 0x59436e855511ba 0x13dc45441b5836a 0x59436e81b50d8a) (w 0x5e37280170d82 0x21bc058824b0e5d 0x1c2c362839912da 0x9aa0b2c0170c2e))))) (q (q (q (q (w 0x17540b2880b0162 0x5c30b815902ba 0x1b843b680bc82cb 0x185c25088fb0f6e) (w 0x212414f41b5802e 0x185c4d689bc84d7 0x194413581fd002e 0x128444a86e70972)) (q (w 0x1b940da845d028a 0x1b02135c1650dba 0x155637285ad0bd6 0x1b942d0c4fb112d) (w 0x5c2aa86168b4f 0x6d431a85a70dce 0xf2a2aac1650dba 0xa543c286c109ee))) (q (q (w 0x1b740da826b0aaa 0x185c372814502ca 0x8bc3604165802e 0x109c00b86170666) (w 0x11431a41b58dca 0x212412985a701d2 0x175404d81b5072a 0x185c0b284a1124a)) (q (w 0x9cc1f341b5802e 0x11434e8281029a 0x56e502815b0802 0x202c385896d10dd) (w 0x1b741cc849702b6 0x26c4af889d036a 0x185c25089250baa 0x2f20adc165002e)))) (q (q (q (w 0x56c37088fb1016 0x24942ea809b12be 0x5c30b84a102ca 0x23ec3db876c82b7) (w 0x59600b86170942 0x171c46d887d0dcd 0x12843e487e90b2e 0x1b74213845d0306)) (q (w 0x1f9a0dac1650dca 0xd7404481650856 0x7d40da8155040a 0x6d637284a102b6) (w 0x1b7444a88490e3d 0x27c102814502aa 0x1b940b281b50d82 0x7d400b86170942))) (q (q (w 0x109c3f6416582b6 0x6d636086e50dba 0x1c0da83b90371 0x26f4102809f0112) (w 0x7d400781650c6a 0x5c30b84a102b6 0x133406f8770836b 0x6d437088fb0806)) (q (w 0x59431a89bd040a 0x3c00b86170942 0x15320b2c15b03ea 0x1c7c08041b58942) (w 0x185c0b286c50dba 0x5543154101802e 0x1c17880ff0dba 0x3207fc16502b6)))))) (q (q (q (q (q (w 0xa0450983ef0b4a 0x1b7409d82e5084e 0xe64102891f0c6a 0x1b0404f833301ca) (w 0x6d408084f701fe 0x1c0fa8165077a 0x185c25086e502b6 0x1a34184400d802e)) (q (w 0xfc41da87e0802f 0x1c2c4b6837081cb 0x982080c29501ff 0x12243fa415b8772) (w 0x43c1074165817a 0x1b9a0dac1f310ce 0x7cc43581b98952 0x1b3a135c00d0dc6))) (q (q (w 0x1b8c13580b7095a 0x135c372426b801a 0xee60e187fe84e7 0x3941da86f507aa) (w 0xf2e4ca828081cb 0x224a2a6c4dd0dc9 0x12bc3284555825a 0x34371826b0b4f)) (q (w 0x160610e858084d7 0x9ac30b821d0f29 0x1b8c37285050856 0x204c10645d5801a) (w 0x86c0b684a90ca2 0x171c2da84bf0956 0x10ac135861709ae 0x1b8c0fa86e50a0a)))) (q (q (q (w 0x1b842ea8635001a 0x19fe0f985a68bab 0x81234ec00d0dc6 0x1754351c4a713c2) (w 0xd7445545d58d3a 0x141421585d50d82 0x1b9400686e30dc2 0x1f443c5810e8bab)) (q (w 0x8ec0dc473982e6 0x1a7400686e30fa2 0x86c31a86510956 0x9ac30b85d5043a) (w 0x153a0dcc00d0dc6 0x185c0dc814503ba 0x34371850504d6 0x153e31a86e10dca))) (q (q (w 0x56436e87ef04e5 0x14140dc81450a9e 0x1b8c37286e10856 0x19fc10241b9801a) (w 0x171c2cb83c5028a 0x129c00686e304e6 0x8ec18b84f284e7 0x145c22681f310d6)) (q (w 0x1b9c33386cf0ca2 0x12a425584ad095e 0x153e0dc800d0dc6 0x278413985d58dba) (w 0x178c18986ce84e7 0x11343d084ad09e6 0x1b8c0af84ab004a 0x21ac4f081b9001a))))) (q (q (q (q (w 0x178e0f986a30476 0x228403c81370909 0x26f40c9877f0d7a 0x178c0f58241061a) (w 0x7cc11d86a3041a 0x169c4f084a70372 0x1b8c27c86e709ee 0x9cc2a786e5001a)) (q (w 0x7d40a88204826f 0x9ce0bc885e8483 0x3437184ab0b4e 0x12a43714137826e) (w 0xfe4336454f801a 0x1b9a2f1c15102da 0x83209bc1370a9e 0x10b42ea454f82fe))) (q (q (w 0x153209bc6e5026e 0x175636e842d1112 0x4dc360835d02b2 0x60423d46518dca) (w 0x12a437385170f9e 0x814249880f03e6 0x1b8c0f582410ca2 0x17520c0c00d0372)) (q (w 0x11ee0dc86e507e2 0x169e00685a70dc5 0x5a60e181690efd 0x134408c83170715) (w 0x1e843a0831789e6 0x5a40bf844d08f6 0x21ac43f813d041a 0x145c2d381f30476)))) (q (q (q (w 0x1b94254835d0dce 0x60409b86c10372 0x5a600686e304d6 0x171c372835d0a99) (w 0x10b409b86c10b2e 0x5a425286dd0dca 0x10b409b86c1109e 0x1b940b484a50dba)) (q (w 0x1c841ae84dc82d3 0x1f1c11b817e8303 0x3425586e28a9b 0x8ec18b83ec8bab) (w 0x145c22687a110d6 0xd7423d84a90dce 0x6e437181f302e6 0x175400681370d82))) (q (q (w 0x19b209bc5a70dca 0x2040dc83f9137a 0x169c2ea81f30422 0x18d2040c169026e) (w 0x1b9c27c80810f4a 0x834108823b014a 0x1b9409b85a703e6 0x9ac30b800d0dc6)) (q (w 0x812006c1690112 0x13441c34081813e 0x5a635a86d2826f 0x952042c0850e75) (w 0x1aba0dcc5130476 0x25b4266426b8a12 0x5961fb850f02ca 0x15ca18bc9230509))))))) (q (q (q (q (q (q (w 0xe1e00980110012 0x321f6c5110019 0xca4006432f865e 0x11ee28c800c8653) (w 0x32288c51f0019 0xcc40064335866a 0x1466290800c8663 0x3228ac5150019)) (q (w 0xb64006436386c6 0xdfe1bf800c85b3 0x321bec37d0019 0xe0400643838706) (w 0xe761ce800c8703 0x321cfc39f0019 0xb7c00643a38746 0xb6e16d800c85bf))) (q (q (w 0x321d4c3a90019 0xe9c00643a5874a 0xcae195800c874f 0x32191c3230019) (w 0x4c400643a18742 0xd861b0800c8263 0x321bdc37b0019 0x4a4006412b8256)) (q (w 0x4ce099800c8253 0x32097c12f0019 0xeac00643b38766 0xeb61d6800c8757) (w 0x321d7c3af0019 0xe441b3400d8762 0xe2e1c8838a86cf 0xb821c6c3910719)))) (q (q (q (w 0xe4419c42e18722 0xd961c883648673 0x4d21b4c39106d1 0xe4419d41358722) (w 0xcde1c883368677 0x2a1c8c4b11055 0x13ec2a2400b8a2e 0x147e14c89da8763)) (q (w 0x39200ac5130029 0x113c24140e587e2 0x4cc290c03300be 0x15161d583b3022a) (w 0x13222d3c37f0bcd 0xc5c25f45d58652 0x21c218bc2bf057a 0x2094359461786fe))) (q (q (w 0xeb403c83aa8c6b 0x3a41b189de8ca3 0x4c404f83ad001a 0x18b43ec86488cff) (w 0x19fc307821d0436 0x231233fc6350646 0xd842b9838703ea 0xc0c050809906c6)) (q (w 0x98c18b469d8612 0x12a435d867f0d3a 0x1adc282832305ca 0x1cb414186af0c6a) (w 0xe5218bc4a70646 0x12b434f4635865e 0x1aca18bc3170cff 0xc5e18b869d8c6a))))) (q (q (q (q (w 0x1aca351c32f0991 0xcbc191867f8cfe 0xb641b183aa8d6b 0x34e17280d28757) (w 0x21c42268995070d 0x12a425686bb0bce 0x15c25384c50d66 0xa3c146805b00b2)) (q (w 0xc5c35a83ab0522 0x1c7435943178956 0x15ca18bc6b5062e 0x12a435d44c582aa) (w 0x1b0610e87b28d6b 0x12a425685a70d75 0xa3402d805900ae 0xc5c2d3c291051e))) (q (q (w 0x1b3e09880e2862f 0x1aca18bc3170d39 0x11ec35a469d8a22 0xc5e18b869d0da7) (w 0x183c3e885d90c59 0x1624506823b0b6a 0xd6c0f985070452 0x1aec2f386490d6e)) (q (w 0x12a425584ad095e 0xa3402d805900ae 0xc5c2c4c291051e 0xfdc2ff86ae8dbb) (w 0x1b8635b82c3057a 0x127c25988850d75 0x179a371c6dd0d66 0x16402b86e3049e)))) (q (q (q (w 0xa44147828d00b6 0x17fa371c6dd0d66 0x1adc161c2c3057a 0x1acc37086e28bff) (w 0x1b862ff86af0dba 0x143c25b873f0bcd 0x1abc37084b10d76 0x16c02c80570bfe)) (q (w 0x127c148828f051a 0x18222ffc6dd0d66 0x12c42f386bb064a 0x16c02c8057096e) (w 0x1acc148828f051a 0x93c35946e18dba 0x138c24d424f8dba 0x7cc4b0882905f6))) (q (q (w 0x12cc1f386490d76 0x93c34f82810976 0x219437083b507e6 0x16c02c80570bfe) (w 0x127c148828f051a 0x2f2127c6dd0d66 0x13dc28486af0dc2 0x1b74359849f049e)) (q (w 0xca2127c6b7062e 0x1adc26488dd04d6 0x1a7a135c4f70942 0x131c1f9826b096e) (w 0x1aba135c4f70942 0x12dc38480bd084e 0x1a6c15f82bd04d2 0xc5e25086b7049e)))))) (q (q (q (q (q (w 0xca42ba83550e0d 0xc5c14285e70ad6 0x132413586a704d2 0x16402b82bf057a) (w 0xa44147828d00b6 0x1284127869b0d6e 0x2014114426b89ee 0x1adc127869b06aa)) (q (w 0x2192135c26b0453 0x1a7c25b83170d8a 0x9ac34e84c90652 0xa3402d805900ae) (w 0x128425e8291051e 0x1b4c27b822880af 0x15ca02cc0570d66 0x12940f989ad0f26))) (q (q (w 0x12940ac892480b7 0xfd40ac87388453 0x12a4359426b83e6 0x9cc02d428d80ae) (w 0x874307828d0d76 0x15c359826b0c5a 0x9ce257864880b7 0x16e02b86b300b6)) (q (w 0xf5c011877504e5 0xed41fa81590c1a 0x129412780570d66 0xa360ae84c484e7) (w 0xa3e02b84af0d65 0x12fc2dc8537080d 0x1acc35b82bd0a0a 0x8c43f429180ae)))) (q (q (q (w 0x129412783d70c1a 0x11f422686b4862f 0x1641e88277055e 0x57402b86b3049e) (w 0xa4435783f1062e 0x192402d82730c5a 0x1ad213bc3b5051e 0xe1c177849b09a2)) (q (w 0x9dc3c483d3086a 0x1abc1f88317051a 0xa3c32481f30522 0x129402d82730c5a) (w 0x16e02b86b3076a 0x9ce02b85890d65 0xebc24080ad09e5 0x1aec20f8351089a))) (q (q (w 0x12a42d3870905e6 0xa14139856b0aea 0x1a6c15f82bd04d2 0x16402b86b3049e) (w 0xe1a127c05b0d4e 0x1641bf899510e2 0x9de02b867e80b3 0x9cc16c844d00b1)) (q (w 0x1acc35a8277049e 0x1414161405980ae 0x16c35380590d5e 0x16602b86b30d6e) (w 0x16e26d810f0c4d 0x15c35984ab00b1 0xd341a7849a80af 0x93e1a3831480b3))))) (q (q (q (q (w 0x1ec2139c06b0c05 0x1a1213bc20f0162 0xa3e0ee828d8a96 0x1d440b987c70501) (w 0xaf616c83b28523 0x149a09dc13b02fd 0x15c02e42bf80ae 0xb0e02b853080bb)) (q (w 0x14a218ac0570a69 0x15c2b2431780ae 0xd3602b873c868f 0xa2116c0570459) (w 0x15c136402980ae 0xe1e02b852484db 0x51a149c0570525 0x15c44d414780ae))) (q (q (w 0x15e02b853e898b 0x126a292c3350729 0x24a4351452783e6 0x2842294c42b093e) (w 0x1bc4197853186b6 0x1f7c32087990992 0x14a624f85290dfe 0x40e076808b0205)) (q (w 0x11fc4c881e709b5 0x7cc378843307e2 0x205c50884470db6 0x12ac256880909ee) (w 0x12f41c84535897e 0x14d610e85348a7f 0x15961b183611295 0x15ae25188e112f5)))) (q (q (q (w 0x1464099812b0a41 0x87440b84be8a43 0x107c392883c8ae7 0x24417b87e70b06) (w 0x22922c1c51906ba 0x43c26d858982f6 0x7cc252858305be 0xfc25688090db6)) (q (w 0x15cc1f884a90d9a 0x17622c1c21d0a7e 0x160e2c185a78a0e 0x1b342c184c10de1) (w 0x43c2c444c18952 0x4ac01985839012 0x252a2c4c53f0266 0xdec1a883630a6a))) (q (q (w 0x1b6c191800d0766 0x13dc2608589095a 0x160c26d44c18952 0x1b6c0f984c105be) (w 0x12a429f84ad1012 0x13062d385d90ae6 0x1c447480950bd1 0x20240f9879d016e)) (q (w 0xd2e1a5838c8a6b 0x164252888b0de1 0xd2c49e83e301e6 0x17a41768095010e) (w 0x1ee411c879d0a0e 0x14d419386cd03e6 0x202405b84ab0bf6 0x3821c6c4ad0db6)))))))))) (q (q (q (q (q (w 0x17ec1c6809b0082 0x1b6c0f980b708c2 0x188c25584ad1012 0x26643f840418982) (w 0x27c25389bf01d2 0x14d21f1c2e5071b 0x4c425686db0656 0x10426086230a6b)) (q (w 0x14fe19482808083 0x15ce21984350bc1 0x19322c1c1e50905 0x1fca2c4c16110be) (w 0x145c25085a78baa 0x23744ff45e787ee 0xae41d745e98a2e 0x1b42f0846f0266))) (q (q (w 0x145c50c887109da 0xb7c49c84828bf7 0xe0c02f80330266 0x1f3c28b85e90bf6) (w 0xb7c49c84808bd3 0xe0c02f80330266 0x12e432645fb8a2e 0x17ec50c87d50476)) (q (w 0x179c2f445fb8a2e 0x131a2f4c7cf0bf6 0x17a424385170bce 0x1b0c29886ca8bcf) (w 0x179c201863107fa 0x2f21fec51d1052 0x1b3428e84a10962 0xea435643fd87fa)))) (q (q (q (w 0x7e40bf43a985be 0x18c17045e78426 0x17ee16f800c8bd3 0x19322ffc4ab0d91) (w 0x183e0878603895e 0x160628385810c25 0x12941fa87a30c19 0xca313c3b502b2)) (q (w 0xc62316c12b0266 0xa041f3464986fe 0x1a6e11d86028cff 0x1b3234ec1ff0345) (w 0x1a6e34d869f8952 0x1a8e0f984ab0fa1 0x18c434d84af0c9a 0x1a9e00c82548d37))) (q (q (w 0x1b0c34d87350d95 0x1654165469b8d8e 0x1622356c54b0597 0x1ab43428187042e) (w 0x1b1c361814f007e 0x18c43f987848b13 0xcd430985890d5b 0x1b2425085d50c12)) (q (w 0x77435645898d36 0x128436385d50b12 0x184a2c4c69b0d92 0x12dc35f87b71262) (w 0xb4c3ee86310f0a 0x1b0c36385890a12 0x162634d86c90942 0x18c4356c4b10f09))))) (q (q (q (w 0x1b1c2c486cd0b42 0x1b2c34d86c90d86 0x17fc34dc3fd0b13 0xeb4158800c8bff) (w 0x1ace0f987688d5f 0x7bc096877f0d3d 0x162435ac1f308c2 0x180c2ff869b0d92)) (q (w 0x193235bc69b0d92 0x25a421c84af0f9a 0x160431883f90dea 0x1afa35dc44d0d86) (w 0x4cc1d746d3895a 0x178430782dd1022 0xdfc4ca887109e6 0xb7622686bb0da6))) (q (q (w 0x18c427985810705 0xb7402f81eb047e 0x1b242c486c3089a 0x1adc36585ff0d36) (w 0xb7634d86c90d3e 0x18c42608a0f0b65 0xb6439245818d9a 0xf540a288c30d0a)) (w 0xb741f884a5076a 0x13e426b841f0b02 0x1c842de85530d9a 0x160631884c10b66)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,13540207406371123019780),(1,977381735796056217),(4,128657491853445),(5,140203907596463),(6,9445732883617782431840),(8,128657491853459),(9,128657491853475),(10,77682671442755204014456934),(11,604180029024783586168805687442),(12,11879653534),(19,212945636025510547506212257796),(20,163424709428498568361369796612),(21,3763523139640452431888),(22,1121522214451314790),(23,131953408811120),(24,819752450236145826),(25,11678236816),(27,10330428905398617710597),(32,13873095527012557070377),(36,83572548509828),(37,92370050875529),(38,92369178402948),(43,94903112089221733439029252),(44,1099002568590639259),(45,968374537145360528),(46,1823983139865886726),(47,16174686366),(50,38388006967749042118598741),(51,131403519107230),(52,7010587004609315938448),(54,17114325136),(56,7969961814379671527572),(59,97318457319582),(61,77380144857966264442298513),(64,1098995419013480601),(66,42706500288769013709147721418996342886),(73,1531274456545304581),(78,73752408055811411581018258),(83,84628017358708192061841416),(84,136903694557286),(86,12819243169),(87,66195256380948201331654803),(94,1153058410181042278),(95,819742003801809042),(96,963857191877664914),(97,963870386419859607),(98,963870386419851410),(102,1121524408642084889),(105,73752887702700670920073420),(108,1080929888783466520),(110,10805747849),(114,631423173402934051524570316902),(127,76775977105067478829178982),(128,76775977105067475943497830),(129,10478164997470484111379),(132,10478164978777981067276),(133,1414162720936419351),(135,12819292304),(148,88521357598816),(149,10805829728),(151,88520954880096),(152,10805780576),(153,10805715040),(154,725166411626971233),(155,1153061707037655184),(156,10847144907794861588519),(157,783718705347731559),(158,104465886912675),(160,9224471039422762377379),(163,262470491963644306756775067654),(164,1603340847750127651),(166,9003074083387744747622),(169,9150616477794412150904),(173,125909316288644),(177,2150175607069896720337866078683142),(178,1148554810351624294),(180,8892154899028178575462),(182,92919941062758),(184,96218610196582),(185,100616656707686),(187,96218475946086),(188,100616522457190),(189,100617059360870),(190,819750800968704162),(191,783718705347706983),(192,229256563884117),(207,8560050449808729768068),(211,172627486793763),(218,824251650810232980),(220,1148554806459498656),(223,10920972421984172711972),(224,15704924331),(226,112710814679172),(227,1080995317913362535),(228,75566645439072129009574063),(231,1144045712696664167),(232,71938096822548198619160678),(236,136903627808937),(241,1044935730609332376),(242,132503030800542),(246,3984951634066866995220),(257,38689795687284131366608976),(261,563012082607071317),(266,5679545161552319703692239127650312),(276,125905424031891),(278,14610105065593773359110),(279,68726725320789),(281,172631848869919),(288,134151761322132),(295,1099002568859410610),(301,108312768168068),(302,109412279795844),(303,116009349562500),(304,124805442584708),(306,6652882915760803545168140197675024),(309,125906363687014),(310,32040260867452464355491846),(313,131953274978463),(315,614075690214290367068630876262),(316,125358017388676),(319,179227241136199),(320,1753287),(321,1630311),(323,207262640013320),(324,1477234008789426193),(326,15347943297296510517273),(327,15348200006873317146649),(328,1031424931324387430),(329,1837537374759501890),(330,1121513416546263142),(331,129203489095812),(334,1711438235534458977),(335,77380440032895240313831527),(336,120407396073604),(337,9224471013031261913220),(339,1053968221517553861),(342,128452353245149422426816524),(350,77380144776890474221011040),(351,1783450743219552262),(352,1148550411768488113),(353,1765436344710070278),(354,1031442526463361177),(355,1153058406086811750),(356,255046176605932330364958965768),(357,229255758520361),(362,208915800236129),(363,111225898279994891748900881),(364,132505178579040),(365,114912723607648),(366,140752790913108),(367,132505178087520),(368,114912656490593),(369,131955422757008),(381,1044961022195704019),(386,990910679573102745),(390,117112149713044),(392,633902378359572665281728421990),(394,1805968741356404742),(395,1841997538375368710),(398,9187446939737444917400),(399,186925366026265),(401,119311441764448),(404,136903762042976),(405,119311441272928),(407,136903762026592),(408,119311307055200),(410,136903761535072),(411,1117012018962530401),(412,977398781111894113),(413,1117012018827821153),(419,1769972933713297474),(420,1121530462130741350),(421,1144036911503073377),(422,262470491963644309505084358662),(432,121510733455456),(433,121510330736736),(434,995415378645057633),(435,14832795745),(436,121510666272865),(438,824251101054394471),(440,76775977105067478829547622),(445,122610245099616),(446,140202699612256),(447,140202699579488),(448,122609976205408),(449,140202699120736),(451,262470491963644302907209203716),(453,1004422578033639521),(454,8412688192243150094489),(455,1144036915530088606),(456,17047683175),(458,17181909208),(459,4722929486155689459744),(460,136904567333017),(461,4722929492203204640793),(462,122610379268192),(463,122610378874976),(464,122610110439520),(465,122609573568608),(466,121510599204960),(467,121510061940832),(468,77380144763375825571938400),(469,77380144785897674012991584),(470,9445732885817342558304),(471,9445732885816805687392),(472,1711437685778686053),(473,9445723876418527690848),(474,15369789542),(476,819752450236145829),(477,15772442726),(478,15235047526),(484,1121524407165812776),(485,1153061708313092295),(493,1031443076219175060),(494,131407277514854),(495,131407277252710),(496,128106460668006),(497,8412688193342863048857),(498,131404995551334),(499,1071984269831225446),(500,1071984269830963302),(501,1044959371652808806),(502,141304358969440),(503,1071980969417031782),(504,132506789388390),(505,136904835899494),(506,128108473950310),(507,136905372803174),(508,132506788896870),(509,136904835407974),(510,136905372631124),(514,1117024664621449319),(515,13577380167729594105897),(516,1117020815994716263),(517,1117024664620957799),(522,8744815134718435819683),(530,1117009816449097848),(546,13503584176538450182190),(547,132507192090726),(550,140203907735654),(551,132507191599206),(553,140203773485158),(554,140203772993638),(555,1080995317913337959),(556,1144046262788374702),(557,1144045712696524903),(560,824256598612508774),(562,316950433158379923533057359920),(563,13577380161132323151920),(573,17249067104),(586,7896030720147173081234),(608,13873095526462532165657),(610,20771236197689596407122685676897861638),(621,968374537145401488),(626,576529478290489376),(648,17249017952),(650,141304358903904),(652,17248952416),(653,117108324352147),(655,604187585586018543077418508493),(656,8892375593001568485472),(657,14499438098204019703812),(658,140754199715936),(659,1126034062429536439),(660,77380624522839125293768729),(661,3481897),(662,4722929492202399236121),(663,3547417),(664,68726255525929),(665,3481929),(666,1143998426448339040),(667,3481969),(668,9003096605238198829158),(669,10920724719606218145817),(671,136903761911904),(673,3514649),(674,633898146455026643036596387936),(675,3547421),(676,3252519),(678,64986810284773576847548519),(679,57430728741762265953615975),(680,68727060733977),(681,3547433),(682,972870438513442961),(683,3547437),(684,3383607),(685,3252537),(687,3383611),(690,9371999953267587006560),(692,229256765349973),(693,72846340952480183121256612),(694,3449161),(695,3514697),(696,3285359),(697,8892398122548403535956),(698,3416405),(699,17047142503),(700,207266532794465),(701,3726625139645659398152),(702,3449173),(704,348491351604492809501666522116627706085401),(705,77380144857964063808102558),(706,8117540287063797284996),(710,3514721),(711,1144003375592931454),(712,73752924366477745324179558),(714,3416421),(715,3449189),(716,209465354526761),(717,1148554810553671912),(719,9372044965620938326148),(720,572025879736918057),(721,1053967671761666148),(723,77380440032879838761844820),(724,963859390498111574),(725,208915800236145),(726,140204444393625),(727,8560320671284265689221),(730,3449209),(731,1126017016777687189),(735,89070240825468),(737,3121505),(738,1044928033289470001),(743,33615965079185693010566101397315394687726795341830),(746,1153058410180829280),(747,954852191243370580),(748,1693423836755992601),(749,70124191552762044587573385),(750,38690238422652698673938473),(751,73752592523240602864861316),(753,132502493880422),(754,8707894651364685938852),(755,57430728746265865580888167),(756,114912656744545),(757,8389435477),(759,1130524467246309524),(760,89464310932993561550159897),(761,9408924975958381281440),(763,10920927385987966115848),(765,77380144785897670455730272),(769,116560447348820),(772,17114800344),(774,73753035317191154599231620),(776,9003002018649834406050),(779,9445881516151193395296),(781,65289927142860925175013524),(787,1031440874243145830),(789,9187509989581264027750),(790,11678261344),(791,84628238719637076710694920),(794,140754200207456),(796,9445818463007228428457),(801,12138534123382843768880),(803,13577380161132188794921),(804,9408812373322977820768),(805,11678261401),(807,14362787943),(808,9445732885817342435424),(810,824256049930510438),(815,77078208564467039236178072),(816,13577375657532561612897),(817,4949472509238775234862699766775945),(818,208915800236139),(819,1148550411500175462),(820,1085496718383169638),(821,140754199846967),(822,1085495064887869604),(823,983098),(824,972864940955304072),(826,1117021365079736440),(827,9187564009137426907272),(828,98416089661564),(830,1603343596529557545),(831,1071984269831356518),(832,1351139264590807057),(834,10920724719606218129433),(835,38690238422646651494244432),(836,10921224623562902765576),(838,108312969625746),(840,8620628266417277918708865232928816),(842,4722875445159385538601),(844,125908242702482),(846,1044931881915818120),(848,972894628239057046),(849,104465886945401),(850,9482450709936640147609),(851,1153025969554194590),(852,229256563695641),(853,131956697071725),(854,140754199847039),(855,9445732883617581105248),(856,4722821399764632510544),(857,140200014766233),(858,72845602875511513195266132),(860,1044959372726550630),(862,100616992088208),(864,10330721639374396792852),(866,140754200338534),(871,972861642219094112),(873,117661972242516),(879,1153058409174204518),(884,1071984266945257574),(889,1121526064956604518),(890,9408924974860010389606),(891,9187302799808209780839),(892,70126036357782601903390822),(901,136904567357542),(902,576529479901085752),(903,1067478470845169868),(904,3481957),(905,208915800236123),(906,1153058410180452454),(907,1153058410181042345),(908,125355601207443),(909,9445818463007228108945),(911,140754200207513),(912,3416445),(913,140754200436905),(915,9224471030624857383014),(916,12987084357369814827033),(917,10957618198956470353928),(918,999917878962200774),(919,12752183446),(920,3121521),(921,950360138031833241),(922,563016481458921513),(923,75868766168444007664091299),(929,633902378027490720863659294822),(930,136901479964774),(931,824256599686324368),(932,4722875445159385538585),(933,9003002020299303198868),(934,954852741401976978),(935,131955757547575),(937,1085496716101468262),(938,125358687707236),(939,100617059352726),(940,100617059377302),(942,1153061709118554295),(943,100616656674966),(944,1607855444104937564),(945,208915800236133),(946,38690090591961941465677860),(947,136904567357609),(949,9003074085041038983270),(951,563012082338537497),(953,117659019305000),(954,1099004215442088084),(955,129757943210147),(956,140204444623017),(957,1085495064887853192),(958,576529478290415636),(959,1148550408412987552),(960,7969754636150751019153),(961,131955757547623),(962,140754199847014),(963,100617260679327),(964,9003096604688644874436),(965,1044928033423917201),(966,125358688354404),(967,1085496718383431782),(968,8560320698775009304709),(969,1099004215441956997),(971,1153025969554137233),(972,16712081637),(973,1071980970490773606),(974,968374537145335961),(975,139654621479032),(976,1148555360107683942),(978,4722911440966223314964),(979,38690090591953144298782740),(980,10920724719606218039301),(981,104465886945443),(982,9445818463007429755049),(983,229256563884124),(985,10330428905398617710612),(986,10330613561230281089044),(987,1153058410180829337),(988,968378385771675801),(989,1531279404817883156),(990,9408970009754893353000),(991,1531279405153427481),(992,1603340847750488100),(993,125356540223588),(994,139650191573113),(995,118209782268051),(997,12987084350772745044000),(999,140204511731887),(1000,855784546461098086),(1001,12987084341976316379161),(1002,9445881521099398430822),(1003,76775977073509290317160557),(1005,576529479364255785),(1006,576529479364116521),(1007,136905574195369),(1009,267425576998786129265659510809),(1010,576529479028613145),(1012,195720318328917),(1013,633902378359464569541936611431),(1019,84628017358724685071810568),(1020,855784545655709849),(1021,131956697178221),(1022,9445818463007428714545),(1023,819750800968704165),(1024,73753035317191151377784965),(1025,172630506717243),(1027,14362787961),(1028,17047142521),(1030,17047404647),(1032,9445818464106203160752),(1034,576529477954871316),(1035,1144046255405506681),(1036,138001461469350),(1037,15347943288499343638548),(1038,968378385771675807),(1039,118210252169363),(1040,1477236208819552264),(1042,140754200223957),(1043,68727060832297),(1044,17181909224),(1046,8449464570304831619174),(1047,16644751463),(1048,186923486978073),(1050,3800484190579851558920),(1051,1053962173263822902),(1052,963857191877664917),(1053,7896030720147173081237),(1054,1072129825247896369390158028808),(1055,195720318328873),(1056,9002965968958805794968),(1058,963870936511217766),(1059,100066363891861),(1060,141303955308640),(1061,1004420374849577106),(1062,100616253915238),(1064,136351455412344),(1066,10920724715757726105625),(1067,1080992568060772464),(1068,10920724715757591732232),(1069,128657491853436),(1070,9445818464107210014769),(1071,17114259622),(1072,9003074083389556687011),(1073,10920724723454978629667),(1075,761192459732680849),(1076,229256765350001),(1077,140200014921878),(1078,628911625031406149845175746576),(1081,209463139803204),(1082,1715922041267847188),(1083,1126034062429610131),(1084,75264081843683305805119590),(1085,70126036357782601903415398),(1086,140204444647656),(1087,134152700854420),(1088,1121505170209136742),(1089,824256599686299750),(1091,195721459179561),(1093,576529478558949461),(1094,14056995507048771584080),(1095,4722929494952856354896),(1096,1153061709118038183),(1098,572025879736918052),(1099,70377133613097),(1100,4722929494952856354864),(1103,73752887702700670785831116),(1105,14362312807),(1106,12752183462),(1108,70377133482009),(1110,9408961006403526656102),(1111,215418191336747967437795958792),(1112,140754200338601),(1113,9224471039423098298546),(1116,12987079847173117673559),(1118,196269000269892),(1119,486444291267928132),(1121,73753182904656193365115084),(1123,9003002018649968648388),(1124,1085497817693896828),(1125,1085493416090214536),(1126,140754200223897),(1127,972894630655066265),(1129,38690312263674938558029904),(1130,38690238400128653357449296),(1133,1711437685778686060),(1135,9445881514498905792671),(1136,9003096604688644874404),(1137,4722929494952722047024),(1139,68726725189657),(1141,1116993324915392632),(1142,7969750132551123648656),(1146,68726255485013),(1148,1157562007659872340),(1150,141303955308656),(1153,576529479364362288),(1154,68726255427609),(1155,1157562007794090070),(1156,141303955292272),(1157,1144007225158811774),(1158,77380144830929271703249072),(1161,9445881520549038637246),(1162,9003002016999425630355),(1163,972894631594631315),(1165,134152365178917),(1168,4949442798375600651586726129401957),(1170,134151425695891),(1171,9224471041072029909155),(1172,563012083076833305),(1173,136899466231892),(1174,12214829159),(1175,8412670129459283394585),(1176,563012082607071257),(1177,131953610063975),(1178,6715371514091954159641),(1179,563009333828001877),(1181,16712081577),(1182,999917328065290387),(1183,131957436293324),(1187,1117008714118381652),(1188,131955422699664),(1189,1144042962843959422),(1190,7969750128702631608452),(1191,534854781218009700555769921681),(1192,68727060832281),(1193,196271214993500),(1194,14020088508102336061532),(1195,1153058409979510953),(1196,1098978925734953093),(1198,7969714099905545527432),(1199,136901479923860),(1200,16712007896),(1202,12544348973407935168532),(1203,16442687608),(1204,9445818464106941358256),(1206,136903761911961),(1207,136904768659655),(1208,1117024664285020269),(1209,132506520461478),(1210,1053962173935091798),(1211,1148550412104351927),(1212,9224471039423098011795),(1214,139654621216894),(1219,74961333771843249326030968),(1220,136904835653801),(1222,7969714099905478402181),(1223,9408663734191557648528),(1224,9445818464107210014865),(1226,1153061708313092311),(1227,9150670558377631498360),(1229,73752887684684622807072905),(1230,139654084608112),(1231,180333933264904),(1232,1062975420436217989),(1235,9445881514500583571615),(1239,7969952822023823892628),(1240,1116985627394588792),(1241,92370050998409),(1242,7822149154515123732564),(1243,1116981778298609784),(1244,8006850782430895980628),(1245,954856040809250900),(1247,73752887684684622807212180),(1250,1117018612743422072),(1253,208915598811233),(1254,999917878961954963),(1255,1116983427096051752),(1256,1080989815724458096),(1257,10921224619164856254472),(1258,74961333771843249795793016),(1259,208915733127265),(1262,1080981019430133872),(1265,77380144830940816776732848),(1266,118210252169369),(1267,117109935079572),(1268,9408924962757865553960),(1269,8560320698774942154884),(1270,576529478290415641),(1273,16442654820),(1274,15347943288499343638536),(1276,963858841145106578),(1278,616567892451790549070596178052),(1279,15906668763),(1280,11068532865424234455076),(1282,1121522215726424217),(1283,1711438235534499932),(1284,141303955193943),(1285,73753035317183454796603524),(1286,140202162446489),(1288,68726255484969),(1291,1085497817693896837),(1292,1148555360644874430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446871,get4 s2446871 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446871 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26440f381f309b5 0x26542b986f501ca 0x1604333844d0502 0x39616e83f1094a) (w 0x39607283fd0d91 0x160610e80bd0d91 0x18c42c080e50d95 0x1932072c2dd094a)) (q (w 0x25cc0b98581896a 0xf2a2c4c2dd01ca 0x16243668667089a 0x3940ac814d0ae6) (w 0x1b22072c2dd094a 0x39430983fd0d6a 0xf2e1be87d481cb 0xff436480e50c05))) (q (q (w 0x3961fe86c90956 0xf4e1e982af08f9 0x7340dc83a109e5 0x169a2b9c23b0386) (w 0x184c365842b1252 0x39436383f3094a 0x21aa2c4c2dd1052 0x554366887f01ae)) (q (w 0xdb435f85d70966 0xfcc2c487930f6e 0x7cc45888290992 0x35e36482dd094a) (w 0x16264e58731080d 0x101e16984070d95 0x1b242d3c4b90d89 0x35e06b864d05ba)))) (q (q (q (w 0x21a2f0c4bd0675 0x254176893d0696 0x2dc03081790bae 0x11843c98a0d0f3a) (w 0xcdc0f984a50bc2 0x14dc203434b897a 0x193410c84bf0b72 0x1b1c28582dd0696)) (q (w 0xf9a1a5c0d701ca 0xf5c15b80e5127e 0x5640a683b507ea 0xb74252834b0c62) (w 0x142c3ee86ca8697 0x74c32144078d8e 0x107c13185af050a 0xfd40a683d70c1a))) (q (q (w 0xb4c203863102b2 0x12941a5827b0676 0x142c16e83b5097a 0x9ee06b80e50d8e) (w 0x3a433881c300ed 0x7401185af0c4e 0xed41fa815907ae 0x17142344077894a)) (q (w 0x86c25f85b90a6e 0x1dd432680770c26 0xb4c3068023003a 0xed41fa83d70a16) (w 0x12940ac814d083e 0x35c07282dd0d8e 0x142c471407784f6 0x18c4365842b03ba))))) (q (q (q (q (w 0x35c07286c700ee 0x1c40bc89b480ef 0x12940f987930f3a 0x9ee25780d680e3) (w 0xb7419580710c9a 0x1c606b86d300ee 0x39436385050b55 0x9ac318407781ae)) (q (w 0x1dc2e385b50bb2 0xb74282827b0c9a 0x1c430980e50d8e 0x35c25586cb01ae) (w 0x1174406810080e3 0x22c436d8a09140a 0x2c40da4077940a 0x1e442c74095812a))) (q (q (w 0x27c102849703ea 0x3961148159094a 0x406200839107e9 0x5cc03bc07712f9) (w 0x3961fa80e50c4e 0x1dc3c98a0b0b1d 0x56425282f10202 0xb1440640778452)) (q (w 0x56407280770d9a 0x129c43f857680ef 0xa544be40e5813e 0x129c04f887f01ca) (w 0x242c04a880881cb 0x27f4381410181ca 0xc3407281570202 0x39603b809f094e)))) (q (q (q (w 0xbca080c1f50409 0x17ac38241b58aea 0x39436680770de2 0x2024335870280ef) (w 0x12bc38140e58cba 0x1dc294862284f7 0x56447042858e0a 0x21244a888fc858b)) (q (w 0x188c072870512fa 0x254431140e580ee 0x242c33642dd80ee 0xe440b983f90f8e) (w 0x39438184ad0db6 0x128447e87168677 0xb7616e86ff0676 0x3bc07681a904d9))) (q (q (w 0x52c11282230786 0x1f44378822b078a 0x7cc30084ab04d6 0x17042af842b01ca) (w 0x14142d585c70b2e 0x52e28c83a881db 0xecc1b184150871 0x163c3d5816b0492)) (q (w 0x245c4d7890b0142 0x17ac36682e50646 0x9b607281f30de2 0x9ac0f1845b0905) (w 0x9b425283ff058a 0x14640f580e500ee 0x11d40f184da84db 0x7cc03b826d05be)))))) (q (q (q (q (q (w 0x129c459426d81ca 0x105c20c86cd058b 0x12041fc81cf0bd6 0xb7c12a86f1090a) (w 0x9b402d81330e36 0x7ac28c84ad0db6 0x3940f980ed0dfe 0x239a072c67305ba)) (q (w 0x131c14280d70fae 0x39438184a11092 0x1c1403b862305ba 0x26413c830a80ef) (w 0x62206bc4a7000a 0x23c06481210052 0x25e2064c107020a 0x147405e40e583ee))) (q (q (w 0x26405081c481db 0x14640988254820f 0xfd41f8863a8313 0xa161da83d484db) (w 0x97a16ec521075d 0x4a4019433b85d2 0xb943244129825e 0x7cc230434b8646)) (q (w 0x98422c879a8753 0x55c3ce823b052e 0x7cc3e8809502a2 0x5a40b983a900c6) (w 0x11c1d441518caa 0x5cc32a81510336 0x1b6a0b4c4ab02a3 0x130c41743a98962)))) (q (q (q (w 0x2cc06d80190346 0x7cc0a887b90e5e 0x146437d40db8496 0x66c023874687ab) (w 0x16a203c1f30d4a 0xea202dc0b70f02 0x12dc0a886d70a26 0x7cc325805b02d2)) (q (w 0x54406d840702de 0x263c11d879680b7 0x16e03b805b03e6 0x16e02d84b102a1) (w 0x16a206dc32d136d 0x12dc02d8021012a 0x192c070875f02a2 0x43c10940218eb2))) (q (q (w 0x25602d8191008e 0x2c44d840218042 0x1b620b4c05b0042 0x3a20c8c4b3112a) (w 0x1a21d4c05b03fe 0x1a2203c4cb091a 0x664087840711d6 0x66602d801b008e)) (q (w 0x1b54368820b0db1 0x12344df84b70d7e 0x5a43b3867700d2 0x192c06a810f02de) (w 0xea40988733025a 0x2cc02d81510332 0x6e440640698042 0x1a400181510032))))) (q (q (q (q (w 0x2c44e780210166 0xe02d81830042 0x192c07380db01c1 0x2dc3ac80950ebe) (w 0xcc407440038006 0x12ac00140218262 0x8e43fc405b82a2 0x256253895880d3)) (q (w 0x35619a83ed0991 0x1f206dc4a710fd 0x7cc44140e785be 0x3bc075834c825b) (w 0x5a621d889882a3 0x1da0ccc0030c79 0x7cc3e8823b0966 0x6744e787c70dae))) (q (q (w 0x5cc0f9878703ca 0x6e631e86fb07f2 0x15f42e383b10e01 0x1c0c048826905f2) (w 0x6e40f987d10476 0x66430f86c90c7a 0x43c0a9878a8373 0x5cc41683f50522)) (q (w 0x273c3e3879e82a7 0x229431e81730476 0x6b20f2c63d02e6 0xef40a187270836) (w 0x26441d859f05ca 0x129c11d82370142 0x7940f987d101b6 0x5cc0a986ed0372)))) (q (q (q (w 0x36a0a9c63d0332 0x207441740db884a 0x640a9823903e6 0x1cdc24d41b98c7a) (w 0x217c1c841e5877e 0x103c0e742f982a6 0xffc16f8483090a 0x18b412a41cf8a32)) (q (w 0xe2a1d4c519069b 0x1d7427983b189a2 0x11ec1a643bf8476 0x1b243b786fa869b) (w 0x1b5a203c70101b6 0x27b43644415896e 0x273c12a80db09ee 0x187c01986bd0222))) (q (q (w 0x7cc435816b0332 0x6e417c816f069a 0x105e31e823b0e02 0x1bb220dc41502a5) (w 0xd3420385eb1196 0x8ec38080db0d92 0x207c4ea89cf0086 0x187c11d84170836)) (q (w 0x5ac0b781b90332 0x54a021c63d05f2 0x15a021c0430722 0x1372027c051009e) (w 0x171c11381b701f2 0x16742cb855f0aae 0x1b3a028c3c50b26 0x10438240db8662))))))) (q (q (q (q (q (q (w 0x115c0e6820c81f3 0x28642798493099e 0xe0c48941538476 0x8ec3bf82c100be) (w 0xcbc43c416b8a22 0x60c18784b90dbe 0x6de0a286888333 0x12020dcc323118d)) (q (w 0x145c273838300be 0xbe631683ae844f 0xa2a1c8c5170016 0x5a155c2ab0552) (w 0x13ca00bc2e5103e 0x101e226805f0232 0x219a20bc21d10a9 0x46c1c5441b814a))) (q (q (w 0xfc421b44c389de 0x14861da83d707b2 0x185a15fc549057d 0xc8c18345298a2a) (w 0xb94062454985ca 0xd6c3e9457785d2 0x130e26184ec8b27 0x66a2cfc0430cb1)) (q (w 0x77c16b419b82e2 0xef40bc879a83bf 0x1ee03d82e085af 0x16ae38080a90c7d) (w 0x1cb20dac2690369 0x13f444545c58646 0xb2601f82c88baf 0xfdc24484870621)))) (q (q (q (w 0x269a244c50f01da 0xe2a2f0c05f08e6 0x45412a45ff8232 0x13ba08ac23f09e6) (w 0x21aa1d8c4f30762 0x1ac08c85e78bce 0x20c06041198476 0x115c4488757041a)) (q (w 0x139c08c838b054a 0x20e289823b02a6 0x1642273c40f07cd 0x1772148c29102e6) (w 0x7401645918856 0x68c21580650c56 0x1e64458861d04a2 0x94617881590802))) (q (q (w 0x946128820b0c31 0x946128893b0c39 0x10064a7895d0aa9 0x177625e896701d9) (w 0xbc41b886b10ddd 0xc3c140837509c2 0x177437e82d30a06 0x24008825c8bbb)) (q (w 0x19a4153425d8026 0x183e25189970ed6 0x13f4092837509c9 0x185e1fe86c689cb) (w 0x159c01e82ab068d 0xf8a015c27f0056 0x117a01ec32b0262 0x240a0ddc4690376))))) (q (q (q (q (w 0x1884282834d03a6 0x188c25584550876 0x1624310427f8952 0x181413f850b05a6) (w 0x9fe0f984ab0fa2 0x12ac3e887db0c09 0x11ec31084f703e6 0x12a4311827f09e6)) (q (w 0x9fe25486230476 0xd6c1c985c305a9 0xdfc28582d30c42 0x12a4311827f06de) (w 0x17ca13fc4ad0c2a 0x141c1ad8397023e 0x18541b7837f09d2 0x9fc30e844d095a))) (q (q (w 0x25dc25584a90c46 0xb1413f861d089a 0x12b430a81f30956 0x1e82155c4a90c46) (w 0x12a431182ab091e 0xaae255827f0c3a 0xb5628a837f09e5 0x47c2838355072d)) (q (w 0x25dc2f982d506de 0x185415586130476 0x9fc30e844d095a 0x188425584a90c46) (w 0xaae21a83d284ff 0x10a432342d587e2 0x784015846887a7 0x89a015c2d30512)))) (q (q (q (w 0x18b43e7800b0746 0x78632582548017 0x1ac11f82730699 0xa2612d8308844f) (w 0x49e03581270c35 0xf8e30e88310a21 0xf8c2be85c713ad 0x1bec484851111fa)) (q (w 0x185c0ec874e87c7 0x7643c187448acf 0x76630b85670cae 0x15fc38887fb0fd1) (w 0x1bf41e081d90f7e 0x159c2ea87828acf 0x31c1f187850942 0x1baa2b3c4bd03b2))) (q (q (w 0x31c1f185671162 0x1c521f1c1d9097a 0x12f425080031266 0x1b522b3c3e30c3a) (w 0x17ac3758a051412 0x159c0ec83e30c3a 0x21d426e41d98dfa 0x159e186838c87c7)) (q (w 0xbe0ec802f0df5 0x12ac37f823b0fa1 0xbc25786570952 0x195a017c1d90df6) (w 0x1aa42d941d9895e 0x14f401f80ce8b13 0x130443580a50d52 0xbc31d821d0b12)))))) (q (q (q (q (q (w 0x12bc32b809103e6 0xec42c453d8d8e 0x14f629e86fc8077 0x195c2548a0d0dfd) (w 0x187425684af0daa 0x17ce47a86ea8b87 0x170a315c4ad0da9 0x17544ce453d8a7a)) (q (w 0x14f437d84a10a22 0x3c0bf86c48b87 0x89c47380c10ff6 0xca442f886b0ae6) (w 0x3540f984c90c3a 0xfb425086c7005e 0x89e29e86fb0b86 0xfc0cc857b0dd5))) (q (q (w 0x1b5430e80ab042e 0x18ec30485d5066a 0x195c1f684a1005e 0x1bec36385c3044e) (w 0xc4c3c141998a7a 0x23d437586c502a6 0x144c1aa81f310d6 0x144c2d342278c12)) (q (w 0x1b1c0cc82270cae 0xd542f9853d0df6 0x89e36386fd0332 0x20522bdc5d70dd5) (w 0x169e1aa84fd0112 0x2ec12586f70d89 0x169c43f89d1103e 0x128401784b30daa)))) (q (q (q (w 0x195a2bdc57b0df6 0x89c37f857b096a 0x14f436386fd0332 0x169e38c89248af7) (w 0xc0e15b82b90605 0x202164c2170591 0x23417b45c38942 0xbde017863a811b)) (q (w 0xefa2ebc4f71049 0x24cc0a980830232 0x237c1df4083805e 0x212c27841538476) (w 0x84c106849303f6 0x8ec263815307be 0x4943d789f48427 0x1c7c30e86ab06b6))) (q (q (w 0x85c36a80ab007e 0x187424f82130cae 0x1c7c04186c505ee 0x13f427b85d70dfe) (w 0x142437f82270a12 0x7ec2a7408389fa 0x8ec2f3400f801e 0x46416089128427)) (q (w 0x84c4fc80c10efe 0x54c4568451001e 0x132208cc23b0502 0x25dc3ae8313090e) (w 0x89e14088ac8427 0x114424387b70761 0x7840c4806b0f9e 0x8ec3e141e18a1e))))) (q (q (q (q (w 0x5960b281e10583 0x133c1dd83110c11 0x89c4b489950b46 0x60c160844d07ee) (w 0x1c8c31b41e18a1e 0x21020f0c50f03c2 0x84c228817f0276 0x1224250850f104a)) (q (w 0x84e42f81f30c12 0x84c08c85730751 0x143c304872f10be 0x1de430484890f86) (w 0xb220b2c16503c2 0x17ac31f41e1829e 0x89e2f586208427 0x23d20f0c21303c2))) (q (q (w 0x334113421386aa 0x12840f080ec8593 0x594103865f07fa 0xf5a0f0c50f119a) (w 0x14c4496431184b6 0x122610988a2877f 0x16b429287b707fa 0x1e640b284a101da)) (q (w 0x12dc4f4454f8a1e 0x3b43bc8119077e 0xefe25e850f0942 0x89e11385eb0199) (w 0xefc2b9c63507fa 0x1e640b284a10b36 0x84c32d43bf8a1e 0x7843f585a387fa)))) (q (q (q (w 0x153c1df88250652 0x1e643bc847302ca 0x12842cd80ed0c12 0x7842d143bf8a1e) (w 0x120416f84c3104a 0x8fc036805f02ca 0x1de41df875d09de 0x332239c50f0f32)) (q (w 0x7841fe86070426 0x1de441287b70652 0x594235875d0c12 0x12842cd847308ee) (w 0x15ca0f0c50f0f32 0x5940f084c3066a 0x1e64239846b08ee 0x143c250859b0c12))) (q (q (w 0x13a41d0825483c3 0x28402643918722 0x128430b892b0616 0x1de422e807d0912) (w 0xaec0b2849101da 0xe441d8806d056e 0x1e6426784391022 0x11dc08a860908ea)) (q (w 0x143c250859b08d6 0xe4408a83b10492 0x1e6426784391022 0x166c23b847508d6) (w 0x143c30481e10942 0xff410982c880db 0xe4403688250f6e 0x11d421c81651022)))))))) (q (q (q (q (q (q (q (w 0x18243cc846b08ee 0x133c28784a10b36 0x3341fe406d83c2 0x12842cd8825022b) (w 0x46449641e18a1e 0x1284076862103c2 0x228a0f0c50f0ef2 0x128407681e10f6e)) (q (w 0x84c3aa41e18a1e 0x1e642d687b707fa 0x78428784a101da 0x1de408c864e8577) (w 0x46628784a101da 0xb042f042bb8576 0x20941fe821302ca 0x3b43cc81e10576))) (q (q (w 0x59628784a10b36 0x5ac3e185eb1259 0x59431a800b07fa 0x1284076879900da) (w 0x13441df400b8a1e 0x153c08c406d8016 0x1b4276899506fa 0x13443e7813703de)) (q (w 0x1b62005c50f0016 0x1c7c1fe406d919a 0x18408b88ec8233 0x10b449b8118826f) (w 0x46425b806c8233 0x1b629284a1017a 0x1bc425988cd0da1 0x1e6428e800b00da)))) (q (q (q (w 0x128445180ec80db 0x209408a84c6817b 0x1884250851d017a 0x19ac32d40bd80da) (w 0x52c24240ed8c7e 0xfc13e8820822b 0x15fc32083f70a66 0xce41798957099a)) (q (w 0x1474178835504d2 0x188c05e87990de2 0x46600586db00da 0x127c3ef85310c81) (w 0x1bc405e811907fa 0x7b208cc00b0f32 0x1904216814f0122 0x1bc403686230806))) (q (q (w 0x185c1aa800b0f32 0x117428e8119104a 0x2f628e8829017a 0x1b6a08cc51d1051) (w 0x12842ea814f106a 0x100c1fb8641007e 0x18d430b82690232 0x188c3cc86f1017a)) (q (w 0x117428e806d0016 0x2c25883f68017 0x682005c51d1052 0xc5c149406d8bb6) (w 0xffc0f183a8817b 0xb644f1411983d6 0x87404887b282cb 0x1c1426085bd0a5e))))) (q (q (q (q (w 0x1dc320800b0e06 0x21fc32e416b8d9a 0xc2c36d83d10156 0xb9c06880890a92) (w 0x10cc4a5803f0d82 0xd4441f86f1086a 0x129c10e841f09ba 0x1c842ca852f02d6)) (q (w 0x1c1426085bd0b66 0x2c38180770c82 0x74c1e781148343 0xcec2c286850616) (w 0x21fc4d0814502aa 0x152436d80ab0cba 0x1c0c03b8641043a 0x45628c84a70016))) (q (q (w 0x1a1408581d510d9 0x18040a383870076 0x1a1201dc21d0d2e 0x3bc08281b10366) (w 0x137420684310076 0x22c08a83510aca 0x1b0401b80d10112 0x157c0b5821d007e)) (q (w 0x154c2a3852f0b62 0x13042de85b30e42 0x2c38180770c82 0x1bc201bc7050342) (w 0x16cc2ca8037110e 0x2c38187050982 0xde33980770c82 0x19042a185bb01f1)))) (q (q (q (w 0xee005870300ee 0x87429c81450d09 0x51a07cc00b0e06 0x87436086850116) (w 0x16f42a9803b0c02 0xaa433286970e26 0x137c2dd858d0b26 0x16cc1ad87210a0e)) (q (w 0x1c1403b86410982 0xee01b800b0e06 0x6c4436810d0209 0xaa401d81db03aa) (w 0x1ca4389866509be 0xdc283835b0b26 0x16cc39085bd0a8e 0x1c1426085bb0b1a))) (q (q (w 0x1dc320800b0e06 0x3e4223885c806f 0x13042de855307e2 0x10cc382800b0e06) (w 0x1a143fe828a8077 0x15ac3c4814504c6 0xfc1db8433043a 0x41603e810e81f3)) (q (w 0x2641848255074a 0x1342c7833b0cba 0x5541e785f100aa 0x1294063814502ba) (w 0x42e1b180770c82 0xf64180887f0f89 0x10cc10e811f0216 0x159407c803b076e)))))) (q (q (q (q (q (w 0x154c2dd856f06c2 0x190438284c10b7a 0xdc28c84a500ee 0x21fa07cc00b0e06) (w 0x51432e83d90602 0x74c29d818d02ce 0xedc01f803b01f2 0x129428c85650866)) (q (w 0x13042de8553043a 0x2c38180770c82 0x20f432e403b8e0a 0x1dc320818b0052) (w 0x1302014c6970aa6 0x1dc32087050b12 0x1b3407cc00b0e06 0x98c4cf403b8076))) (q (q (w 0x42e19181b90766 0x21b2086c00b04f5 0x3dc1af82210352 0xe3c19e829309ba) (w 0x8e408782df075e 0x158c11a82550ce6 0x74c0ea805d062e 0x197408f86970c02)) (q (w 0x22c053405d8a32 0x1743d480288117 0x154c2d8855f021a 0x48c09085b30e42) (w 0x15bc08586db0116 0xec25185190b76 0x16f42978037023e 0x87401f87050982)))) (q (q (q (w 0x2c38180f90d9a 0x43c0e782908053 0xa432081eb0232 0x1b34251810d0cba) (w 0x6d2014c0c701f2 0x13042d986f106ba 0x1c1401480770c82 0x32201dc00b0e06)) (q (w 0x33c07d80f5029e 0x154c2a386970156 0x22e297808b0246 0x33a02ec05d0bed) (w 0x174055808b01fa 0x129c01f810b0db6 0x484091803b0d9a 0x157c378821d023e))) (q (q (w 0x16f42a9852f0b62 0x16ec2b785b30e42 0x1dc32085190982 0x1c0c01b87050052) (w 0x10b43d7403b8016 0x13042d986f100bb 0x1c1401480770c82 0xec1a8800b0e06)) (q (w 0x57a014c037024a 0x92c129813d131a 0xc0f9895f08c2 0x1bca001c4c9097a) (w 0x1c2c362801509ce 0x14fc1b84037876a 0xee00583ed065e 0x3a2045c5030d29))))) (q (q (q (q (w 0x246a053c09b008a 0xba434c40c98b6e 0x3d6251887f0612 0x273207bc1f5124d) (w 0xa0c1a540f98646 0x1494473862281f7 0x1bfc21584f70106 0x14442ea40fd8016)) (q (w 0x209c37f410b8942 0x1c1403b86410016 0x4562888524821b 0x2544382410d821a) (w 0x466381800b0dfe 0x1b3438280fd1151 0x1c0c08c88490c6a 0x3f4086862281fb))) (q (q (w 0x15e402040fd8e06 0x3f428380770c82 0xcc41ed410d8e0a 0x3f408685348233) (w 0x47e43485b2821b 0x1bfc03b86410082 0x4343118029102e 0x1642014c0fd0e0a)) (q (w 0x1c8414e404185a6 0x1de21386610b4a 0xbc2e485370cc1 0xbc4aa82950016) (w 0xbc1ad842b0016 0x119a07ec00b0052 0x43622085c90a6e 0x172429b82d308bd)))) (q (q (q (w 0x20c215835b12aa 0x1b4438584410016 0x163445c4121920e 0x10ac4aa80290b96) (w 0x31c09080d906b6 0x4860058029097a 0xe64091c2530719 0x170a090c12105ca)) (q (w 0xc24c85771366 0x48c12980e901c6 0xa403b849f013e 0xf0400580fd0106) (w 0x12f406380d90242 0x16c2c040038016 0x1c2c08689ca80ef 0x18c40ee85a10d86))) (q (q (w 0x23e4005808300ee 0x1c4001c0290006 0x1c2001c0030e3e 0xe00185110e3e) (w 0xc19684b31371 0x16aa001c029097a 0xa419984bd0962 0x1de00186cb0006)) (q (w 0x64206cc0030d95 0xccc1ca812305ca 0x53c1e0800b0dfa 0x38c1cc86ee81c7) (w 0xa4001807701b2 0x1bbc25880fe8007 0xc17880290016 0x196215806480ef))))))) (q (q (q (q (q (q (w 0x366178800b0af5 0xa071c2f10af5 0x1dc014806501b2 0x223426a40d98006) (w 0xd5400580830856 0xac13240fd85a6 0xdcc2b685370b9e 0x171c2e4837906ea)) (q (w 0xb4c1aa84d511aa 0x3f4221843f0856 0x1bac2f686830c6e 0xa406c80ff0692) (w 0x1dc005808305e2 0x1002015c4a10006 0xac08a4047808e 0x19603286d88057))) (q (q (w 0x1bbc16983750d0d 0x19203bc5030da2 0x15ec03b80ff0966 0xa4015832d066a) (w 0xae00182f10016 0x16ac032c4410405 0x1b6419682d30116 0x12cc2818429097a)) (q (w 0xc01481150416 0x38c001402b8056 0xa2001c00b0056 0x1dcc1e4402b8796) (w 0xc304887d065a 0x82c169839b0c0a 0x20c17b842b0942 0x22e31e800b0c7e)))) (q (q (q (w 0x181406ac0d50005 0x13742e3857d063e 0x18fc215808b06ba 0x18f400584a105ee) (w 0x36625786248117 0x38e2568633141a 0x69407780eb0179 0x171c111822509ba)) (q (w 0x38c04540bd8ac2 0x3be02f818881c7 0x38c07ec4a90051 0x240a071c6050116) (w 0x74c0f782f70a0a 0x73421d84db069a 0x7cc11d885f09e6 0x36407fc37f08f6))) (q (q (w 0x1df2086c0fd0c66 0x12b4048810d0a0e 0x22e045863f01c6 0x18ca071c0b11299) (w 0x486193810d895a 0x12a4014844d12ed 0x18943e582f70956 0x172c1b7858d095e)) (q (w 0x141c09284d9072e 0x18fc090860506b6 0x432090c08b0c62 0x22c31881210646) (w 0x1f541d587bc8243 0x3ee1bf852901f6 0x141c27c8029021a 0x18c409084f70c7e))))) (q (q (q (q (w 0x7fc183410d8116 0xb9407d856b06d2 0x9b4140899505aa 0x18c42538667076a) (w 0x145c22e81210116 0x1ca41a640fb889a 0x5ec4bb840706de 0x7cc11d885f10d6)) (q (w 0x12bc2e586250b1a 0x3ec31b842d09ae 0x43431f84ab089a 0x248431941238a2e) (w 0x3ec31b842d095a 0x434090863f094e 0x18c40918605013e 0x3ee07e84ab0116))) (q (q (w 0x283407ec9290c09 0x18cc06c842b01fe 0xbdc25484ad0052 0x181207dc63f01f6) (w 0xc9449486090006 0x10ac04586310216 0x18f400582f70c7e 0x3f431a40ff81f6)) (q (w 0xbdc01485ad0a26 0x3fc31984b30016 0x18fc215808b0c62 0x3ec31e800b05ee) (w 0x125c00d88008117 0x6940a840fb891a 0xf1207ec223044a 0x112c0e440ff8846)))) (q (q (q (w 0x4a4195861a821b 0x8140a181068243 0x48e0cb81950382 0x44442385490185) (w 0x4460b984948187 0x12142408409089d 0xc7c30c41298016 0x98c0448964827b)) (q (w 0x51e25283d7040a 0x21c05880bb0c29 0x196a0a8c2ef00b2 0x27c08c415f895e) (w 0x5ae46486fc8233 0x196410b80810c3d 0xfa40bb862c8103 0xc8c2378611075a))) (q (q (w 0xed433f417785ba 0xa041c080f88313 0x11fc1f3805f0772 0x2c153860f088e) (w 0x128c3b58285076a 0x2e443d40f98a32 0x64625385a68173 0x149a0cac8eb08c1)) (q (w 0xb7c2424197876a 0x11f20d0c10f048e 0x42402b407b80f6 0x2834329404f809e) (w 0x12b425780290da2 0x144c02bc6ed0952 0x142416984648213 0x74c02f86eb0ff6)))))) (q (q (q (q (q (w 0x10ec0e6864b04aa 0x1bbc1ad810902a6 0x8ec42f8a0d0d66 0x27cc3db878c8213) (w 0x42601481090dda 0xa20a9c37f0051 0xa6c28f41b18a2a 0x7442841b38946)) (q (w 0x24320dcc1a3040a 0x2e404341c185b2 0xcc2a480f10502 0x3e422782df06c2) (w 0x14641e8847f090a 0x129c4f389c5076a 0x14640e0827910a2 0x6241bd81768173))) (q (q (w 0x1ddc4cb854508de 0x2e421282ff0602 0x7042538279076a 0x12d401440b98a32) (w 0x14642a482810e86 0x3e6253887f0cb2 0x107c0a78953078d 0xd8433a844708fe)) (q (w 0x1bb4380851906a2 0x284012827501f2 0x146413181c10172 0x2c34540258c7a) (w 0x2c30e40b98d1e 0xdf401440f98c3e 0x17e400585f482ef 0x38e04b80e28313)))) (q (q (q (w 0x1e6a0e4c3310609 0x16b400141cf876a 0x63e0c783b88007 0x1f42041c00b0105) (w 0x6f409c41d583e6 0x6f625287928273 0x265a04ac0a10129 0x2844d041db8016)) (q (w 0x3de25280f683c3 0x35a0f1c21d0d09 0xed416a40d785d2 0xde1f9803683db) (w 0xa42089c113026d 0x146416e413780b6 0x68612581a08407 0xa7a002c00501c5))) (q (q (w 0x7ec0a840e38016 0x146216805082a3 0xa2091c4a70245 0x13440144221899e) (w 0x9962898028846b 0xa213cc4e30051 0x13ac014427b8a2e 0xa2e226802884fb)) (q (w 0xa2148c4490051 0x8ec014429388a2 0xa5622a80288477 0xa214ec3890051) (w 0x90c01442a9870a 0x8f611e80288487 0xa211fc23f0051 0x11ec01442bb88a6))))) (q (q (q (q (w 0xb261c180288583 0xa216ac4f30051 0x13c401442dd89de 0xc06276802885df) (w 0x1162014c4f50051 0x138422d430589c2 0xc7e27084d2862f 0x1dda122c4e10489)) (q (w 0x1be40e68305081e 0xfcc00583eb07ce 0x21242ea4333876a 0x13344c48318867b) (w 0x54c19e88490916 0x54c14043298652 0xeec15d830107de 0xd2e21d82d4867b))) (q (q (w 0x7cc0b980850221 0xc0c06940858016 0xd4402e411185ca 0xd361b0874a80bb) (w 0xb9419181530635 0xdce1fc87ac86e3 0xd6402982670559 0xef40a04053885e)) (q (w 0x4407880ae8283 0x50417e8204815f 0xdac078c1f5094e 0x8f419f87ff02fa) (w 0xa2c13d82dd0602 0x19d4257883684cf 0x2c13382350442 0x2042a5818484cf)))) (q (q (q (w 0x10b40a786c90f5e 0x1c04376863d0426 0xa740e98351100e 0xb7416a84870592) (w 0x63c018823f03ea 0xfc4133881100be 0xa2c13d81610016 0xf9c14e82808103)) (q (w 0xc411f83bd05aa 0x616145827b00be 0x8840c7c25d07cd 0xd92109c48f046a) (w 0xe743ff817d01e2 0xb74180823d067e 0x61440884830426 0x20613d828b0102))) (q (q (w 0xf9c14082c506d5 0x952078c3bd03ea 0x5f40e58369074e 0x5f2078c48301e2) (w 0x129c1b081410bd2 0xd9c07883410906 0xef418d867e830b 0x72c122817d022e)) (q (w 0x6141d383a504aa 0x204078833f0682 0x239c07c40f18906 0x12a432c417d8e02) (w 0x2c22e817c830b 0x18120e5c41f0952 0x181a0fac2190436 0xb720fac1f5126a))))))))) (q (q (q (q (q (q (q (q (w 0x8ec177421b8476 0xb7c18b8482848b 0x8de0878237048e 0xcac133c4bb0dad) (w 0x8f2156c00b053b 0x9540898033096a 0xab4006847905be 0x312089c5190262)) (q (w 0xdb4150403d807a 0x27fc01581bd01ee 0x65a07bc3430682 0x4740774197894a) (w 0x37c43f411d8262 0xb7c03e83cd001a 0x4c40878247046e 0x47206fc4a50a32))) (q (q (w 0x65c06f80ef0166 0x27fc07b81bd00aa 0xdac1528343068a 0x10e206fc5190572) (w 0xa4c16a40ef82b2 0x9541d4839f01ef 0x12208ec5190476 0x8de24181a305be)) (q (w 0x63a123c1b10601 0x63e0d882130056 0xb741ce811b0b05 0x159a08dc3f90602) (w 0xca156c36b013e 0x27aa18bc23f047a 0x4642d7822902b6 0x60c06f817c8637)))) (q (q (q (w 0xcfc20f845d0086 0x11b41b080710682 0x2c15c840f0cea 0x8c4049804e81bf) (w 0x17042af85f90d1e 0x171c2be85cd0a8e 0x2c380809109ba 0x12e4145404f883e)) (q (w 0xc6a027c66f009e 0x13c30f811301de 0x10e4238846b06a2 0x19d41b08071067e) (w 0x196423682b9081e 0x402027c00b01be 0x129405182a102aa 0x406255828a81bf))) (q (q (w 0x13e02784a9009e 0x4c008825f0511 0xcc404f84a70012 0xfc41f3411386c2) (w 0x4c00882610872 0x13c15c800904ba 0x4141d4400986c2 0x5ec23b84750c5a)) (q (w 0x8414084950f1e 0x814151801b003e 0xb1417e82e905ae 0x129c02781f30a4e) (w 0x6e00484110826 0x2c00fc4b50309 0x1e3c3a983f90102 0xcf2010c01b0012))))) (q (q (q (q (w 0x146400583e1003e 0x8400d80090826 0x1dec01880f08103 0xa5c050899b137e) (w 0xa0419182e50282 0x2041f484a70a32 0x10cc02782b90042 0x6c00484110826)) (q (w 0x129c174849a8037 0x104c00d81f70822 0x7411b40098012 0xc6c0d184a50a42) (w 0xdac15280ef0872 0x146402782b903d6 0x3a40e5401b8012 0x1484306801d0046))) (q (q (w 0x126a00ec3b5094a 0xed400e802183fa 0xa941a18341094a 0x9541b589ff062e) (w 0x11e41d382df074a 0x146400480710572 0x37c1a18876803b 0xae41da84a506d6)) (q (w 0x7f40ff80ae8103 0x554040836b0542 0x120c02f800902ba 0x13c2198519003a) (w 0xc41f440818572 0x1834011800710fe 0x12941da80810a42 0x6c00482b90866)))) (q (q (q (w 0x13c28c801d0906 0x6e00482b90e1e 0x2400ec2b90e1d 0x12c400dc01b07e2) (w 0xe7c07b862c8063 0x12e432c40818a32 0x2844057c0430143 0x2c380801b06a2)) (q (w 0x13c018824681bf 0x10e40ed833f0686 0x202077c2a50572 0x37c37640818492) (w 0x37e00580ef03b6 0x18cc077c1530601 0x1712078c1b10236 0x12dc00440f782a6))) (q (q (w 0x2425580f08013 0x10e4207841301be 0x284436840f18572 0x2400d828301ee) (w 0x1b62004c0f106a2 0x103c077801b895a 0xd84004885b0826 0x2606f81b10572)) (q (w 0x1bbc3658269117d 0x26004801c81e3 0x25d425b83f1031d 0xd0c255802a803b) (w 0x2fa015c0df0362 0xcac16a81170476 0x9740a983190642 0x97c00e81058022)))))) (q (q (q (q (q (w 0x285c009801104c2 0x24219804f0056 0x412004c1b10572 0x7624882350442) (w 0x1c02015c0310011 0x45e005804f8952 0x1074086813f0355 0x6c411082dd067a)) (q (w 0x216c22383bb022e 0x436015836306c2 0xcac0a781e30c41 0x152c1fc800d0c7e) (w 0x6d423e81d3015a 0x88408282b11022 0x3bc16a8491046a 0x6c425686d902a6))) (q (q (w 0x2c380802b06a2 0x1c04254810d0d96 0x12a414540ad8016 0x2b60058701015a) (w 0x2b2082c1530019 0x2b600587010956 0x1b62086c15f0e01 0x12a4256823b13ca)) (q (w 0x12dc0bc85be822f 0x229410786d90162 0x46e0f9823b13ca 0x1c440de867d0ddd) (w 0x21a08dc57f0236 0x952043c15101e6 0xb7209fc23b0582 0x7c20a0c28b04f6)))) (q (q (q (w 0x50416e8255052a 0x16602c80f282a3 0xbca027c003009d 0x1b2c134811b06ae) (w 0x18fc00580030dfa 0x16fc0de86ef00b6 0x5e40f9820f0162 0x95208dc23b114a)) (q (w 0x1c020bec1ef04f6 0x279436c811b095a 0x3bc140411b8476 0xaec110818587ce) (w 0x63e1da8285086e 0x14a0d5c15305dd 0x7dc33c4053859e 0x12bc02d865a836b))) (q (q (w 0xc5c10981408397 0xcac08241e38516 0x7c649486ea820b 0x35409e41f78016) (w 0x99209ec6ef0942 0xcb43db80a90cc2 0x99408440a98942 0x7dc30c80a900ee)) (q (w 0x17242be8537027a 0x1b0c1ae84dd0b8e 0x2c3fd86eb097a 0x1fec0f840778dde) (w 0x144431a40a98016 0xc30c80a90213 0x18da03bc6ef00ee 0x2c3758077104e))))) (q (q (q (q (w 0x18d449740778dde 0x1fec25080d50c32 0x1dc28886ef0016 0x1dc25486ec80ef) (w 0x1dc35186ec8153 0x18dc10e870c827b 0x194c054823b027a 0x1bb4283835b095e)) (q (w 0x12b4368413d80ee 0x7c603b86ed02a6 0x1bac3fd85051131 0x7c416a843b0516) (w 0x5ec316813f03a6 0x8ec45280770dda 0x4f403b86ed0956 0x194c03b86ed0952))) (q (q (w 0x25a416f81e283e3 0x1bb20fbc28b0906 0x7c60f88077095e 0x7c409e80a90581) (w 0xebc01584808153 0x186403b80568057 0x9f41d740578152 0x12e039804a80ef)) (q (w 0x91202bc0570ddd 0xb040fb407382ee 0x4f616086348153 0x7c60f583f90151) (w 0x124c11081c70fa1 0x9140a980c083ef 0x1d64106881903f6 0x16c095862d02de)))) (q (q (q (w 0x44a0b7c23b0582 0x2454060411386c6 0x7f6121881c83f7 0x1372097c12f0bf5) (w 0xfe4241423190e6 0x88433a42378516 0x128411384c68487 0xb0402b8071022a)) (q (w 0x171c2cb87c0844f 0x15c0a7842d09ba 0x18f438086c906ba 0x30c1d64227844e) (w 0x89a061c15306e2 0x18bc3fb4247827a 0xc8c06140ab8156 0x13741a880ab0dae))) (q (q (w 0x16742cb852f0b8e 0x3ba055c207018e 0xd8433a82210576 0x3be19180c306c6) (w 0x1741e382630391 0x176216814f0b2a 0xc5c0628153025d 0x77412a86fb047e)) (q (w 0x31609882c103a6 0xcc411081130bdd 0xc5c0a84113813e 0x1a84030803c82a3) (w 0x54201ec1310662 0x61c089803d02ce 0xd402e854b018a 0x1a8404f819101d2))))))) (q (q (q (q (q (q (w 0x18f40a782c1040e 0x187c198813100ae 0x21fc02580e8806b 0x8ec12a84a7013e) (w 0x4c419880350cb2 0x1c0411382c10c3e 0x2ac4434035848e 0x85c02b842d007e)) (q (w 0xd8c33a403d8582 0x18f4253803c8097 0x5e1918016807b 0x154c0ee803f030d) (w 0xd1c0d4805080bb 0xd7c02e850d0ba2 0x284444b859d06a6 0x22943378161110e))) (q (q (w 0xd401e86590476 0x18f43478701029e 0xd602b8227048e 0xf611082bb05b9) (w 0x1a40bf81f9041d 0x17ac03840518166 0x1a60a9880680bb 0x17c01540ab8476)) (q (w 0x12ac0ec82df0516 0x8fc18b81330156 0xae39a82c10476 0x40402b873503b1) (w 0xac160806905aa 0x5ec1d440ab80ae 0x504247828107de 0x18ac02f84ab0516)))) (q (q (q (w 0xac39a82c902a6 0x31601a80ab00ae 0x14f445283e501ed 0x1cd425686d50956) (w 0x404160802b05aa 0xac05580c505aa 0x22c02b80350582 0xc8c1a880f08057)) (q (w 0x118c166800d075e 0xac0a9801a8157 0x165433e40c5806a 0x2ac19185a50d96) (w 0x6c02b842903ba 0x12ac14a862d0d5e 0x8ec16a843b0c7e 0x91411a822110b6))) (q (q (w 0xd401580c502be 0xb6417c401b8582 0x6c37e80ad0526 0xb5411a822110b6) (w 0x3140af823b048a 0xb0402b80350056 0x8ec0b786a68037 0x8bc364402b8582)) (q (w 0x10b40238331066a 0x184a01ac13300ae 0xd430f813d0bd6 0xb24015831700ae) (w 0x187a015c01b02a6 0x1a9c09883a1072a 0xb2400d82c10056 0x4f42f586be8057))))) (q (q (q (q (w 0x1c201ac1530dae 0x2ae160813d120a 0xd405584bb0b3d 0x15c015801b0306) (w 0xb0409e805c8057 0x1eec04f86c8806b 0xd4426e85c70afa 0x4bc328808912e2)) (q (w 0xb0411e832b0242 0x6c0158035062e 0x17ac36440ab80ae 0x187c05580470662) (w 0x60c02b80350086 0x11e18b81330036 0x6a407e826f05e9 0x15f42e0855f0446))) (q (q (w 0x2441ae80bd09ba 0xa0c07740ab885a 0x2ac36484a701ee 0x10c2fc868f0582) (w 0x1bc3378183006a 0x3ac15f40ab818e 0x88c11281a50272 0x11c0558266815b)) (q (w 0xd42cf822b062e 0x11e00d818300ae 0x1abc1d6834d0559 0x1b24198809f094e) (w 0x187c098842d045e 0x15c01580350582 0x9a41f140ab8036 0x30a05ec09106ba)))) (q (q (q (w 0x1b22061c32306c6 0x19d421680c3017a 0xbbc24382350442 0xac01a80430582) (w 0x11c00d818300ae 0xf205ec0ab018e 0xebc1b08675096e 0x5b421240c385c6)) (q (w 0x48c18583eb018b 0xbbc24784930922 0xd8c0e383af1292 0x7ac0f480c30536) (w 0x129c16082d504aa 0xa4c202806c8187 0x4cc0338295039a 0xa04061812b0c5a))) (q (q (w 0xb0436b80c705aa 0x2ac05e89050d92 0x15c0158035008e 0x8ec034802b8036) (w 0x10ec00e8300806b 0x137c2e4853708be 0x1abc0068351059a 0xc8c02e400d8ca2)) (q (w 0xb042828807001a 0xc5c099823b0056 0x3602b842d006a 0x3401784ab03e1) (w 0xb52006c02b0036 0x74c00c82c902d2 0x3400d82c104aa 0x15c213802b0a0a)))))) (q (q (q (q (q (w 0xb542558294803b 0xb0400e862d00d2 0xb72015c00d0056 0xc0c44f40358922) (w 0x17ac03884a7006a 0xb541d083a30902 0xea412a82930102 0x15c015802f03d6)) (q (w 0x36006801b0582 0x4fc0f5801d005d 0x3600d800d02de 0x1c040c182c101d9) (w 0x7425b82c6803b 0xb0438083290db2 0x3600d800d02be 0xb2416a81f70489))) (q (q (w 0x5bc09f81eb0032 0xb0400d800d0476 0x19640058656801b 0xfc10a84168037) (w 0xae4718700803b 0x192c0be80510065 0xd614980338476 0xe2a023c5310e01)) (q (w 0x1d844434051846a 0x19e216850706b6 0x196c001820b0c99 0x79c12a40698b3e) (w 0x233c193841480db 0xf0c0a2807104c6 0x171c2cb83c50fd2 0x1c041ad842d09ba)))) (q (q (q (w 0x1a2040c00b04f6 0x20417b805b0972 0x12ac0458057001a 0x99425080e280d3) (w 0x20425580468103 0x15c00680690306 0x1a614f86fa808f 0x1c04298800b015d)) (q (w 0x20600680570016 0x10f40b188250c29 0x117c0dd839300e2 0xb4c105805303be) (w 0x17242e585370b1a 0x188404189cb06b6 0x10a430f860b0ba6 0x64c04c895e8157))) (q (q (w 0x2543d588a50b7e 0x196c06686cb0476 0x128426384b91262 0x25604580ab015e) (w 0xbdc04a8265015d 0x1bec2508068812b 0x2ae2cc89ca80d3 0x2ac3808967053d)) (q (w 0x20404a818300d2 0x1a602b800d008e 0x99438080ab0df5 0x15c040809500d2) (w 0x11e2558047001a 0x155418083130715 0x84c4ff823f10ce 0x25a423f825505c2))))) (q (q (q (q (w 0xfe414581eb046e 0x1a6023800d04f6 0x124c11a87b90715 0x18c402d864c8103) (w 0x80407289ce812b 0xeec03081a30716 0x10e40f180750602 0x25a424189ff0426)) (q (w 0xa2c1fc81eb08fe 0x11c006800b04f6 0x82c02b40ab8116 0x106c10440af801a) (w 0x2b61158317015a 0x9540d781d10c95 0x74c21d80ad007a 0xac169888f03be))) (q (q (w 0x1b24253809f0482 0x15642af8537015e 0x19bc4e585c10b92 0x1e142fc859f0e02) (w 0x10a40458047001a 0x2b602b80ab05ee 0xa407f84931235 0x235421d836f02c6)) (q (w 0x77c0eb888f0dae 0xac19382d300a6 0x94c125830d071a 0x2bc36484a7013e) (w 0x171c2e485970a6e 0x17e4380835b1396 0x3405682650d1e 0x2ac17b84290116)))) (q (q (q (w 0x1e14380402980ae 0x1112029c4f70a12 0x223c0eb822d1006 0x14dc01582d303be) (w 0x272c2e085c90abe 0x17e42cf87010cde 0x156c02b84290f0a 0xa410f855d0ae2)) (q (w 0x22c05582f700a6 0x2b6063800d008e 0x235436b83770629 0xc9c16981df03ae) (w 0x94c186838d0056 0x17243648537013e 0x1c041ad89cb015e 0x157405682650bf2))) (q (q (w 0x10a40638029043e 0x2ac17b805300ae 0xa600680470116 0xae38089290c3d) (w 0x14e04584290f0a 0xa402982650055 0x15c05582f70852 0x752014c047001a)) (q (w 0x1a74034402b8476 0x120c0f1807900ea 0xa2c1fc81eb12d2 0x192a029c04704f6) (w 0x49c07480190336 0x201c19389bf0cc6 0x180c253809f061a 0x14c17b81cb0416)))))))) (q (q (q (q (q (q (w 0xac02b8029001a 0x39414b4053808e 0x68c14081570402 0x84c03a878f0776) (w 0x25a4241843903c6 0xa2c1fc81eb08fe 0x1a6023827b0bc6 0x181a03ac02b02bd)) (q (w 0x14c03a84af1252 0xa4023802b001a 0x15c03482f70852 0x2c37e40298116) (w 0x165c41f402b8e02 0x341ad84dd0b8e 0x14e02b842d0052 0x1a637d80030af5))) (q (q (w 0x57a029c0530055 0x1d6023800d0236 0x584052872b082d 0x8ec0f988a5041e) (w 0xfc09284af0cb6 0x3403a8621043a 0x14c02b8029029e 0x34014805300ce)) (q (w 0x9a445e405380ae 0xc03887c106ae 0x53c006870104ca 0x15c02984290052) (w 0x1d6132870080cf 0x1c0431080cd098d 0x1d4033896700e2 0xb5411a85fe8157)))) (q (q (q (w 0x1cbc45283df05ba 0x1b64457865b0476 0x131c01f8125104a 0x1d405587010c42) (w 0x11c006896700ce 0x14c0ee8057029e 0x142447140678052 0x15c214800d00ce)) (q (w 0x19e014805303ba 0x584310821d0ec9 0x196c11d88a50236 0x15c0a78047095e) (w 0x19c285802903ba 0xa4298800d00a6 0xb52006c00d00ae 0xd4035821b0102))) (q (q (w 0xaa417740298066 0x8d41214035846a 0x14e25a800c808f 0x13f402988970b3d) (w 0x3402b800b0056 0x167a034c06900cf 0x28041614075896a 0x40c262808f0a46)) (q (w 0xd6c09281490466 0x165c2a385c10abe 0x10b40a786810b8e 0x13f43b185cd0aae) (w 0xac3378057001a 0x1a407c806705ee 0x3425480b90312 0x34254802a80cf))))) (q (q (q (q (w 0xac2f580568057 0x206258800c80d3 0x129c18489bf0371 0x35c346408f861a) (w 0x129c18581c10372 0x2ae0058425061a 0x2ac01883a506e5 0xfe42f18425011e)) (q (w 0x1464005800d03d6 0x18b402f81288063 0x34c15e82d90256 0x23e19185190222) (w 0x129c04783511421 0xc404580570056 0x2c03486c90102 0x12cc006403180ce))) (q (q (w 0x12a400580310dae 0x42437d4031801a 0xc401580670332 0x32015c00d0952) (w 0x15c38085a100ea 0x32018c00d0056 0x15c015842900ca 0xcb43a4862080cb)) (q (w 0x1941a485dd0db2 0xc4250805705a6 0x3401585030116 0x21432d40658d96) (w 0xd241fd832512de 0xc25a80810f0a 0xc4250800d00ca 0x42c45140658116)))) (q (q (q (w 0x22c03285110f0a 0x234c02b40658062 0x19e015800d09f6 0x93405d89bb0339) (w 0x75409681730672 0x254033834907f6 0x82c03880530c9a 0x1284015805705a6)) (q (w 0x14e032808b0062 0x123c24b80c90789 0xfec440843b07ce 0xa04169866108be) (w 0x22c2148207063a 0x14dc2e385970006 0x128402989cb0b92 0xac00684fb0062))) (q (q (w 0x181a033c05700ca 0xc944b780850b26 0x19843c2834907f6 0x14dc2c6806705a6) (w 0xc4e585c90b96 0xc4250842900a6 0x19427d80570116 0x1ab2029c02b001a)) (q (w 0x3404580530a22 0xb2c2d240538062 0x3428182d307a6 0x196015805700a6) (w 0xcbc10b87e30d95 0x10a408a83950c42 0x14c0ee8057029e 0xc403285110056)))))) (q (q (q (w 0x125438c895e80cf 0x58432d81f31076 0x19f42ce8553030e 0x188419786cb007e) (w 0x19c0858115072a 0x60c01880650a22 0x15c02981dd029e 0x18d402e402b8056)) (q (w 0xc401580650a22 0x3600684a900ae 0xae04b80b101b5 0xc610e82190c0d) (w 0x2292029c51107a9 0x7cc08784db02ea 0x1964001860680af 0x213404e405d8c9a))) (q (q (w 0x16c19380b7000a 0x141c166839a800b 0x26440548483083e 0xa2c13d81e303de) (w 0xed413681b30952 0x812032c00d05ee 0x5642f18851084a 0x9b4032863d0f22)) (w 0x341da84a305ee 0xcb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,13540207406371123019780),(1,16711852185),(2,9002979499000416378982),(4,1085497817156272224),(5,2040049),(6,228),(7,7010587002410225524839),(8,128657491853459),(9,128657491853475),(10,77682671442755204014456934),(11,4949440321890210778437801510862944),(12,11879653534),(13,100063612108854),(14,402940849268354577346046335317871721447449),(15,16644489343),(16,1126034062429536421),(18,337600155684990430326136287771849019670624),(19,212945636025510547506212257796),(20,5192893603064491878537719695859809),(21,959367336212717664),(22,1121522214451314790),(23,16107511920),(24,819738703185780777),(25,72844532923831089879826535),(26,1153041915560050814),(27,1121522214585532518),(29,9482747976102569623648),(30,1153050709974827110),(32,4722929494951983808553),(33,136351723749416),(35,1130539859603079288),(36,83572548509828),(37,74962034887748883613417568),(38,92369178402948),(39,117108257054844),(40,9261269945377446936673),(41,141295298150496),(43,118209782243472),(44,1099002565839011995),(45,12282306713),(46,819721108516683800),(47,16174686366),(50,74961259692093942018670617),(54,1153054008510111904),(56,17181605972),(57,9445858986054938247264),(59,633897541549340921010334974048),(61,77380144857966264442257505),(65,136897855725665),(67,332153145065476020837921207212002868117528),(69,1376296),(70,186923151433747),(73,1531274456545304581),(80,136351656640615),(83,972870438983245957),(95,819742003801809042),(96,963857191877664914),(98,74961259890282565347508326),(102,1121524408642084889),(106,136905573474400),(108,100066833408040),(110,10805747849),(111,1085497817156223072),(115,72844274606351017906864224),(119,348490354744350640868471106928589753073760),(122,8449581680389629862036),(123,968391031161602144),(125,1044961019644944517),(126,777458384009640971177858039814),(130,77379185492124655980363872),(131,117111747002517),(134,16644489340),(137,1130520614727041120),(138,16711360608),(139,100615582613625),(140,1031441423663308896),(142,8892326039662778892384),(143,207266532794481),(152,10805780576),(153,10805715040),(154,725166411626971233),(155,1099004215442088038),(157,783718705347731559),(158,136903492878432),(159,824255499570495584),(163,6896593738639138263579357614973013),(165,8892308039558390743136),(166,9003074083387744747622),(169,122609975935072),(173,125909316288644),(175,12214829177),(178,77380144830940816575168608),(180,8818120196712530018352),(181,1067479020398936176),(182,92919941062758),(184,96218610196582),(187,122610244370528),(188,100616522457190),(189,100617059360870),(191,783718705347706983),(192,229256563884117),(194,633900866759535753524337754208),(199,42540245367341943944553059753365651552),(202,74960153013567903211913318),(203,1126025815018365030),(204,1080980467190988896),(207,8560050449808729768068),(208,8892393620596231430240),(211,172627486793763),(213,9445858983856384753760),(216,141303418437728),(217,8892375604550803562701),(218,12013568124),(219,10921224683487293153288),(222,125906363555973),(223,10920972421984172711972),(226,112710814679172),(231,1071982619758215270),(236,131953610137712),(237,1085497817693896824),(240,129757741752453),(241,8892375590801404575846),(242,73753145912060812570427555),(246,77380255551942604891988070),(250,819747501359702073),(253,604181237987510216786443436183),(254,968374537145278590),(257,72846340920951686522781792),(265,9261337509270549151846),(269,1153058959533727870),(272,16846250110),(276,125905424031891),(280,563009333223923780),(281,172631848869919),(282,16846119038),(285,12819292286),(287,12819095678),(288,134151761322132),(290,1153058958459986046),(295,1099002568859410610),(296,616545222288380319268761935896),(301,108312768168068),(306,17249017982),(307,136353804124215),(309,125906363687014),(313,131953274978463),(315,614075690214290367068630876262),(316,141304090452094),(317,17248952446),(319,100615515480088),(320,1753287),(321,1630311),(323,207262640013320),(325,132507191197798),(326,15347943297296510517273),(327,15348200006873317146649),(328,132507192090750),(329,132507191599230),(330,131403384602726),(331,129203489095812),(334,9150562425799770374199),(336,120407396073604),(337,9224471013031261913220),(339,1053968221517553861),(340,122610245099646),(341,633899053481513820926045339853),(349,131407411134566),(352,17248010336),(356,122606217838688),(362,1153052361390276734),(365,114912723607648),(366,1153058959533785214),(367,132505178087520),(375,1153058958460043390),(381,1044961022195704019),(384,1153058959534047358),(386,1080995317913337983),(392,604184865318429912088492261508),(395,12818972798),(399,138004414546047),(408,119311307055200),(409,75264081771609218152915046),(411,1117012018962530401),(413,117112149655684),(421,1153043563149246575),(432,121510733455456),(433,121510330736736),(436,121510666272865),(438,824251101054394471),(465,122609573568608),(468,1085471975613513824),(471,9445732885816805687392),(474,15369789542),(494,131407277514854),(499,1071984269831225446),(500,1071984269830963302),(501,1044959371652808806),(504,132506789388390),(505,136904835899494),(506,128108473950310),(517,1117024664620957799),(522,136353804124263),(530,1117009816449097848),(546,13503584176538450182190),(551,132507191599206),(555,1080995317913337959),(560,824256598612508774),(563,13577380161132323151920),(626,572025878663061529),(652,17248952416),(653,117108324352147),(661,3481897),(662,4722929492202399236121),(663,3547417),(667,3481969),(668,9003096605238198829158),(670,131955623403632),(674,633898146455026643036596387936),(678,64986810284773576847548519),(680,68727060733977),(681,3547433),(687,3383611),(692,229256765349973),(693,72846340952480183121256612),(698,3416405),(701,16107864176),(702,3449173),(712,4722929494951648165929),(719,136347495350312),(724,963859390498111574),(727,8560320671284265689221),(730,3449209),(735,89070240825468),(748,1693423836755992601),(751,73752592523240602864861316),(754,8707894651364685938852),(787,1031440874243145830),(790,11678261344),(796,9445818463007228428457),(805,11678261401),(823,983098),(826,1117021365079736440),(838,108312969625746),(840,8620628266417277918708865232928816),(855,9445732883617581105248),(860,1044959372726550630),(862,100616992088208),(866,140754200338534),(884,1071984266945257574),(934,954852741401976978),(961,131955757547623),(967,1085496718383431782),(968,8560320698775009304709),(978,4722911440966223314964),(979,38690090591953144298782740),(983,229256563884124),(986,10330613561230281089044),(995,118209782268051),(997,12987084350772745044000),(1006,576529479364116521),(1010,576529479028613145),(1023,819750800968704165),(1027,14362787961),(1037,15347943288499343638548),(1039,118210252169363),(1042,140754200223957),(1043,68727060832297),(1044,17181909224),(1047,16644751463),(1051,1053962173263822902),(1052,963857191877664917),(1054,1072129825247896369390158028808),(1058,963870936511217766),(1064,136351455412344),(1067,1080992568060772464),(1069,128657491853436),(1072,9003074083389556687011),(1073,10920724723454978629667),(1083,1126034062429610131),(1087,134152700854420),(1100,4722929494952856354864),(1105,14362312807),(1106,12752183462),(1112,140754200338601),(1113,9224471039423098298546),(1121,73753182904656193365115084),(1125,1085493416090214536),(1133,1711437685778686060),(1136,9003096604688644874404),(1139,68726725189657),(1141,1116993324915392632),(1162,9003002016999425630355),(1172,563012083076833305),(1187,1117008714118381652),(1192,68727060832281),(1200,16712007896),(1202,12544348973407935168532),(1206,136903761911961),(1207,136904768659655),(1219,74961333771843249326030968),(1243,1116981778298609784),(1250,1117018612743422072),(1256,1080989815724458096),(1257,10921224619164856254472),(1259,208915733127265),(1262,1080981019430133872),(1266,118210252169369),(1269,8560320698774942154884),(1276,963858841145106578),(1283,1711438235534499932),(1291,1085497817693896837)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446871 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x5641eb8271031d 0x341da84a307ea 0x12a44a882c101b2 0x67a032c06508ba) (w 0x5644288205018a 0x19431e83f50f22 0x3406383b50946 0xa04154856a80cb)) (q (w 0xf9c18080630ffe 0x9ec0f1821307d2 0xed41f881b30516 0x12a40ec8067801a) (w 0x47c25f40698306 0x31c01880690a0a 0x11e42a2403180ca 0xd8417382ff004a))) (q (q (w 0xfc42b5853907ae 0xed425186fb00a6 0x96006842502aa 0x99a029c4b50cb1) (w 0x1bec4a882c101de 0xc432c805300ce 0x31c25180650306 0xfc44704031801a)) (q (w 0x22cc1404065801a 0xa2c0d9821307ce 0x341da84a307e2 0xc6018810c80d3) (w 0x56411482410621 0xed425183f50f22 0x187a03ac00d013e 0x195a040c607095e)))) (q (q (q (w 0xd6c25786250082 0x209c37d40858a0e 0x216042863d011f 0x5740aa833b0041) (w 0x214010c1190226 0x7c040807500ce 0x3401883b50946 0x196c25a8066803f)) (q (w 0x1fc000406780ea 0x6fc2df8039088a 0x8140a28155031a 0x107c21081e1036a) (w 0x14dc431846708d2 0x12fc2de85b90aa6 0x17f425182d30a16 0x8400681dd0432))) (q (q (w 0x128c03386fd096a 0x18fc04f865b076a 0x1c04310800d00ea 0x1ca000c031003e) (w 0x16200fc2c1046a 0x261c05d851b0472 0x109443f815d138a 0x8600681f30946)) (q (w 0x794018c44f0359 0x5540bc86e90286 0xbc44a386d70042 0xfc40f983b50946) (w 0xb7c1014039801a 0x113c1b0824f0d7a 0x1e3c1f389c50cea 0x1394012828110fe))))) (q (q (q (q (w 0x12a430f8039061e 0x11740f9826b0946 0x341f883b50366 0xe6251800c804b) (w 0x3202cc49d0019 0x5640064067894a 0x1d61ff800c80e7 0x3203fc3d90019)) (q (w 0xf3c006408184ea 0x2561e8800c810b 0x3204bc2710019 0x554006409d886a) (w 0x2ae0ae800c8153 0x32056c3d70019 0x179400640af8866 0x2e6348800c816f))) (q (q (w 0x3205ec8b10019 0x271400640c3854e 0x326461800c818b 0x32069c8610019) (w 0x78400640d79196 0xb6016800c81b3 0x3206dca170019 0xfcc00640e38d8a)) (q (w 0x3a61f8800c81cb 0x32075c9d10019 0x53400640ed876a 0x3c61fa800c81df) (w 0x3207cc26b0019 0x16bc00640ff837a 0x40e17d800c8203 0x32084c6270019)))) (q (q (q (w 0x15ac006410b8452 0x43e155800c821b 0x32088c1370019 0x76c006411b83da) (w 0x3d607a800c823f 0x3201bc0370019 0xec006412182ca 0x48e31c800c8077)) (q (w 0x32093c1cf0019 0x5ac0064129828e 0x3ee07d800c8257 0x32096c3330019) (w 0x464006412f8366 0x4de0c7800c8233 0x3209cc1970019 0x56c006414193d6))) (q (q (w 0x15c03181ac801b 0x2a40bc814303ca 0x3b401c82e50042 0x1064182402183e6) (w 0x3b41f583e702f6 0x154c4e9812680af 0x281c00885cd0832 0xc2c1a8836106c6)) (q (w 0xa0401f8057010a 0x31419d81391252 0x109443f81450156 0x77427d8021108a) (w 0x12a430f86fb0856 0x3e40458039004a 0x96058851a8043 0x49e07f834f0542)))))) (q (q (q (q (q (w 0xc7c0798025052d 0x2a419d8139024e 0x3fc230887f00c2 0x7cc01c8021013e) (w 0x51400e40218002 0x16f443f852f0aa6 0x4943d384bf0112 0x7cc10780a5043a)) (q (w 0x10430e401d8a0e 0x76283835b003a 0x21fc1b1891501d5 0x30c01c89dd10ae) (w 0x16f401f883c804b 0x1414030c21d097e 0xf40e9802504fe 0xb0400f862d04aa))) (q (q (w 0x3e40458039003a 0x5ec0f9820f00d2 0x9611d88a502f2 0xf4061804b0615) (w 0x2ac160801f0676 0x1094215887f1252 0xe4012861f0df6 0x22940bc81f300d2)) (q (w 0xda408940258476 0xa8c15081c50bbe 0x9404f80ff0162 0x8ec452820f02f2) (w 0x40f980390042 0x8440db887e8043 0x3443da80a50112 0x17642de852f0aa6)))) (q (q (q (w 0x8740f98501024a 0x1f1c35c4025807e 0x7bc073404b81da 0x12c0bd862d0d7a) (w 0x3a42df804d00aa 0x20405580ac8113 0x19401840818072 0x2a40bc86e90286)) (q (w 0x3b431080250112 0x13c07481f301f2 0xe4074812f0102 0x9607c808b01da) (w 0x13fc030804f0c41 0xe401286fd03ba 0x7ea012c0f90116 0xd8c139887f002e))) (q (q (w 0x216c061813f020e 0x142c01e801f0c5a 0xe4310806109ee 0x1a437e81dd041e) (w 0x5e40bd80f90116 0x7cc012823b114a 0x3fc05885be802f 0x22941078179002e)) (q (w 0x8438080250476 0x4b2000c00103e6 0x25bc132803700e6 0x9e200bc0e501c6) (w 0x126c1f3802180ae 0x7cc414810312de 0x2c072801712c2 0x607680390002))))) (q (q (q (q (w 0x1912012c075005d 0xbe000868f095e 0xf9c09582a90501 0x46c109807b0602) (w 0x1bf413d828b01d2 0x12a4347403181da 0xa1c2ec40378002 0x14140888629007e)) (q (w 0xe40f980690d16 0x182c349825704b2 0xdc01780010d1e 0xf9c0108138806f) (w 0x20a44b0896f0206 0x39400580ed002e 0x12b433d4017806e 0x5c00280010d1e))) (q (q (w 0x9da000c02f0072 0xc000400591d6 0x1cc0774001802e 0x2d4070401780ce) (w 0x40402283370032 0x192c12d80a70136 0x1cc0b8816d015a 0x407681090216)) (q (w 0x141c296401980ce 0x12bc326865b0c0e 0x64056841f04c6 0x3b40788073002e) (w 0x20da010c0670002 0x84c05783010552 0xf9c08782810192 0x3b414580e904f6)))) (q (q (q (w 0x10429e402f8002 0x18941ab8507005e 0x84257864d0cb6 0x8603384a90002) (w 0x2442e3857d12c9 0x107c131861f09ba 0x1cc00b80ad0032 0xd5407680f100ce)) (q (w 0x401086c90e02 0xbe01080528033 0x32418082a9023d 0xf9c08782810426) (w 0x3b414580e904f6 0x142402040378002 0x19c01780370df6 0x1c041aa80190c7a))) (q (q (w 0x6600080210d92 0xd5407480410df5 0x612010c0010d92 0xbe076828b0362) (w 0xa2c0d8810f0425 0x3a4017848701da 0xbc1608136805f 0x3b403980ad056e)) (q (w 0x5e00b806701e2 0x12fa01cc0190952 0xd7450385c70b6a 0x14f428282c100e2) (w 0x12a40fa8001005e 0x201a01ec0390032 0xd742c882cd020a 0xb0409880710116))))))) (q (q (q (q (q (q (w 0x4017853d0a0a 0x642548039007a 0xf6029803982be 0xaec18b82db0ce9) (w 0xe418082ef075e 0x11601e80190582 0xbac19083dd026d 0x8fc05f84bb0dae)) (q (w 0x21dc18082ef018a 0x3b414c823502ee 0x196403382c1005e 0x13e01c8019007a) (w 0x18b418b829505a9 0x54c13340538266 0x1ebc0a2828e80af 0xacc157842b00fe))) (q (q (w 0x3b402283af008e 0x19c160802f0df6 0xf402b835d042e 0xe436480190cb2) (w 0xb0402940618002 0x7740c0828c80a7 0xad4215807f028a 0x14c030836b0572)) (q (w 0x187c10b804f00ae 0x196400086c901da 0x19c380802f0df6 0x6401e80170c7a) (w 0x98c118404f8072 0x21dc21b80c500fe 0x3b414c82a5046a 0xbc37d842b00ce)))) (q (q (q (w 0x1b241ae8019007a 0x14e01c87010002 0xb6c23183170695 0x1141d78047059a) (w 0xb0401c802f0df6 0x1962022c03d0032 0xe400c803d00ae 0xdac14e86ae808f)) (q (w 0x14dc0298047008a 0x7741ae84dd0b92 0x18f402781310856 0x1bec32c82c1002e) (w 0x1c0400c803d005e 0x5e00080390d92 0x19c038827b0039 0x15a440d40198476))) (q (q (w 0x141c0488125043a 0x294000801904fe 0x7cc11d820f0116 0x1f9413f401981f2) (w 0x66403885050856 0x400c802f0582 0x18b200cc0170952 0x74c0ee82550062)) (q (w 0x13dc2a0852b0316 0x29401f87a5019e 0x834107816102f6 0x18fc11d8091043a) (w 0x12a400c86cb0c42 0x7cc033800101f2 0x12b42d44019802e 0x229410781790162))))) (q (q (q (q (w 0x7cc254823b13ca 0x6600b801901fe 0x32a00ec24f0405 0x49401f8093004e) (w 0x26dc04340278122 0x8cc0d380270c3e 0x2ec11582390cde 0x2ac062898705da)) (q (w 0x15f404681290152 0x171c36b855f0a5e 0x12cc01085c10b9a 0x81c07684fd13ae) (w 0xd5403380430d1e 0x7cc00c80010d92 0xdc0474021802e 0x5c03380430042))) (q (q (w 0x8600c87010032 0x21fc0a080230159 0x19c00b800101da 0x1f409080548047) (w 0x18b435e82df03de 0x314026804b02f6 0x3a428c80230156 0x6401080430306)) (q (w 0x13ec3f24023802e 0x187c01186fb0856 0x6438080010d92 0x37c00e811e8047) (w 0x3b407482df0342 0x140f9819500ce 0x7600b80ff0032 0xb4421f855f01f9)))) (q (q (q (w 0x236c3ee88990b82 0x1bec21581dd09f6 0x14037822b003a 0x17e401180ff032a) (w 0x5c01080430d1e 0x7600c866f0e02 0x154430f80ff0009 0x7411d802f0df6)) (q (w 0x1c0400b80010d92 0x322002c0190042 0xf9c00a829b081e 0x2544309401592da) (w 0x10404540178d96 0xd5c215892904a2 0x22c0ee80b88033 0xbd4131802d00e6))) (q (q (w 0x1f2c2c3858b0aea 0x1884048812505a6 0x15ec00b83570032 0xec27b800b0002) (w 0x39426584c704ca 0x132c00a800500b2 0x16400080ed098e 0x1b2000c00501ca)) (q (w 0x8ec02d803304f6 0x12c400040058002 0x16413284c6802b 0x42a68986802f) (w 0x16c13d80288033 0x200ec0010476 0x2403b40218956 0xc5c16f81230906)))))) (q (q (q (q (q (w 0x1202004c1eb0582 0x30c05b4023813a 0xb541228291091e 0x14416a40278476) (w 0x2612480088053 0x37402480fb0409 0x241d4825500c6 0x1cc01281eb01ae)) (q (w 0x2004c27b00ce 0x8438040258972 0x4f44738070805b 0x99432d842b12a2) (w 0x9432c801b0c0e 0xb72017c021002a 0x20c2c840298052 0x22c1ab82d30cb6))) (q (q (w 0x6c02e8265017a 0x31c00a80250cb2 0x28200dc021005e 0x84017801b022a) (w 0x64062401b8002 0x167c0c180a90156 0x28a00cc01b040e 0x1c00980d3012e)) (q (w 0x18c240817f0522 0x47c12a813500f2 0x207c01a887f00be 0x2294033801903fa) (w 0x81c2cf81830476 0x187c4a886fb04f6 0x54010801b03e6 0x401084150002)))) (q (q (q (w 0x20943c14007805a 0x1c132800b0af6 0xd6c0208001002a 0x99405e808b0106) (w 0x228a005c015000e 0x18840668071104a 0x1c13280170016 0x2003c001002a)) (q (w 0x5411d89e5105e 0x5a2005c01b000e 0x15ec014842b03ba 0x2c00182650106) (w 0x7cc10780b313ca 0x1c02d801d0116 0x228c00a801b0476 0x5411d800713ca))) (q (q (w 0x1212001c0010036 0xc2c0a58085012a 0x19c43f8003060e 0xcec0f3811d0036) (w 0x19c43f80a90276 0x8ec10680030582 0x1e000801b03e6 0x9a005c0db01b1)) (q (w 0xb24086813f08ee 0x26441c800d13f2 0x3dc005800703fe 0x83c160801f0506) (w 0x2400d81f30476 0x1e000845d0006 0xb5402f82930751 0x8ec0f9815303fa))))) (q (q (q (q (w 0x2e00182c10036 0x8841d180230021 0x30409f821b05aa 0xb0403581e70526) (w 0x8ec1078003003e 0x2e005801b03e6 0x5fc007874d10fd 0x24003800b0276)) (q (w 0x7cc106806708ba 0x4001801b0476 0x8840e68456800f 0x40a981ab05aa) (w 0x834003882f0013 0x6c11d82c103e6 0x2e0008003002a 0x1c425b85510c29))) (q (q (w 0x24005813d0332 0x8ec160820d000e 0xc00d81f3002a 0x2a4346400b8002) (w 0x464198802b01ea 0x3e001801b013e 0x102c006813b0281 0x14106836d0386)) (q (w 0x3c00a823b027e 0x35407f805b0262 0x6c0f980670016 0x228a002c0010006) (w 0xb04003820d0012 0x6c0f980150476 0x600080050006 0xc06a81170e01)))) (w 0x4002801b00ce 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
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
  intro h14 h22 h36 h44 h52 h59 h92 h93 h94 h100 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u96 := (R (R u94 (R (R (R Z1550 u78 78) u86 86) u93 93) 94) u126 126)
  have u90 := (R (R u94 (R (R (R Z1551 u78 78) u86 86) u93 93) 94) u126 126)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have u26 := (R u90 Z1288 90)
  have good : Claims4 f s2446871 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u94 (R u90 Z1332 90) 94),Z2688,Z3937⟩,⟨(R u65 Z415 65),(R Z1813 u100 100),Z2909,Z4090⟩,⟨(R u14 Z670 14),Z2161,Z3270,(R Z4165 u126 126)⟩,⟨Z969,Z2415,Z3713,Z969⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1468 u25 25) u30 30),(R u22 Z2757 22),(R Z3958 u126 126)⟩,⟨(R u90 Z486 90),(R u101 Z1898 101),(R u121 (R u90 Z2976 90) 121),Z4117⟩,⟨(R u14 Z759 14),(R Z2222 u123 123),(R u96 Z3310 96),(R u14 Z759 14)⟩,⟨(R Z1021 u92 92),Z2468,Z3823,(R Z1021 u92 92)⟩⟩,⟨⟨Z178,Z1597,Z2811,Z3998⟩,⟨Z541,(R u37 (R u7 Z1973 7) 37),Z3092,Z4133⟩,⟨(R u65 Z851 65),(R u101 Z2307 101),Z3436,(R u65 Z851 65)⟩,⟨(R u71 Z1158 71),Z2541,Z3873,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 (R u65 Z1704 65) 101),(R Z2881 u52 52),(R Z4055 u93 93)⟩,⟨(R Z593 u92 92),(R Z2059 u100 100),Z3211,Z4149⟩,⟨Z917,Z2356,Z3593,Z917⟩,⟨Z1201,Z2630,Z3919,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1362 u25 25),(R Z2697 u100 100),(R Z3944 u93 93)⟩,⟨Z440,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u121 Z2932 121),Z4094⟩,⟨(R (R u14 Z678 14) u30 30),Z2167,Z3278,(R (R u14 Z678 14) u30 30)⟩,⟨(R Z994 u52 52),Z2427,Z3760,(R Z994 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1473 u25 25) u61 61),(R u22 Z2766 22),Z3985⟩,⟨Z500,(R u37 Z1908 37),(R u59 (R u57 Z3000 57) 59),Z4121⟩,⟨Z791,Z2255,Z3328,Z791⟩,⟨(R u22 Z1032 22),Z2479,Z3829,(R u22 Z1032 22)⟩⟩,⟨⟨(R Z189 u100 100),(R u96 (R u94 Z1635 94) 96),Z2834,Z4039⟩,⟨Z557,(R u101 (R u71 Z1999 71) 101),(R (R Z3101 u92 92) u123 123),Z4137⟩,⟨Z868,(R u101 Z2316 101),Z3501,Z868⟩,⟨(R u71 Z1169 71),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3877,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z328 71),(R u36 Z1726 36),(R Z2885 u52 52),(R Z4059 u93 93)⟩,⟨(R Z598 u92 92),(R u121 Z2100 121),Z3253,Z4153⟩,⟨Z940,(R (R Z2379 u78 78) u126 126),Z3651,Z940⟩,⟨(R u96 Z1225 96),(R Z2642 u123 123),Z3924,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1391 u92 92) u123 123),(R u101 Z2732 101),Z3950⟩,⟨(R u14 Z453 14),(R u37 Z1880 37),(R u121 Z2940 121),Z4098⟩,⟨(R u71 Z736 71),Z2201,Z3296,(R u71 Z736 71)⟩,⟨Z999,Z2435,Z3764,Z999⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1566,(R u22 Z2773 22),Z3990⟩,⟨Z522,(R u101 Z1933 101),(R u59 (R u57 Z3010 57) 59),Z4125⟩,⟨(R u96 Z803 96),Z2262,Z3384,(R u96 Z803 96)⟩,⟨(R u22 Z1092 22),Z2486,Z3858,(R u22 Z1092 22)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R u96 (R u94 Z1647 94) 96),Z2841,Z4043⟩,⟨(R Z571 u44 44),(R u36 Z2023 36),(R u121 Z3143 121),Z4141⟩,⟨(R u90 Z892 90),Z2329,Z3514,(R u90 Z892 90)⟩,⟨Z1177,Z2586,Z3888,Z1177⟩⟩,⟨⟨(R u71 Z365 71),Z1755,Z2889,(R (R Z4063 u93 93) u126 126)⟩,⟨Z638,Z2117,(R Z3260 u123 123),Z4157⟩,⟨Z950,Z2383,Z3658,Z950⟩,⟨(R Z1231 u86 86),Z2674,Z3929,(R Z1231 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1403,(R u101 Z2740 101),Z3954⟩,⟨(R u90 Z476 90),(R u101 Z1891 101),(R u121 Z2944 121),Z4102⟩,⟨(R u71 Z749 71),(R Z2217 u123 123),(R u96 Z3300 96),(R u71 Z749 71)⟩,⟨Z1012,(R Z2460 u44 44),Z3780,Z1012⟩⟩,⟨⟨(R u36 Z157 36),(R u96 Z1585 96),(R (R Z2804 u86 86) u126 126),Z3994⟩,⟨Z531,(R u101 Z1939 101),(R u59 (R u57 Z3014 57) 59),(R Z4129 u126 126)⟩,⟨(R u1 Z823 1),(R Z2271 u100 100),Z3390,(R u1 Z823 1)⟩,⟨(R (R u22 Z1102 22) u30 30),(R u121 Z2523 121),Z3862,(R (R u22 Z1102 22) u30 30)⟩⟩,⟨⟨(R u7 Z315 7),(R u37 (R u1 Z1672 1) 37),Z2856,Z4047⟩,⟨Z579,Z2051,(R (R (R Z3181 u30 30) u58 58) u61 61),(R Z4145 u126 126)⟩,⟨(R u90 Z905 90),(R u14 Z2344 14),Z3572,(R u90 Z905 90)⟩,⟨Z1189,Z2592,Z3906,Z1189⟩⟩,⟨⟨(R u71 Z369 71),(R Z1761 u100 100),Z2901,Z4086⟩,⟨(R u14 Z661 14),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3265,Z4161⟩,⟨Z958,Z2392,Z3675,Z958⟩,⟨(R u121 Z1276 121),Z2680,Z3933,(R u121 Z1276 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u94 (R u90 Z1333 90) 94),Z2691,Z3938⟩,⟨(R u65 Z427 65),(R Z1814 u100 100),Z2910,Z4091⟩,⟨(R (R u14 Z675 14) u30 30),Z2164,Z3272,Z4166⟩,⟨Z970,Z2418,Z3715,Z970⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1469 u25 25) u30 30) u61 61),(R u22 Z2760 22),Z3959⟩,⟨(R Z488 u78 78),(R u101 Z1899 101),(R u121 Z2980 121),Z4118⟩,⟨(R u14 Z769 14),Z2250,Z3319,(R u14 Z769 14)⟩,⟨(R Z1022 u92 92),Z2470,Z3824,(R Z1022 u92 92)⟩⟩,⟨⟨Z179,Z1598,Z2815,(R Z4034 u93 93)⟩,⟨Z544,(R u37 (R u7 Z1974 7) 37),Z3095,Z4134⟩,⟨Z859,(R u101 Z2310 101),Z3437,Z859⟩,⟨(R u71 Z1161 71),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3874,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1712,(R Z2882 u52 52),(R Z4056 u93 93)⟩,⟨(R Z595 u92 92),(R Z2060 u100 100),Z3239,Z4150⟩,⟨Z919,Z2366,Z3611,Z919⟩,⟨(R u96 Z1213 96),Z2636,Z3920,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1384,(R Z2698 u100 100),Z3946⟩,⟨(R u14 Z441 14),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u121 Z2933 121),Z4095⟩,⟨(R u7 Z716 7),Z2168,Z3281,(R u7 Z716 7)⟩,⟨(R Z995 u52 52),Z2430,Z3761,(R Z995 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1553,(R u22 Z2768 22),Z3986⟩,⟨Z503,(R u37 Z1911 37),(R u59 (R u57 Z3001 57) 59),Z4122⟩,⟨(R u96 Z794 96),Z2256,Z3335,(R u96 Z794 96)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u93 93),Z2482,Z3830,(R (R (R Z1070 u69 69) u86 86) u93 93)⟩⟩,⟨⟨(R Z190 u100 100),(R u96 (R u94 Z1636 94) 96),Z2836,Z4040⟩,⟨(R Z568 u44 44),(R u101 (R u71 Z2000 71) 101),(R (R Z3102 u92 92) u123 123),(R Z4138 u126 126)⟩,⟨(R u22 Z871 22),(R u101 Z2317 101),Z3509,(R u22 Z871 22)⟩,⟨(R u71 Z1172 71),(R (R Z2567 u52 52) u58 58),Z3878,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u36 Z1727 36),Z2886,(R Z4060 u93 93)⟩,⟨(R u14 Z602 14),(R u121 Z2102 121),Z3257,Z4154⟩,⟨Z945,(R (R Z2380 u78 78) u126 126),Z3653,Z945⟩,⟨(R u96 Z1226 96),(R Z2644 u123 123),Z3926,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1392 u92 92) u123 123),(R u101 Z2734 101),Z3951⟩,⟨Z455,(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),(R Z4099 u126 126)⟩,⟨(R u71 Z739 71),Z2203,(R u96 Z3297 96),(R u71 Z739 71)⟩,⟨Z1000,(R Z2456 u44 44),Z3775,Z1000⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1569,Z2780,Z3991⟩,⟨Z525,(R u101 Z1934 101),(R u59 (R u57 Z3011 57) 59),Z4126⟩,⟨(R u96 Z804 96),Z2265,Z3385,(R u96 Z804 96)⟩,⟨(R u22 Z1095 22),Z2487,Z3859,(R u22 Z1095 22)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R u96 (R u94 Z1648 94) 96),Z2843,Z4044⟩,⟨(R Z572 u44 44),(R u36 Z2028 36),(R (R Z3155 u93 93) u126 126),Z4142⟩,⟨Z894,(R u14 Z2339 14),Z3515,Z894⟩,⟨Z1182,Z2588,Z3895,Z1182⟩⟩,⟨⟨(R u71 Z366 71),Z1757,Z2892,(R Z4064 u93 93)⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3262 u123 123),Z4158⟩,⟨Z952,Z2385,Z3663,Z952⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2675,Z3930,(R u121 (R u90 Z1265 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1404,(R u101 Z2746 101),Z3955⟩,⟨(R u90 Z480 90),(R u101 Z1892 101),(R (R u121 Z2945 121) u123 123),Z4114⟩,⟨(R u71 Z751 71),(R Z2219 u123 123),Z3307,(R u71 Z751 71)⟩,⟨(R Z1017 u92 92),(R Z2461 u44 44),Z3782,(R Z1017 u92 92)⟩⟩,⟨⟨Z158,(R u96 Z1586 96),Z2806,Z3995⟩,⟨Z535,(R u101 Z1941 101),(R u59 (R u57 Z3015 57) 59),Z4130⟩,⟨(R u65 Z840 65),(R Z2275 u100 100),Z3424,(R u65 Z840 65)⟩,⟨(R u7 Z1139 7),(R u121 Z2525 121),Z3863,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z316 7),(R u101 (R u65 Z1692 65) 101),Z2858,(R Z4048 u126 126)⟩,⟨Z581,Z2052,(R (R Z3182 u30 30) u61 61),Z4146⟩,⟨Z906,(R u14 Z2345 14),Z3583,Z906⟩,⟨(R u22 Z1194 22),Z2594,(R Z3907 u93 93),(R u22 Z1194 22)⟩⟩,⟨⟨(R u71 Z370 71),Z1765,Z2903,Z4087⟩,⟨(R u14 Z663 14),Z2145,Z3266,Z4162⟩,⟨Z961,Z2409,Z3708,Z961⟩,⟨(R u121 Z1277 121),Z2682,Z3934,(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u90 Z1338 90) u92 92),(R Z2694 u100 100),Z3940⟩,⟨(R u65 Z428 65),(R (R (R u36 Z1839 36) u44 44) u52 52),Z2911,Z4092⟩,⟨(R (R u14 Z676 14) u30 30),Z2165,Z3275,(R Z4167 u126 126)⟩,⟨(R Z992 u52 52),Z2420,Z3756,(R Z992 u52 52)⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1470 u25 25) u30 30) u61 61),(R u22 Z2762 22),Z3982⟩,⟨Z493,(R u101 Z1901 101),(R u121 (R u90 Z2981 90) 121),Z4119⟩,⟨(R u14 Z771 14),Z2252,Z3321,(R u14 Z771 14)⟩,⟨(R u22 Z1025 22),Z2472,Z3827,(R u22 Z1025 22)⟩⟩,⟨⟨Z181,(R Z1605 u93 93),Z2832,Z4036⟩,⟨Z545,(R u101 (R u71 Z1988 71) 101),(R Z3099 u123 123),Z4135⟩,⟨Z864,(R u101 Z2311 101),Z3439,Z864⟩,⟨(R u71 Z1163 71),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3875,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z322 71),(R u36 Z1723 36),Z2883,(R Z4057 u93 93)⟩,⟨(R Z596 u92 92),(R u121 Z2093 121),Z3246,(R Z4151 u126 126)⟩,⟨Z922,(R Z2376 u126 126),Z3620,Z922⟩,⟨Z1215,Z2639,Z3922,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1389 u92 92) u123 123),Z2700,Z3947⟩,⟨(R u14 Z447 14),(R u37 Z1873 37),(R u121 Z2934 121),Z4096⟩,⟨(R u7 Z720 7),Z2169,(R Z3289 u32 32),(R u7 Z720 7)⟩,⟨(R Z996 u52 52),Z2432,Z3762,(R Z996 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1564,(R u22 Z2771 22),Z3988⟩,⟨Z519,Z1931,(R u59 (R u57 Z3002 57) 59),Z4123⟩,⟨(R u96 Z801 96),Z2259,Z3337,(R u96 Z801 96)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),Z2484,Z3831,(R (R (R Z1073 u69 69) u86 86) u93 93)⟩⟩,⟨⟨(R Z191 u100 100),(R u96 Z1641 96),Z2837,Z4041⟩,⟨(R Z569 u44 44),Z2011,(R (R Z3103 u92 92) u123 123),Z4139⟩,⟨(R u22 Z876 22),(R u101 Z2320 101),Z3510,(R u22 Z876 22)⟩,⟨(R u71 Z1174 71),Z2580,Z3879,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u36 Z1728 36),Z2887,(R Z4061 u93 93)⟩,⟨(R u14 Z605 14),(R u121 Z2106 121),(R Z3258 u123 123),Z4155⟩,⟨Z947,(R (R Z2381 u78 78) u126 126),Z3654,Z947⟩,⟨Z1227,(R Z2645 u123 123),Z3927,Z1227⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1393 u123 123),(R u101 Z2736 101),Z3952⟩,⟨(R u90 Z469 90),(R u101 Z1889 101),(R u121 Z2942 121),(R Z4100 u126 126)⟩,⟨(R u71 Z740 71),Z2205,Z3298,(R u71 Z740 71)⟩,⟨Z1003,(R Z2457 u44 44),Z3776,Z1003⟩⟩,⟨⟨Z141,(R Z1578 u32 32),Z2791,Z3992⟩,⟨Z526,(R u101 Z1936 101),(R u59 (R u57 Z3012 57) 59),Z4127⟩,⟨(R Z806 u78 78),Z2268,Z3386,(R Z806 u78 78)⟩,⟨(R (R u22 Z1098 22) u30 30),(R u121 Z2516 121),Z3860,(R (R u22 Z1098 22) u30 30)⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R u96 (R Z1657 u92 92) 96),Z2850,Z4045⟩,⟨Z573,(R u36 Z2029 36),(R (R Z3179 u58 58) u61 61),Z4143⟩,⟨(R u90 Z899 90),Z2341,Z3528,(R u90 Z899 90)⟩,⟨(R u22 Z1183 22),Z2589,Z3896,(R u22 Z1183 22)⟩⟩,⟨⟨(R u71 Z367 71),Z1758,Z2897,Z4083⟩,⟨(R u14 Z653 14),(R (R Z2139 u41 41) u44 44),(R Z3263 u123 123),Z4159⟩,⟨Z954,Z2388,Z3665,Z954⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2677,Z3931,(R u121 (R u90 Z1270 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1414,Z2748,Z3956⟩,⟨Z481,(R u101 Z1895 101),(R u121 Z2974 121),Z4115⟩,⟨Z754,(R Z2220 u123 123),(R u96 Z3308 96),Z754⟩,⟨(R Z1018 u92 92),Z2463,Z3783,(R Z1018 u92 92)⟩⟩,⟨⟨(R u36 Z160 36),(R u96 Z1588 96),Z2807,Z3996⟩,⟨Z538,(R u37 (R u7 Z1962 7) 37),Z3052,Z4131⟩,⟨(R u65 Z845 65),Z2276,Z3433,(R u65 Z845 65)⟩,⟨(R u7 Z1141 7),(R u121 Z2529 121),Z3864,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 (R u65 Z1698 65) 101),Z2859,Z4049⟩,⟨Z583,Z2053,(R (R (R Z3183 u30 30) u58 58) u61 61),Z4147⟩,⟨(R u90 Z910 90),(R u14 Z2348 14),Z3585,(R u90 Z910 90)⟩,⟨(R u22 Z1195 22),Z2626,(R Z3908 u93 93),(R u22 Z1195 22)⟩⟩,⟨⟨Z386,(R u36 Z1773 36),Z2906,Z4088⟩,⟨(R u14 Z665 14),Z2150,Z3267,(R Z4163 u126 126)⟩,⟨Z964,Z2411,Z3710,Z964⟩,⟨(R u94 (R u90 Z1319 90) 94),Z2684,(R Z3935 u126 126),(R u94 (R u90 Z1319 90) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1341,(R Z2696 u100 100),Z3943⟩,⟨Z436,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u121 Z2931 121),Z4093⟩,⟨(R (R u14 Z677 14) u30 30),Z2166,Z3276,(R (R u14 Z677 14) u30 30)⟩,⟨(R Z993 u52 52),Z2424,Z3759,(R Z993 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1472 u25 25) u30 30) u61 61),Z2764,(R Z3983 u93 93)⟩,⟨Z497,(R u101 (R Z1904 u69 69) 101),(R u121 (R u90 Z2982 90) 121),Z4120⟩,⟨(R u96 Z790 96),Z2253,Z3325,(R u96 Z790 96)⟩,⟨(R u22 Z1028 22),Z2476,Z3828,(R u22 Z1028 22)⟩⟩,⟨⟨Z184,(R u96 (R u94 Z1634 94) 96),Z2833,Z4037⟩,⟨Z546,(R u101 (R u71 Z1997 71) 101),(R (R Z3100 u92 92) u123 123),Z4136⟩,⟨(R u22 Z865 22),(R u101 Z2313 101),Z3458,(R u22 Z865 22)⟩,⟨(R u71 Z1165 71),(R (R Z2564 u49 49) u52 52),Z3876,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z327 71),(R u36 Z1724 36),(R Z2884 u52 52),(R Z4058 u93 93)⟩,⟨(R Z597 u92 92),(R u121 Z2096 121),Z3251,Z4152⟩,⟨Z926,(R (R Z2378 u78 78) u126 126),Z3644,Z926⟩,⟨(R u96 Z1217 96),(R Z2641 u123 123),Z3923,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1390 u92 92) u123 123),(R u101 Z2729 101),Z3949⟩,⟨(R u14 Z451 14),(R u37 Z1879 37),(R u121 Z2939 121),Z4097⟩,⟨(R u7 Z722 7),Z2170,Z3295,(R u7 Z722 7)⟩,⟨Z997,Z2434,Z3763,Z997⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1565,(R u22 Z2772 22),Z3989⟩,⟨Z520,(R u101 Z1932 101),(R u59 (R u57 Z3003 57) 59),Z4124⟩,⟨Z802,Z2261,Z3339,Z802⟩,⟨(R (R (R Z1074 u69 69) u86 86) u93 93),Z2485,Z3854,(R (R (R Z1074 u69 69) u86 86) u93 93)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R u96 Z1642 96),Z2839,Z4042⟩,⟨(R Z570 u44 44),(R u36 Z2022 36),(R u121 Z3142 121),Z4140⟩,⟨(R u22 Z877 22),(R u101 Z2322 101),Z3512,(R u22 Z877 22)⟩,⟨(R u71 Z1175 71),Z2583,Z3881,(R u71 Z1175 71)⟩⟩,⟨⟨Z334,Z1729,Z2888,(R Z4062 u93 93)⟩,⟨(R u14 Z609 14),(R u121 Z2109 121),(R Z3259 u123 123),(R Z4156 u126 126)⟩,⟨Z948,Z2382,Z3656,Z948⟩,⟨(R u96 Z1228 96),(R Z2646 u123 123),Z3928,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨Z35,Z1402,(R u101 Z2738 101),Z3953⟩,⟨Z470,(R u101 Z1890 101),(R u121 Z2943 121),Z4101⟩,⟨(R u71 Z748 71),Z2214,(R u96 Z3299 96),(R u71 Z748 71)⟩,⟨Z1009,(R Z2458 u44 44),Z3778,Z1009⟩⟩,⟨⟨Z155,(R u96 Z1584 96),(R (R Z2803 u86 86) u126 126),Z3993⟩,⟨Z529,(R u101 Z1937 101),(R u59 (R u57 Z3013 57) 59),(R Z4128 u126 126)⟩,⟨Z811,(R Z2270 u100 100),Z3388,Z811⟩,⟨(R (R u22 Z1101 22) u30 30),(R u121 Z2519 121),Z3861,(R (R u22 Z1101 22) u30 30)⟩⟩,⟨⟨(R u7 Z306 7),(R u37 (R u1 Z1666 1) 37),Z2855,Z4046⟩,⟨Z576,Z2031,(R (R (R Z3180 u30 30) u58 58) u61 61),Z4144⟩,⟨(R u90 Z904 90),(R u14 Z2342 14),Z3534,(R u90 Z904 90)⟩,⟨(R u22 Z1186 22),Z2591,Z3900,(R u22 Z1186 22)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1760 u100 100),Z2898,Z4084⟩,⟨(R u14 Z656 14),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3264,(R Z4160 u126 126)⟩,⟨Z956,Z2389,Z3670,Z956⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2678,Z3932,(R u121 (R u90 Z1271 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1420 u26 26) u32 32),Z2753,Z3957⟩,⟨(R u90 Z482 90),(R u101 Z1896 101),(R u121 Z2975 121),Z4116⟩,⟨Z758,(R Z2221 u123 123),(R u96 Z3309 96),Z758⟩,⟨(R Z1020 u92 92),Z2465,Z3822,(R Z1020 u92 92)⟩⟩,⟨⟨(R u36 Z161 36),(R u96 Z1589 96),Z2808,(R Z3997 u126 126)⟩,⟨Z540,(R u37 (R u7 Z1971 7) 37),(R (R (R Z3078 u44 44) u52 52) u58 58),Z4132⟩,⟨(R u65 Z849 65),(R u101 Z2304 101),Z3434,(R u65 Z849 65)⟩,⟨(R u7 Z1148 7),(R u121 Z2532 121),Z3868,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z319 71),(R u101 (R u65 Z1703 65) 101),(R Z2880 u52 52),(R Z4052 u93 93)⟩,⟨Z587,Z2057,(R (R Z3184 u30 30) u58 58),Z4148⟩,⟨(R Z913 u86 86),(R u14 Z2349 14),Z3589,(R Z913 u86 86)⟩,⟨(R u22 Z1198 22),Z2627,Z3914,(R u22 Z1198 22)⟩⟩,⟨⟨Z387,Z1791,Z2907,Z4089⟩,⟨(R u14 Z667 14),Z2158,Z3269,Z4164⟩,⟨Z966,Z2414,Z3712,Z966⟩,⟨(R u94 (R u90 Z1331 90) 94),Z2686,(R Z3936 u126 126),(R u94 (R u90 Z1331 90) 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
