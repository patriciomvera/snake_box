import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2481076 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 974935) (lf 286739) (lf 286739)) (node (lf 18143888220177) (lf 109963242962996) (lf 18143888220177) (lf 18143888220177)) (lf 11437512784544503578646) (lf 6510288969)) (node (node (lf 1302673) (lf 3211535) (lf 1302673) (lf 1302673)) (lf 99517145063557) (lf 35738356211743) (lf 140202833862875)) (node (node (lf 99516339626117) (lf 3244349) (lf 99516339626117) (lf 99516339626117)) (lf 1400875) (lf 48933166948361) (lf 108203214782563847118798918)) (node (node (lf 10404368998033204142098) (lf 3539303) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35737416572945) (lf 6107619411) (lf 1957999))) (node (node (node (lf 11074084997) (lf 2056315) (lf 11074084997) (lf 11074084997)) (node (lf 123705863938201) (lf 1523770) (lf 123705863938201) (lf 123705863938201)) (lf 106115288703129) (lf 1008925627905540248)) (node (node (lf 14026940553) (lf 3473689) (lf 14026940553) (lf 14026940553)) (lf 56628003282983) (lf 106115557171361) (lf 123710025212113)) (node (node (lf 47832446984211) (lf 3408201) (lf 47832446984211) (lf 47832446984211)) (lf 1053937981860438178) (lf 7969930299079227113608) (lf 57731273498697)) (node (node (lf 51131384569883) (lf 3391859) (lf 51131384569883) (lf 51131384569883)) (lf 11879653521) (lf 12544200349672429731860) (lf 16040960233))) (node (node (node (lf 9740061028098951421956) (lf 115457101795695841518534718) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11476983971) (lf 125358687682646) (lf 11476983971) (lf 11476983971)) (lf 1126003273486450858) (lf 9224371956933029675162)) (node (node (lf 14161240211) (lf 3375401) (lf 14161240211) (lf 14161240211)) (lf 1035923583082487970) (lf 55530505150469) (lf 6913040483)) (node (node (lf 963857191877664914) (lf 3342673) (lf 963857191877664914) (lf 963857191877664914)) (lf 130304812884139) (lf 7315628109) (lf 15638241449)) (node (node (lf 121508719730843) (lf 92369177608216) (lf 121508719730843) (lf 121508719730843)) (lf 12550856883) (lf 9003002017000365523092) (lf 974931))) (node (node (node (lf 900812294652502148) (lf 3260675) (lf 900812294652502148) (lf 900812294652502148)) (lf 55528894308389) (lf 11658630518499585654812) (lf 121510330736797)) (node (node (lf 46731190509573) (lf 3375413) (lf 46731190509573) (lf 46731190509573)) (lf 92919941079177) (lf 1026932878649892996) (lf 13134568226422340206628)) (node (node (lf 119307817394327) (lf 3277149) (lf 119307817394327) (lf 119307817394327)) (lf 7449600047) (lf 1513262256791060496) (lf 16040943787)) (node (node (lf 4228112407) (lf 100066832859176) (lf 4228112407) (lf 4228112407)) (lf 101716973625493) (lf 53332287348821) (lf 2023635)))) (node (node (node (node (lf 1335443) (lf 7986798679) (lf 1335443) (lf 1335443)) (node (lf 35736342700049) (lf 139650057355316) (lf 35736342700049) (lf 35736342700049)) (lf 1107986675685277862) (lf 123709622509781)) (node (node (lf 1187857) (lf 3326223) (lf 1187857) (lf 1187857)) (lf 125906229502117) (lf 69823216705591) (lf 140202833862815)) (node (node (lf 6641530511650192507012) (lf 3350935) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 58827831877675) (lf 99135754527523827993837576) (lf 131407277777063)) (node (node (lf 120407060603027) (lf 3539307) (lf 120407060603027) (lf 120407060603027)) (lf 11879702701) (lf 14698586323) (lf 1648378493627318318))) (node (node (node (lf 11074183301) (lf 8255266875) (lf 11074183301) (lf 11074183301)) (node (lf 106113677861009) (lf 126456722931776) (lf 106113677861009) (lf 106113677861009)) (lf 833265998702641304) (lf 8255168603)) (node (node (lf 7674638256168252833928) (lf 3391773) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10846928735012546469922) (lf 106115490054320) (lf 123710025113761)) (node (node (lf 10256777044239291965458) (lf 3162443) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 26941055131685) (lf 8560262142083443753096) (lf 57731273269289)) (node (node (lf 51131384602653) (lf 3408249) (lf 51131384602653) (lf 51131384602653)) (lf 3959857203) (lf 121510599237843) (lf 16040730801))) (node (node (node (lf 92918464454789) (lf 140204511772894) (lf 92918464454789) (lf 92918464454789)) (node (lf 8338730055520019054755) (lf 126458870415456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1126002723126591642) (lf 51133398294557)) (node (node (lf 29138736029715) (lf 3522857) (lf 29138736029715) (lf 29138736029715)) (lf 1384489) (lf 11953940565911115702276) (lf 6913024035)) (node (node (lf 13745439023113) (lf 3391829) (lf 13745439023113) (lf 13745439023113)) (lf 8707709976289488486564) (lf 15906513101) (lf 1925227)) (node (node (lf 6936696433977169445004) (lf 116558433779736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12550824083) (lf 103367511432038939215151126) (lf 1007667))) (node (node (node (lf 95117487743109) (lf 3350935) (lf 95117487743109) (lf 95117487743109)) (lf 55528357404677) (lf 103916399665325) (lf 995415378645057692)) (node (node (lf 86321931657363) (lf 3506485) (lf 86321931657363) (lf 86321931657363)) (lf 128105521160359) (lf 179226167279687) (lf 128108474179749)) (node (node (lf 119309428007061) (lf 3318163) (lf 119309428007061) (lf 119309428007061)) (lf 16040468655) (lf 15101206733) (lf 1941613)) (node (node (lf 10805829787) (lf 117659019165736) (lf 10805829787) (lf 10805829787)) (lf 9002857885867424759972) (lf 53332287348809) (lf 2056371)))) (node (node (node (node (lf 2483101701) (lf 17114783959) (lf 2483101701) (lf 2483101701)) (node (lf 88521357631641) (lf 117659958689846) (lf 88521357631641) (lf 88521357631641)) (lf 1107986125593821334) (lf 123709622509721)) (node (node (lf 5435957257) (lf 3522835) (lf 5435957257) (lf 5435957257)) (lf 8412526040113757855906) (lf 96114251527134608856825886) (lf 140202699579551)) (node (node (lf 7822230220957885309060) (lf 3522881) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 102816082665643) (lf 110514274869385) (lf 9076870068535266394310)) (node (node (lf 120409073901723) (lf 3162479) (lf 120409073901723) (lf 120409073901723)) (lf 106114751766697) (lf 14698569875) (lf 16040943791))) (node (node (node (lf 1122313) (lf 17114816699) (lf 1122313) (lf 1122313)) (node (lf 7084274890716363292816) (lf 125357748158536) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 94905178124558541550665770) (lf 14832853203)) (node (node (lf 1812127763) (lf 3178785) (lf 1812127763) (lf 1812127763)) (lf 100617059377319) (lf 869298094524989600) (lf 123709622460577)) (node (node (lf 100615985504407) (lf 3293515) (lf 100615985504407) (lf 100615985504407)) (lf 59926403915789) (lf 1925325) (lf 7047028777)) (node (node (lf 85837127663781805736280076) (lf 3506553) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 3691405347) (lf 117112149942421) (lf 15638077617))) (node (node (node (lf 110512261111941) (lf 1040481) (lf 110512261111941) (lf 110512261111941)) (node (lf 55528088969251) (lf 139653278580836) (lf 55528088969251) (lf 55528088969251)) (lf 35738222026781) (lf 51132995575837)) (node (node (lf 46732801122323) (lf 3440941) (lf 46732801122323) (lf 46732801122323)) (lf 57727112224777) (lf 125908377215173) (lf 15772475619)) (node (node (lf 84628054144109948558278664) (lf 3359063) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1433647) (lf 13758931085) (lf 7449960491)) (node (node (lf 8117414155484147122316) (lf 1245208) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1387141674136125460) (lf 122609976533143) (lf 13651140118577370775602))) (node (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (lf 99517145063587) (lf 106115557138589) (lf 69825498701911)) (node (node (lf 117108525670547) (lf 3424567) (lf 117108525670547) (lf 117108525670547)) (lf 101716168319113) (lf 14362935495) (lf 9003074085041039229092)) (node (node (lf 7969822190145161576596) (lf 3391845) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1071953480082866342) (lf 123709085524113) (lf 15906726117)) (node (node (lf 14966579355) (lf 100067101294636) (lf 14966579355) (lf 14966579355)) (lf 9002857885867424645268) (lf 48934106505241) (lf 9224480056518695862450)))) (node (node (node (node (lf 4630814725) (lf 16577650871) (lf 4630814725) (lf 4630814725)) (node (lf 123705863954585) (lf 1490998) (lf 123705863954585) (lf 123705863954585)) (lf 106115288719529) (lf 119311307448473)) (node (node (lf 10805715085) (lf 3277079) (lf 10805715085) (lf 10805715085)) (lf 1368103) (lf 4362592289) (lf 53332690051105)) (node (node (lf 47830433718291) (lf 3342661) (lf 47830433718291) (lf 47830433718291)) (lf 102816082649251) (lf 119310502109321) (lf 9076870068535266164902)) (node (node (lf 981886983952621714) (lf 3309935) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953460909) (lf 46734814781461) (lf 140203773485287))) (node (node (node (lf 22541666230281) (lf 8523735135) (lf 22541666230281) (lf 22541666230281)) (node (lf 2886000675) (lf 117661971955796) (lf 2886000675) (lf 2886000675)) (lf 94905178124557991190806554) (lf 16846151899)) (node (node (lf 10403094675) (lf 3178789) (lf 10403094675) (lf 10403094675)) (lf 127005338427555) (lf 55531042054213) (lf 1013431976714698912)) (node (node (lf 118208171532435) (lf 3457357) (lf 118208171532435) (lf 118208171532435)) (lf 90673421238059478307602444) (lf 7315529805) (lf 15638257865)) (node (node (lf 88521223397517) (lf 3416479) (lf 88521223397517) (lf 88521223397517)) (lf 12282405043) (lf 9003002018649834406084) (lf 130857723101360))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (lf 29140078370853) (lf 35738221977645) (lf 121510733455517)) (node (node (lf 29138736029701) (lf 3211569) (lf 29138736029701) (lf 29138736029701)) (lf 10920940892388331929608) (lf 117111747289221) (lf 1876069)) (node (node (lf 10330573015638421438472) (lf 3539287) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 7449485359) (lf 1712209) (lf 16846266603)) (node (node (lf 4228128799) (lf 123155772080156) (lf 4228128799) (lf 4228128799)) (lf 101716973740181) (lf 9076770979996205891734) (lf 2007251))) (node (node (node (lf 918828891648401540) (lf 3178761) (lf 918828891648401540) (lf 918828891648401540)) (lf 125906229436579) (lf 851282596235411612) (lf 12913153249393756520478)) (node (node (lf 117108525703317) (lf 3359035) (lf 117108525703317) (lf 117108525703317)) (lf 8560081976655523119240) (lf 57729259987013) (lf 9003074085041038983332)) (node (node (lf 1269787) (lf 3539301) (lf 1269787) (lf 1269787)) (lf 35737416622121) (lf 1728595) (lf 15906676909)) (node (node (lf 18144022470681) (lf 1409068) (lf 18144022470681) (lf 18144022470681)) (lf 34638307581975) (lf 53332287332377) (lf 134705476960436))))) (node (node (node (node (node (lf 141839281831940) (lf 974903) (lf 141839281831940) (lf 141839281831940)) (node (lf 35736342732825) (lf 116560312827956) (lf 35736342732825) (lf 35736342732825)) (lf 11437512780695877238806) (lf 53332287234073)) (node (node (lf 1433745) (lf 3244303) (lf 1433745) (lf 1433745)) (lf 125906229469349) (lf 69823350956087) (lf 123710025195679)) (node (node (lf 117108525670533) (lf 3211583) (lf 117108525670533) (lf 117108525670533)) (lf 32438747504683) (lf 57729259970569) (lf 108203214782563847118798886)) (node (node (lf 87421711769747) (lf 3359083) (lf 87421711769747) (lf 87421711769747)) (lf 11215908654132681342992) (lf 5839151123) (lf 69826438324327))) (node (node (node (lf 13221568645) (lf 8523833451) (lf 13221568645) (lf 13221568645)) (node (lf 106113677893777) (lf 139650460008506) (lf 106113677893777) (lf 106113677893777)) (lf 101716973658265) (lf 1008925627771322520)) (node (node (lf 11879587985) (lf 3490073) (lf 11879587985) (lf 11879587985)) (lf 56628540153895) (lf 106115557105825) (lf 123710025212065)) (node (node (lf 47832447049751) (lf 3457353) (lf 47832447049751) (lf 47832447049751)) (lf 1053944579064430763) (lf 8560226109437932765320) (lf 57731273498665)) (node (node (lf 18143888187405) (lf 3506547) (lf 18143888187405) (lf 18143888187405)) (lf 12953460881) (lf 12544182333624451366932) (lf 16040960209))) (node (node (node (lf 9740205143287027277828) (lf 140204578824415) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12013854883) (lf 126458199326806) (lf 12013854883) (lf 12013854883)) (lf 1126003273486450842) (lf 1810525)) (node (node (lf 7748434236364146507923) (lf 3408169) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1035927981128999074) (lf 55531042021381) (lf 7181475939)) (node (node (lf 963870386419851410) (lf 3195219) (lf 963870386419851410) (lf 963870386419851410)) (lf 130304812884133) (lf 100344827939109294114897932) (lf 128108474212521)) (node (node (lf 88521223348365) (lf 102264782405656) (lf 88521223348365) (lf 88521223348365)) (lf 12282388643) (lf 9003002018649834291348) (lf 974899))) (node (node (node (lf 24740957921293) (lf 3285391) (lf 24740957921293) (lf 24740957921293)) (lf 55528088969221) (lf 106115557187765) (lf 1008927827197329612)) (node (node (lf 46732801187861) (lf 3391797) (lf 46732801187861) (lf 46732801187861)) (lf 128104447402149) (lf 1026937276964839556) (lf 13134550210374361710628)) (node (node (lf 119307280507017) (lf 3211615) (lf 119307280507017) (lf 119307280507017)) (lf 91277957943850287122169894) (lf 123709085556937) (lf 15772442795)) (node (node (lf 6375596055) (lf 105564391079976) (lf 6375596055) (lf 6375596055)) (lf 103915996881045) (lf 48934106603593) (lf 2023603)))) (node (node (node (node (lf 10872832132) (lf 7986798647) (lf 10872832132) (lf 10872832132)) (node (lf 53328528744465) (lf 102266795671606) (lf 53328528744465) (lf 53328528744465)) (lf 1107986675685277846) (lf 119311441764553)) (node (node (lf 1140957193) (lf 3490065) (lf 1140957193) (lf 1140957193)) (lf 125905692565637) (lf 69823216705583) (lf 140202699612375)) (node (node (lf 7822122132367603810436) (lf 3375425) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 58827831894059) (lf 99135754527527676485877768) (lf 128108608413863)) (node (node (lf 120409073885339) (lf 3178861) (lf 120409073885339) (lf 120409073885339)) (lf 106114751783081) (lf 14295916691) (lf 1648386740300103726))) (node (node (node (lf 13221666949) (lf 8255135803) (lf 13221666949) (lf 13221666949)) (node (lf 123705863905425) (lf 1572928) (lf 123705863905425) (lf 123705863905425)) (lf 864792845495894168) (lf 6107586587)) (node (node (lf 1204243) (lf 3490077) (lf 1204243) (lf 1204243)) (lf 10847144907794660253730) (lf 106115490054304) (lf 123709890961617)) (node (node (lf 87421443301523) (lf 3195211) (lf 87421443301523) (lf 87421443301523)) (lf 59926403964965) (lf 876635) (lf 7047258185)) (node (node (lf 51131384569877) (lf 3424633) (lf 51131384569877) (lf 51131384569877)) (lf 3557187619) (lf 119311307530437) (lf 15906709713))) (node (node (node (lf 110510650499205) (lf 140204511707358) (lf 110510650499205) (lf 110510650499205)) (node (lf 1351717) (lf 1835104) (lf 1351717) (lf 1351717)) (lf 1548349) (lf 53332555767885)) (node (node (lf 46730922074131) (lf 3162411) (lf 46730922074131) (lf 46730922074131)) (lf 22542605918217) (lf 117111747322053) (lf 15504023779)) (node (node (lf 18143619768329) (lf 3473749) (lf 18143619768329) (lf 18143619768329)) (lf 8707655931444491223180) (lf 14027432077) (lf 7449976939)) (node (node (lf 8117288054694580748428) (lf 117657945423896) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1482805) (lf 103367511405016791359471638) (lf 811091))) (node (node (node (lf 95118293082253) (lf 3391749) (lf 95118293082253) (lf 95118293082253)) (lf 55528894275589) (lf 103916399665309) (lf 1008927826794610844)) (node (node (lf 99516071190675) (lf 3522869) (lf 99516071190675) (lf 99516071190675)) (lf 101716705222821) (lf 179227241021511) (lf 134706081079461)) (node (node (lf 119307817394313) (lf 3490145) (lf 119307817394313) (lf 119307817394313)) (lf 11745452199) (lf 123709085556881) (lf 59930565189677)) (node (node (lf 10805829783) (lf 125355600674856) (lf 10805829783) (lf 10805829783)) (lf 9002857885867424759956) (lf 6510288983) (lf 1859795)))) (node (node (node (node (lf 4630585349) (lf 17114783927) (lf 4630585349) (lf 4630585349)) (node (lf 106113677910173) (lf 123157516910646) (lf 106113677910173) (lf 106113677910173)) (lf 106115288719541) (lf 119311441666201)) (node (node (lf 3288604689) (lf 3277077) (lf 3288604689) (lf 3288604689)) (lf 8412490009117514285188) (lf 1581121) (lf 1008928926708973726)) (node (node (lf 1237015) (lf 3547567) (lf 1237015) (lf 1237015)) (lf 129204361732267) (lf 128107132035271) (lf 9076870068535266394278)) (node (node (lf 120409073868947) (lf 3211631) (lf 120409073868947) (lf 120409073868947)) (lf 97318390276241) (lf 981902380739747986) (lf 17114718439))) (node (node (node (lf 22541666164741) (lf 16846250171) (lf 22541666164741) (lf 22541666164741)) (node (lf 8264866511433774596240) (lf 126457259802696) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 94905178124558541550665754) (lf 16846135515)) (node (node (lf 5570224147) (lf 3359011) (lf 5570224147) (lf 5570224147)) (lf 127005338443943) (lf 1613893) (lf 1013431976714764496)) (node (node (lf 118208171548823) (lf 3342667) (lf 118208171548823) (lf 118208171548823)) (lf 90673421238059478307651620) (lf 1925339) (lf 15638257893)) (node (node (lf 85837127663780156267462668) (lf 3539321) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 3691405331) (lf 121510599237781) (lf 130857723298000))) (node (node (node (lf 92919001391241) (lf 1040449) (lf 92919001391241) (lf 92919001391241)) (node (lf 29140078338083) (lf 1884262) (lf 29140078338083) (lf 29140078338083)) (lf 33539064504365) (lf 12839366271999406604316)) (node (node (lf 15944596496389) (lf 3457325) (lf 15944596496389) (lf 15944596496389)) (lf 10920688686960707141640) (lf 117111478853765) (lf 15504007331)) (node (node (lf 10330573015638421454868) (lf 3408215) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 3288719403) (lf 15906611405) (lf 109412288176133265261609002)) (node (node (lf 8117414157133615890572) (lf 94568469331996) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1387137825643986964) (lf 9076798002144061571270) (lf 2023669))) (node (node (node (lf 112710479093893) (lf 3514795) (lf 112710479093893) (lf 112710479093893)) (lf 125905424130211) (lf 106115557073053) (lf 53332690001951)) (node (node (lf 117110136283283) (lf 3473719) (lf 117110136283283) (lf 117110136283283)) (lf 128105521160357) (lf 15436677319) (lf 8707908163813707907236)) (node (node (lf 7969822186296669536392) (lf 3424613) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1450033) (lf 14027399313) (lf 15906726061)) (node (node (lf 14966579351) (lf 105564659515436) (lf 14966579351) (lf 14966579351)) (lf 1499191) (lf 5973401625) (lf 16443547861)))) (node (node (node (node (lf 78582687194285503361908741) (lf 1144050110474928310) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 123708011454623) (lf 139650191573046) (lf 123708011454623) (lf 123708011454623)) (lf 106115288719513) (lf 123709622395033)) (node (node (lf 14026940557) (lf 3375385) (lf 14026940557) (lf 14026940557)) (lf 30239321546787) (lf 4362575905) (lf 6510288929)) (node (node (lf 30238650343447) (lf 3211591) (lf 30238650343447) (lf 30238650343447)) (lf 129204361715875) (lf 128106595131529) (lf 9076870067985174806694)) (node (node (lf 1286173) (lf 3342703) (lf 1286173) (lf 1286173)) (lf 11879686289) (lf 48933972254741) (lf 140203773485231))) (node (node (node (lf 40133852274697) (lf 8523735103) (lf 40133852274697) (lf 40133852274697)) (node (lf 87650737709102135901454371) (lf 126458065109076) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399648923) (lf 14967070875)) (node (node (lf 12013707411) (lf 3211559) (lf 12013707411) (lf 12013707411)) (lf 127005875298467) (lf 46734143692805) (lf 1013431976446263456)) (node (node (lf 118209782145171) (lf 3178833) (lf 118209782145171) (lf 118209782145171)) (lf 97318390292645) (lf 6241755205) (lf 15638257833)) (node (node (lf 121506840682651) (lf 3359103) (lf 121506840682651) (lf 121506840682651)) (lf 12550840499) (lf 8117540287063797563540) (lf 130857454665904))) (node (node (node (lf 756688309946753156) (lf 3195139) (lf 756688309946753156) (lf 756688309946753156)) (lf 24741763391493) (lf 35738221977629) (lf 123709890928845)) (node (node (lf 46730922074117) (lf 3244337) (lf 46730922074117) (lf 46730922074117)) (lf 10920940892388331913224) (lf 125907840311429) (lf 57731139264581)) (node (node (lf 88520954929301) (lf 3359067) (lf 88520954929301) (lf 88520954929301)) (lf 3154468903) (lf 53331750395977) (lf 15906726059)) (node (node (lf 6375612447) (lf 1277980) (lf 6375612447) (lf 6375612447)) (lf 103915996995749) (lf 9076798002144061472918) (lf 2007219))) (node (node (node (lf 918828892453732493) (lf 3211529) (lf 918828892453732493) (lf 918828892453732493)) (lf 99517413531813) (lf 864795044384964764) (lf 12913288357932669026334)) (node (node (lf 99516071190661) (lf 3391803) (lf 99516071190661) (lf 99516071190661)) (lf 8560118005452542083208) (lf 40136939708425) (lf 1892455)) (node (node (lf 32437673631771) (lf 3359079) (lf 32437673631771) (lf 32437673631771)) (lf 35737416605737) (lf 5839167571) (lf 15906480301)) (node (node (lf 53328528793629) (lf 139649520484396) (lf 53328528793629) (lf 53328528793629)) (lf 65424633159703) (lf 5973385289) (lf 2023543))))) (node (node (node (node (node (lf 1204357) (lf 8523800679) (lf 1204357) (lf 1204357)) (node (lf 53328528777241) (lf 117659824472116) (lf 53328528777241) (lf 53328528777241)) (lf 11437512784544503480342) (lf 6510288921)) (node (node (lf 1433759) (lf 3260687) (lf 1433759) (lf 1433759)) (lf 125905424130181) (lf 34638576148527) (lf 140202833862871)) (node (node (lf 117110136348821) (lf 3244351) (lf 117110136348821) (lf 117110136348821)) (lf 58827026571307) (lf 99135754527527676485877828) (lf 108203214755541699262988326)) (node (node (lf 102815008792731) (lf 3391851) (lf 102815008792731) (lf 102815008792731)) (lf 97318524526761) (lf 12470404365078758055954) (lf 61030076833839))) (node (node (node (lf 10000375941) (lf 8523833435) (lf 10000375941) (lf 10000375941)) (node (lf 123705863938193) (lf 109964048269376) (lf 123705863938193) (lf 123705863938193)) (lf 106115288604825) (lf 1794139)) (node (node (lf 14027071633) (lf 3522841) (lf 14027071633) (lf 14027071633)) (lf 56628540137507) (lf 106115288670369) (lf 123710025179345)) (node (node (lf 10256632915856673923090) (lf 3490121) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1053944579064422562) (lf 8560262138234951729288) (lf 7047274569)) (node (node (lf 33537319477269) (lf 3252619) (lf 33537319477269) (lf 33537319477269)) (lf 1466419) (lf 12544200348022960848916) (lf 16040960177))) (node (node (node (lf 9740205152083120300036) (lf 1148555360443678942) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 15235080355) (lf 1753174) (lf 15235080355) (lf 15235080355)) (lf 1126003273486385306) (lf 53332555817045)) (node (node (lf 1220629) (lf 3457321) (lf 1220629) (lf 1220629)) (lf 1035927981531660455) (lf 11953868503918762827780) (lf 6778806307)) (node (node (lf 1253401) (lf 3342675) (lf 1253401) (lf 1253401)) (lf 130304812884109) (lf 14027432133) (lf 15638012073)) (node (node (lf 121508719730837) (lf 105563317338136) (lf 121508719730837) (lf 121508719730837)) (lf 12282388627) (lf 1761367) (lf 1007715))) (node (node (node (lf 24740957888517) (lf 3293443) (lf 24740957888517) (lf 24740957888517)) (lf 29140078338053) (lf 106115557187757) (lf 1008927827197329564)) (node (node (lf 46732801122309) (lf 3424565) (lf 46732801122309) (lf 46732801122309)) (lf 101716705222823) (lf 1630279) (lf 13134568226422339960868)) (node (node (lf 88520954912905) (lf 3244383) (lf 88520954912905) (lf 88520954912905)) (lf 11879702699) (lf 14027432137) (lf 16846250155)) (node (node (lf 6375858207) (lf 109962437656616) (lf 6375858207) (lf 6375858207)) (lf 134702859460773) (lf 5973401685) (lf 2056419)))) (node (node (node (node (lf 1089541) (lf 7986667575) (lf 1089541) (lf 1089541)) (node (lf 53330676293657) (lf 109963377180726) (lf 53330676293657) (lf 53330676293657)) (lf 9076626847213796245654) (lf 119311441764505)) (node (node (lf 2214731785) (lf 3358995) (lf 2214731785) (lf 2214731785)) (lf 125906229436549) (lf 69823216672815) (lf 122610245099679)) (node (node (lf 7822230220957885309074) (lf 3408193) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 10994736874783114616866) (lf 99135754527527676485861384) (lf 131407143297191)) (node (node (lf 102815008776339) (lf 3244397) (lf 102815008776339) (lf 102815008776339)) (lf 11879702697) (lf 14698602707) (lf 16040943847))) (node (node (node (lf 13221798021) (lf 17114816747) (lf 13221798021) (lf 13221798021)) (node (lf 123708011454617) (lf 116561655005256) (lf 123708011454617) (lf 123708011454617)) (lf 864792845361676440) (lf 104576584825608357357961242)) (node (node (lf 1543675923) (lf 3522845) (lf 1543675923) (lf 1543675923)) (lf 100616656707747) (lf 106115489988768) (lf 123709890961569)) (node (node (lf 100615582834835) (lf 3244363) (lf 100615582834835) (lf 100615582834835)) (lf 59927477755949) (lf 181426532859980) (lf 7047258153)) (node (node (lf 85835946946058649289785356) (lf 3449251) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 3557187603) (lf 121510330785989) (lf 15906709681))) (node (node (node (lf 92919001325701) (lf 140204243271902) (lf 92919001325701) (lf 92919001325701)) (node (lf 24741763391523) (lf 139653010145376) (lf 24741763391523) (lf 24741763391523)) (lf 35738222026805) (lf 53332555767837)) (node (node (lf 29139004465171) (lf 3244331) (lf 29139004465171) (lf 29139004465171)) (lf 57727112241161) (lf 125907840344261) (lf 15772459235)) (node (node (lf 48929945346057) (lf 3490133) (lf 48929945346057) (lf 48929945346057)) (lf 8707709976289488486540) (lf 14832738501) (lf 7449960547)) (node (node (lf 8117414157133615939732) (lf 125354526933016) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33538661834773) (lf 103367511432038939215052822) (lf 811059))) (node (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (lf 88255274378863047984037892) (lf 103916399599773) (lf 1826911)) (node (node (lf 117108257235091) (lf 3359031) (lf 117108257235091) (lf 117108257235091)) (lf 97318121808009) (lf 179227241136199) (lf 130307497435301)) (node (node (lf 6789122479188201341064) (lf 3514795) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16040452267) (lf 14027432081) (lf 59930162339885)) (node (node (lf 14966595743) (lf 126455112319016) (lf 14966595743) (lf 14966595743)) (lf 9002839869819446395028) (lf 53332287348761) (lf 1859763)))) (node (node (node (node (lf 2483200005) (lf 16577781975) (lf 2483200005) (lf 2483200005)) (node (lf 123705863954589) (lf 125356540198966) (lf 123705863954589) (lf 123705863954589)) (lf 101717107974313) (lf 123709622493385)) (node (node (lf 5436088337) (lf 3211543) (lf 5436088337) (lf 5436088337)) (lf 8412526040113556504708) (lf 4362592317) (lf 1144036915530088606)) (node (node (lf 17044108140563) (lf 3178821) (lf 17044108140563) (lf 17044108140563)) (lf 102815948431523) (lf 114912455598217) (lf 8781695141208057757862)) (node (node (lf 981871590655615122) (lf 3244399) (lf 981871590655615122) (lf 981871590655615122)) (lf 11879686313) (lf 1744981) (lf 16040911023))) (node (node (node (lf 40133852209157) (lf 16846119099) (lf 40133852209157) (lf 40133852209157)) (node (lf 1335331) (lf 1638472) (lf 1335331) (lf 1335331)) (lf 94905178124558541550600218) (lf 14832853147)) (node (node (lf 82814444134824463330082835) (lf 3457315) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 127005875314855) (lf 46734412161093) (lf 8302034753247350751392)) (node (node (lf 118209782161559) (lf 3391821) (lf 118209782161559) (lf 118209782161559)) (lf 90673421238059478307651596) (lf 15705260236) (lf 128108608659657)) (node (node (lf 85837127663781805736230924) (lf 3187075) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 3959840803) (lf 119311307415701) (lf 130857723297968))) (node (node (node (lf 110511187435657) (lf 794689) (lf 110511187435657) (lf 110511187435657)) (node (lf 55528357404707) (lf 139653412798566) (lf 55528357404707) (lf 55528357404707)) (lf 33539064504349) (lf 123709890978005)) (node (node (lf 29139004497941) (lf 3522861) (lf 29139004497941) (lf 29139004497941)) (lf 10920940892388331929636) (lf 125907571875973) (lf 15772442787)) (node (node (lf 10330573011789929414664) (lf 3473751) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 3288719399) (lf 14832738445) (lf 16040960235)) (node (node (lf 1302559) (lf 100066027552796) (lf 1302559) (lf 1302559)) (lf 1387141674136010772) (lf 8191327264458147414166) (lf 2056437))) (node (node (node (lf 112711552966797) (lf 3522821) (lf 112711552966797) (lf 112711552966797)) (lf 99517413499043) (lf 103915996946589) (lf 69825364451415)) (node (node (lf 86321931657349) (lf 3506487) (lf 86321931657349) (lf 86321931657349)) (lf 6789194545579406164104) (lf 15436792007) (lf 9003056068993060733092)) (node (node (lf 7969822190145161576584) (lf 3457381) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 26941189365801) (lf 15101206673) (lf 130307900350637)) (node (node (lf 999887088878043286) (lf 117659287601196) (lf 999887088878043286) (lf 999887088878043286)) (lf 34638307680279) (lf 53332287332425) (lf 16443547829)))) (node (node (node (node (lf 9463472261) (lf 974937) (lf 9463472261) (lf 9463472261)) (node (lf 88521223381137) (lf 117660227125306) (lf 88521223381137) (lf 88521223381137)) (lf 101717107875993) (lf 1008925627905638552)) (node (node (lf 10805715081) (lf 3408153) (lf 10805715081) (lf 10805715081)) (lf 56627600613411) (lf 11806208975238779502624) (lf 106389051217826615441096736)) (node (node (lf 47830836387863) (lf 3227975) (lf 47830836387863) (lf 47830836387863)) (lf 129205167055019) (lf 119311039013001) (lf 1908841)) (node (node (lf 18143888236565) (lf 3482023) (lf 18143888236565) (lf 18143888236565)) (lf 106114751733905) (lf 51132995510293) (lf 140203773452463))) (node (node (node (lf 40134926016521) (lf 8523604031) (lf 40134926016521) (lf 40134926016521)) (node (lf 11208532131) (lf 1736788) (lf 11208532131) (lf 11208532131)) (lf 102816351084699) (lf 14698569883)) (node (node (lf 14161191059) (lf 3227943) (lf 14161191059) (lf 14161191059)) (lf 127005875364007) (lf 55530236715013) (lf 1013430876934635680)) (node (node (lf 118209782210711) (lf 3211601) (lf 118209782210711) (lf 118209782210711)) (lf 103915460059301) (lf 7315497029) (lf 128108608430249)) (node (node (lf 86322065875085) (lf 3383707) (lf 86322065875085) (lf 86322065875085)) (lf 12148170915) (lf 9003002018649834406036) (lf 129757943038128))) (node (node (node (lf 900803498022609028) (lf 3227907) (lf 900803498022609028) (lf 900803498022609028)) (lf 55528357437477) (lf 35738221912093) (lf 123709890928797)) (node (node (lf 46732801155093) (lf 3309873) (lf 46732801155093) (lf 46732801155093)) (lf 97318121824421) (lf 125908377182341) (lf 55531981545509)) (node (node (lf 88520954929289) (lf 3440987) (lf 88520954929289) (lf 88520954929289)) (lf 4228243495) (lf 44535388905489) (lf 16040943843)) (node (node (lf 2080595991) (lf 139648446742556) (lf 2080595991) (lf 2080595991)) (lf 103916265447589) (lf 9076798001593970114710) (lf 2056439))) (node (node (node (lf 918828892453707908) (lf 3227913) (lf 918828892453707908) (lf 918828892453707908)) (lf 95119098552453) (lf 35738356244535) (lf 12913288357382577635358)) (node (node (lf 117108257235077) (lf 3440955) (lf 117108257235077) (lf 117108257235077)) (lf 8560118009301034123400) (lf 48933166964745) (lf 61029942616103)) (node (node (lf 32437539397651) (lf 3408231) (lf 32437539397651) (lf 32437539397651)) (lf 26941055115281) (lf 6107603027) (lf 130307497500845)) (node (node (lf 35736342749209) (lf 100067638165556) (lf 35736342749209) (lf 35736342749209)) (lf 11437260579116744491030) (lf 48933972287513) (lf 1040503))))) (node (node (node (node (node (lf 1335429) (lf 8523800631) (lf 1335429) (lf 1335429)) (node (lf 53328528777233) (lf 1474612) (lf 53328528777233) (lf 53328528777233)) (lf 828762948696850582) (lf 5973286937)) (node (node (lf 11678236816) (lf 3293455) (lf 11678236816) (lf 11678236816)) (lf 99517413499013) (lf 34638576148511) (lf 123710025162911)) (node (node (lf 117110136283269) (lf 3277119) (lf 117110136283269) (lf 117110136283269)) (lf 32438613270563) (lf 99135754491495030974873608) (lf 108203214782563847118569510)) (node (node (lf 102814874558611) (lf 3441003) (lf 102814874558611) (lf 102814874558611)) (lf 106114751783085) (lf 14430150867) (lf 69826438291503))) (node (node (node (lf 13221601413) (lf 8523833403) (lf 13221601413) (lf 13221601413)) (node (lf 123708011454621) (lf 117660629778496) (lf 123708011454621) (lf 123708011454621)) (lf 864792845495992488) (lf 6376104027)) (node (node (lf 14027202705) (lf 3244315) (lf 14027202705) (lf 14027202705)) (lf 56628540203047) (lf 869298094524989600) (lf 123710025179297)) (node (node (lf 10256777031044749778962) (lf 3539273) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1417261) (lf 8560262142083443769480) (lf 7047274537)) (node (node (lf 51129505521685) (lf 3375481) (lf 51129505521685) (lf 51129505521685)) (lf 3691421747) (lf 12544200349672429617172) (lf 16040927409))) (node (node (node (lf 84122371432581) (lf 140204511772910) (lf 84122371432581) (lf 84122371432581)) (node (lf 15235113123) (lf 139652339056726) (lf 15235113123) (lf 15235113123)) (lf 9224218816401005428890) (lf 53332555816989)) (node (node (lf 15944596496403) (lf 3506473) (lf 15944596496403) (lf 15944596496403)) (lf 1035927981531652258) (lf 11953940561512800755716) (lf 7181492323)) (node (node (lf 18143619768341) (lf 3375445) (lf 18143619768341) (lf 18143619768341)) (lf 6936768500368374268044) (lf 14832771277) (lf 1049465172316979368)) (node (node (lf 121508719730829) (lf 109961363914776) (lf 121508719730829) (lf 121508719730829)) (lf 12550824099) (lf 103367511432038939215151174) (lf 1007699))) (node (node (node (lf 42334217805837) (lf 3326211) (lf 42334217805837) (lf 42334217805837)) (lf 55528894341157) (lf 106115557187741) (lf 1008927827197264028)) (node (node (lf 83417800140907063963435012) (lf 3473717) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101716168335497) (lf 56630687899719) (lf 130307497681061)) (node (node (lf 119307280490633) (lf 3293535) (lf 119307280490633) (lf 119307280490633)) (lf 11879702695) (lf 114912724066449) (lf 9224444023324234498218)) (node (node (lf 86441664369572614550798358) (lf 116559507521576) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 6936804533563976614036) (lf 48934106603545) (lf 2056403)))) (node (node (node (node (lf 1409359877) (lf 17114783975) (lf 1409359877) (lf 1409359877)) (node (lf 87046201075363972919820304) (lf 116560447045686) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1107986675685179542) (lf 123709622509769)) (node (node (lf 3288473609) (lf 3490067) (lf 3288473609) (lf 3288473609)) (lf 6641602578041397330052) (lf 69823216672799) (lf 140202699612319)) (node (node (lf 7822230218758660702340) (lf 3440961) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 96218878664867) (lf 119310502125765) (lf 135805189808295)) (node (node (lf 120407194820755) (lf 3309933) (lf 120407194820755) (lf 120407194820755)) (lf 12953460911) (lf 14430134419) (lf 17114718443))) (node (node (node (lf 7231862348606289805445) (lf 17114816731) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123708011454609) (lf 117661166649416) (lf 123708011454609) (lf 123708011454609)) (lf 94902964506261946789871642) (lf 14967087323)) (node (node (lf 1812111379) (lf 3490079) (lf 1812111379) (lf 1812111379)) (lf 127004935774371) (lf 106115221553312) (lf 123709890896033)) (node (node (lf 118207768879251) (lf 3260747) (lf 118207768879251) (lf 118207768879251)) (lf 59927477723173) (lf 1794253) (lf 57731139051561)) (node (node (lf 85837127663781805736280084) (lf 3473785) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 3959873587) (lf 121510330785941) (lf 15906513073))) (node (node (node (lf 110511187370117) (lf 1148555360443678942) (lf 110511187370117) (lf 110511187370117)) (node (lf 29139809902627) (lf 1867876) (lf 29139809902627) (lf 29139809902627)) (lf 35738222026797) (lf 53332555702301)) (node (node (lf 46731190509587) (lf 3309867) (lf 46731190509587) (lf 46731190509587)) (lf 26940786647049) (lf 112713432342661) (lf 15369789603)) (node (node (lf 10330320810210796666888) (lf 3539285) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 8707709976289488437388) (lf 15906480325) (lf 8255299691)) (node (node (lf 8117414157133615939724) (lf 126454038577176) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1387141674136125476) (lf 122610110881991) (lf 679987))) (node (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (lf 95119098552483) (lf 106115557138605) (lf 53332690034775)) (node (node (lf 99516339626131) (lf 3408183) (lf 99516339626131) (lf 99516339626131)) (lf 128104984289445) (lf 127008023060679) (lf 9003074085041039229124)) (node (node (lf 7969714099905612644488) (lf 3375461) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16040452263) (lf 15101206729) (lf 1639370194860736556)) (node (node (lf 10671579287) (lf 1376296) (lf 10671579287) (lf 10671579287)) (lf 9002857884217955877012) (lf 5973401673) (lf 1728691)))) (node (node (node (node (lf 4630683653) (lf 16577781943) (lf 4630683653) (lf 4630683653)) (node (lf 106113677910169) (lf 126456051843126) (lf 106113677910169) (lf 106113677910169)) (lf 101717107974297) (lf 123709622493337)) (node (node (lf 82209907429036952849055752) (lf 3227927) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 8412526040113757855876) (lf 4362592305) (lf 1843297)) (node (node (lf 30238247673875) (lf 3195205) (lf 30238247673875) (lf 30238247673875)) (lf 129205167038635) (lf 128107668906181) (lf 9076843046387410583718)) (node (node (lf 981886983952629915) (lf 3285391) (lf 981886983952629915) (lf 981886983952629915)) (lf 106114751766673) (lf 51132995625029) (lf 17114718383))) (node (node (node (lf 40134925950981) (lf 2089087) (lf 40134925950981) (lf 40134925950981)) (node (lf 2617548835) (lf 139651399532616) (lf 2617548835) (lf 2617548835)) (lf 94905178115550791936065562) (lf 14967070931)) (node (node (lf 10134659219) (lf 3522851) (lf 10134659219) (lf 10134659219)) (lf 100617059360931) (lf 55530505183301) (lf 1013431976714764448)) (node (node (lf 100615985488019) (lf 3440973) (lf 100615985488019) (lf 100615985488019)) (lf 90673421238057828838834188) (lf 5436448837) (lf 128108608659625)) (node (node (lf 88521223397525) (lf 3219847) (lf 88521223397525) (lf 88521223397525)) (lf 3959840787) (lf 121510330671253) (lf 1071986469257216176))) (node (node (node (lf 110512261177481) (lf 3162371) (lf 110512261177481) (lf 110512261177481)) (node (lf 55528894275619) (lf 2080894) (lf 55528894275619) (lf 55528894275619)) (lf 33539064438813) (lf 123709890977949)) (node (node (lf 46731190542357) (lf 3522863) (lf 46731190542357) (lf 46731190542357)) (lf 10920940888539839889416) (lf 125908377247941) (lf 1053968771944571042)) (node (node (lf 10330573015638421454856) (lf 3490135) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 4228259887) (lf 8707854109071898083468) (lf 15906726115)) (node (node (lf 2214846487) (lf 109961632350236) (lf 2214846487) (lf 2214846487)) (lf 103916265447603) (lf 9076798002144061571222) (lf 2007267))) (node (node (node (lf 918820095555379332) (lf 3547567) (lf 918820095555379332) (lf 918820095555379332)) (lf 125905692565667) (lf 864795044787617948) (lf 69825364418591)) (node (node (lf 99516339658901) (lf 3522871) (lf 99516339658901) (lf 99516339658901)) (lf 8560118009301034123428) (lf 1646665) (lf 9003074083391570215076)) (node (node (lf 7969822190145161560200) (lf 3506533) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737416622125) (lf 1008921229187940496) (lf 15906676941)) (node (node (lf 1318945) (lf 123156845821996) (lf 1318945) (lf 1318945)) (lf 30239992635415) (lf 6510288981) (lf 16443416757)))) (node (node (node (node (lf 10000343173) (lf 206716105719896) (lf 10000343173) (lf 10000343173)) (node (lf 106113677893785) (lf 125356808634426) (lf 106113677893785) (lf 106113677893785)) (lf 106115288703145) (lf 977398781112287384)) (node (node (lf 11879456905) (lf 3424537) (lf 11879456905) (lf 11879456905)) (lf 30239724216359) (lf 106115557171377) (lf 123710025212121)) (node (node (lf 47832447000599) (lf 3342663) (lf 47832447000599) (lf 47832447000599)) (lf 129205167022243) (lf 8560262142083443769540) (lf 7047274597)) (node (node (lf 15944730714125) (lf 3359091) (lf 15944730714125) (lf 15944730714125)) (lf 12953460905) (lf 12544200349672429731908) (lf 1144045712696983726))) (node (node (node (lf 40134926082057) (lf 69826438225983) (lf 40134926082057) (lf 40134926082057)) (node (lf 11476967587) (lf 139652204838996) (lf 11476967587) (lf 11476967587)) (lf 846779546229620890) (lf 16846119067)) (node (node (lf 10403111059) (lf 3309863) (lf 10403111059) (lf 10403111059)) (lf 819750800968704162) (lf 55531042086981) (lf 1859683)) (node (node (lf 819742003801809042) (lf 3244369) (lf 819742003801809042) (lf 819742003801809042)) (lf 130303739125925) (lf 5167947789) (lf 15638241481)) (node (node (lf 121506572230805) (lf 3441023) (lf 121506572230805) (lf 121506572230805)) (lf 12148170899) (lf 9002984002601856041108) (lf 974947))) (node (node (node (lf 900812294115631236) (lf 3252619) (lf 900812294115631236) (lf 900812294115631236)) (lf 29139809902597) (lf 33538661785629) (lf 123709890863261)) (node (node (lf 29139004465157) (lf 3326257) (lf 29139004465157) (lf 29139004465157)) (lf 101716168335525) (lf 954875284611965060) (lf 13134568226422340206660)) (node (node (lf 101715631349911) (lf 3539291) (lf 101715631349911) (lf 101715631349911)) (lf 7449468967) (lf 53331750363153) (lf 16846282987)) (node (node (lf 4228112411) (lf 98967321215016) (lf 4228112411) (lf 4228112411)) (lf 134702859493557) (lf 1777753) (lf 2023651))) (node (node (node (lf 148437157003280) (lf 3162383) (lf 148437157003280) (lf 148437157003280)) (lf 125905692598437) (lf 35738356244527) (lf 123710025195735)) (node (node (lf 117110136316053) (lf 3522875) (lf 117110136316053) (lf 117110136316053)) (lf 8560118009301034107016) (lf 57729259986953) (lf 57731273252903)) (node (node (lf 50031738724379) (lf 3457383) (lf 50031738724379) (lf 50031738724379)) (lf 35737416605713) (lf 5704933395) (lf 1067481769849749676)) (node (node (lf 53328528793625) (lf 102266661453876) (lf 53328528793625) (lf 53328528793625)) (lf 11437512784544503578662) (lf 5973385241) (lf 974951))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x272a52cc4d10b71 0x100252dc5eb0c0a 0xffa52ec5c90f9e 0x297e15187030f9a) (w 0x298639d82b505f9 0x298e1128215010d 0x2996416882f0a69 0x26a4533c9b911c5)) (q (w 0x29ae4dc89a894d3 0x219e001886910cd 0x207a437c86f11c9 0x269449648e59352) (w 0x29b6001852d10ba 0x2442537c9b91291 0xe9c1e8491190ee 0x29ce4ce897494e3))) (q (q (w 0x29de3708a7591ce 0xc42ec85f10b9 0x216c4db888090bf 0x5ec53cc00300fe) (w 0x6d40d7806502fa 0x14004829294f7 0xbfc05087bc8527 0x23b253ec7410742)) (q (w 0x26f44bd4a7f937a 0x1fc2540c96f12f7 0x107c2544a838b22 0x2a1e53f89a6950b) (w 0xc92544c5750d71 0x2a2e1a7834d047e 0xf3a4a6c8731299 0x1de43784a8d84c2)))) (q (q (q (w 0x1de414486f0951f 0x2a4e25985a29523 0x23ac40f88771365 0x2a5e32b86b8952b) (w 0x2a6610d822f010d 0xf3a54dc241058d 0x9641e74a9d84ce 0x1fc4348888953f)) (q (w 0xd3a444c91f10d3 0x28417c4aa180d6 0x1c0c3e684029547 0x26d443c4aa59016) (w 0x2a9e03f804510fe 0x1e9416a824b0de1 0x1f42554c3730f4e 0x1c9c5194aab933e))) (q (q (w 0x3b42c585bc9467 0x2abe4a688e8955b 0x238c558c9b91139 0x174a559c15511c7) (w 0x21dc4754ab58b0e 0x2ae62f98a2e956f 0x23c255dc2a30e05 0x161c2eb48f1935a)) (q (w 0x7bc05f813e957b 0x2b064bd89a6957f 0x2b0e36587370e25 0x26ea4d5c9ad1355) (w 0x21dc47b49bb937a 0xefc07983ea91ef 0x2b1e2c385d8958b 0x16f24b5c96d12d5))))) (q (q (q (q (w 0x16ac37a4ac98cba 0x26dc49545ab8fd6 0x2b2e03f852d1102 0x23b647689bd1135) (w 0x7c40ca4acd82a6 0x2b4653f88c0959f 0x1eea569c7ed0de9 0x1fdc51e4ad5873e)) (q (w 0x108421189e295af 0x3fc30c817293c7 0x2b6e1cf87b495b3 0x25ca56ec5f70b4d) (w 0x3b40054973935a 0x1b0438f86e295bf 0x2b8e2bd87d095c3 0x168c572ca6f1351))) (q (q (w 0x2b763268adc95cf 0x2ba613f874305f1 0x27ce1ca839f13e5 0xfaa575cae5103d) (w 0x2bbe1df8aed81d6 0x175a578c4ef0e2d 0x15ec2d14af39022 0x16fa57bc5e515eb)) (q (w 0x1fcc3f586cf15be 0x2be62c485bc95bf 0x288257dc3bd07d1 0x9c41f44afd88ae) (w 0xbf411e829495ff 0x2bac56e429585fe 0x26e44b84b018bee 0x2c161c580869607)))) (q (q (q (w 0x234a535ca6b12e1 0x21dc45648d3933a 0x2c1e43888e6915b 0x2c261c582b105f9) (w 0x2c2e15683c3080d 0x2c3620387e3081d 0x26744a54b0f8562 0xe9c1ff497592ea)) (q (w 0x29d43714b119006 0x204c4234b1387a6 0x2c5e1d383d2962b 0x103258ccab707a5) (w 0x1bd258dc2ad0786 0x110a58ec7f309a2 0x2c862058b1f8fba 0x1762591c58b0b7d))) (q (q (w 0x1122592c4ef102a 0x21c44d74b279062 0x2cae15a82fa9653 0xbfa596c8130815) (w 0x22a2597c27b072a 0x9d41f748a99372 0x2cce36586ee9663 0x2cd61ca827f05fd)) (q (w 0xd2259bc45913f1 0x2abc2d14b39862a 0x2cf615880869677 0x2cfe17e823d05fd) (w 0x110a5a0c6bf0dc5 0x20c452b4b4383d2 0x2d1e42a8a4a968b 0x175a5a4c315088d)))))) (q (q (q (q (q (w 0x20444244b4b8fce 0x2bdc5224b4d8d0a 0x2d4614183ec969f 0x110a439c8731155) (w 0x24ac29648ab88d2 0x2d4e36786f09257 0x102a5aac4ef0bb9 0x13443774b579032)) (q (w 0x2d6e1cf82fe96b3 0x110a5aec3110881 0x2d740438b5f830a 0x201c244840096c3) (w 0x1e5c1c687ba96c7 0x29d653a83ce96cb 0x168a5b3c8270861 0x17f41e88b698f9e))) (q (q (w 0x2442824b6b81ba 0x15ec2e44b6d8a12 0x1d2c3a686de96df 0x13d439e84f08e97) (w 0x2dce4db885a96e3 0xf3a5bac6c10dc1 0x17625bbc3a9089a 0x14b25bcc13509de)) (q (w 0x21a42cc8591252 0x21a1b4c0a306d2 0x16e2494c3a3071e 0x1f944234b7b8996) (w 0x13c269852496fb 0x2e0607e85be96ff 0x1dc45c1c6cd0ddd 0x2e1e1c68086970b)))) (q (q (q (w 0x21a5c4c6811089 0x1b443884b8b8262 0x1a144224b8d8f1a 0xa1426e86f4971f) (w 0x1cd437a4b918fe6 0x16e25c9c6cb09a2 0xa1417d4b9589ae 0x22144cb8906972f)) (q (w 0x118c1dd83e8920f 0x2e6e3fa84211733 0xe745cec425095d 0x1c14b4b9f8452) (w 0xf0422142918522 0x25464de8950852f 0xf3a5d0c0dd07a9 0x1ca416b4ba394d2))) (q (q (w 0x7bc0ca4ba58546 0x1c8c15182d4974f 0x2eae2d884de9753 0xf9e1f387db07e1) (w 0x207a1f8c73705ed 0xffa5d6c8030c02 0x1c5a5d7c80b0546 0x1b2c40a84ef0e6a)) (q (w 0x153c01184de9763 0xa1417d86f10dea 0xea454f4bb39722 0x135437a4bb588a6) (w 0x228e4b688a2976f 0xc925dcc1ef0331 0x16e25ddc36b0482 0x1f9c3ea84cb0c16))))) (q (q (q (q (w 0xa7c24283fe977b 0x2f0603a834e977f 0x24ba5e1c2990e09 0xb6a431c52d10c6) (w 0x135c37b492f84b6 0x2f1e1568408978b 0x9626780250aad 0xbd25e4c7450f79)) (q (w 0x1c9440f4bcb82ba 0x2f3e3ff85fb179b 0x74a5e8c0dd0b45 0x1d0c3784bd380ea) (w 0x29525eac7e50faa 0xfc0ac4a558ffe 0x2f5a5ecc5fd17af 0x4d42054bdb840a))) (q (q (w 0x2f7e25c85a697bb 0x2f7a5f0c66d0d39 0x1f2c2d14bdf8bea 0x19345ef4be38dc6) (w 0x2ee605f8bb897cb 0x267a34cc69902a5 0x168c5718947137a 0x267e360857b1012)) (q (w 0x230a571c6c10dbd 0x2ac44a44be79606 0x23144ce88a09563 0x25244b88be297d3) (w 0x2fae401881e92e3 0x286a496c92d0a59 0x4ec2064a1b9006 0x1b8c4ba85a297db)))) (q (q (q (w 0x26a440f87bf0f82 0x1bc2436c97110da 0xa241f749718e66 0xa0c20f83e897df) (w 0x207c57285a097e3 0x1022572c8010af6 0x269c40f4bf3856a 0x2fde543881e97eb)) (q (w 0x23125fcc12f0185 0x2ca4462487190e2 0x2fee0f881989653 0x1f5435e85450b71) (w 0x2a541e84bfd8fce 0x2e8e5d1881e97ff 0x1c02600c0ff07d5 0x238c0ac4c038d82))) (q (q (w 0x2206440807e980b 0x227a43bc8771149 0x180c5ed489f935a 0x26b623783e8914b) (w 0x21a5edc7810f71 0x1c12603c397070e 0x20342004c0989ce 0xa6416c4c0b823e)) (q (w 0x231658388c4981b 0xf4c583c7cf0b41 0x2b8e25c8ae2981f 0x29e2608c261162d) (w 0x2fc2609c11b022e 0x1f1c2d04bf18fea 0x1b1c3648a6c982b 0x30663ee8408982f))))))) (q (q (q (q (q (q (w 0x16ee2dd87d90b85 0x16fa2e1c0dd02b1 0x1fdc1f68c1b8fde 0x16fc3f783ee983b) (w 0x20cc14b4c1f8fee 0x308e06281589843 0x142a612c58f0185 0xb9c2084c278abe)) (q (w 0x1f842dc4c298816 0x30b61d384029857 0x30be1d4844d07a1 0x30c60ac88e307a1) (w 0x1c8c5d48be70dc1 0x11a41f74c338d82 0x1d543dd4c358776 0xf44471814e986f))) (q (q (w 0x24ce499852c829f 0xf9a61cc0d51861 0x2abc2d04c3b883e 0x59402e4c3d87a2) (w 0x2c3a0b2c09d003e 0x1e4c3884b0f8832 0x269443e4c3f901e 0x310608b815490fb)) (q (w 0x552621c05905f9 0x1f2c2e34c45823e 0x26d442b8002988f 0x1ac10e81d29893) (w 0x160433785c69897 0xacc3ca87128cdf 0x922626c7d30fae 0xc541a34c4f862a)))) (q (q (q (w 0x1d841904c5184de 0x315640c87f098a7 0x30fa62bc39f095d 0x1f0461e4c598d96) (w 0x1445cb4c5b8f86 0x19ac2978664972f 0x19ae39f86ee8ccb 0xb5a62ec03105a5)) (q (w 0x15ec2e54c5f8062 0x1be43eb86f298c3 0xf0423384428df3 0x21343ee884a98c7) (w 0x21364a889a69097 0x2792582c39d1609 0x1c944f64a339466 0x2a7a4f6ca330e62))) (q (q (w 0x9644f54a33874e 0x12cc28f4c6584ce 0x15342a3851e98cf 0x29563fe8a5498d3) (w 0x31ae318862f0ba5 0x31b62a987550a69 0x1022637c7bb0f7a 0x4b40b64c718562)) (q (w 0x10240988b3c98e7 0x8c37a4c758816 0x31e62bd85a098ef 0x1bce13f86cb0de5) (w 0x1b8a63dc12f0bad 0x174a2ccc7cb0b32 0x2d2c4244c7d89de 0x2044342860f1697))))) (q (q (q (q (w 0x1cb41308ba298ff 0x12c2640c3a71006 0x1dcc3dc4c83884a 0x66c3344c858f1e) (w 0x32260fb84ac990f 0x1ce4645c7930f75 0x323e23284ac991b 0x2842648c77b0f71)) (q (w 0x110a649c8011006 0x2eba64ac6330c6a 0x154c3314c97874e 0x286e3fe8a1a9933) (w 0x10fe22287e9087d 0x11163c98b7d187d 0x1fa442c9971109 0x176a483c491120e))) (q (q (w 0x1be22eac5d50fc2 0x2b0a2edc77904fe 0x26d44584b7d902a 0x211a458c07f10fe) (w 0x110c3f183c718a6 0xe3c4948185087e 0x167a64dc83108ce 0x1da43dc4c9d8b32)) (q (w 0x19dc33a8aca993f 0x328e0ca84429943 0x1fc2652c7e30881 0x326c25642438486) (w 0x1cac40f4c9b88ce 0x32a63bc86f8994f 0x32ae2a385530f71 0x1102656c78f108d)))) (q (q (q (w 0xf04657c833062e 0x32ce2368cae9963 0x1640bb4cb58782 0x32e609a85d4996f) (w 0x102265dc7970f71 0x15541a64cbd8fd2 0x2c1c1e84cbf8aa6 0x26e44758949160f)) (q (w 0x23ae4d989a91226 0x316e62d8949903e 0x330640c813d0815 0x604001885d114d) (w 0x330e259859e90bb 0x4ac662c5910185 0x33264198440998f 0x21a665c3150881))) (q (q (w 0x2aaa666c39b0712 0x183c3594aab937a 0x207a667c6850ade 0x26d445c4cd18e62) (w 0x9b6001826d10ae 0x1b8242bc13b0815 0x1f9438948b98f9a 0x3356367824899a7)) (q (w 0x23fa47cc9bd11f1 0x29cc37248ff9226 0xa8c16b4cd7935e 0x216e42d800299b3) (w 0xdc250ec11f1439 0x1f4c37b4cdb8566 0x20c44274cdd8fbe 0x2dcc44a4cdf9026)))))) (q (q (q (q (q (w 0x221403f4b738006 0x15ec08f85c8910b 0x2054277871099c3 0x3396360870299c7) (w 0x2a6a629c36d18a5 0x1fdc5624a9b86d6 0x2e4e3f98b92958b 0x2a42626c73b1899)) (q (w 0x10645844a918fea 0x2cd63a08b349613 0x2d725b1c3af16c5 0x1c7c5ba4ce78782) (w 0x2dfe30c8b7e96eb 0x323a379c7370de5 0xf045904c8f8732 0x2ff632d8bfc9643))) (q (q (w 0x33822e1c5ff0b85 0x17945724ce18bce 0x2d861e08b6095cb 0x326a63ac41d18e9) (w 0x115c53d4c9b991e 0x2186430800294f7 0x6a001c8650005 0x21d400d486590d6)) (q (w 0x21ae441807e8037 0x1fa43ac87f00fd 0x222c04b407f910e 0x21fe44780b4812f) (w 0x2d2441c88d0169 0x22bc0f340b59122 0x221e45a823a83cf 0x8ea445c8b30475)))) (q (q (q (w 0x235c1b1423b916e 0x14b6498852c86c7 0x150a446c9350a85 0x24dc2a1488f9272) (w 0x22464a185848a87 0x18b22c2c9450b09 0x256c31648af92be 0x18b64ae862c9167)) (q (w 0x1d4a45ac9850ea5 0x260c3a948b79312 0x1d4e4c3875291af 0x1f42498c9a10fa1) (w 0x26f444147d19346 0x222e4de888a9107 0x235a459c9bd1165 0x267449148d7937a))) (q (q (w 0x24d64ce897e9247 0x223a443c99d110d 0x25b4492488f933a 0x24de4b68956924b) (w 0x21fa04bc96d012d 0x25b40f3487f92da 0x23ee4dc88fa83cf 0x2232432c9b910c9)) (q (w 0x26e445a488d9372 0x24c64dc8930916b 0x232246ac91311a9 0x244c00d48c99226) (w 0x2d648980b48037 0xd8a11dc9130475 0x26d446543639226 0x244e4da89909197))))) (q (q (q (q (w 0x245a43ac9b510e9 0x26dc42d4917936e 0x24ae4db892a90b7 0x2472448c9b71121) (w 0x269444b491d934a 0x22f64d288bc912f 0x259a430c99710c1 0x25a4001493992d2)) (q (w 0x1fe4b4807e8007 0x237a296c9690a59 0xac5d548df9212 0x250e4068ce09213) (w 0x14d24a2c46d16c1 0x256e1a689578ee6 0x1c620c9c1930015 0x100238ac7150fbe))) (q (q (w 0x1fbc2e04719874e 0x1f9c2df495d8fb6 0xf1c223495f8faa 0x25a60c2843e92cf) (w 0x634061496d810e 0x25fe1e4858b0256 0x2aaa4c1c7f30ded 0x1f8c58f49858d8a)) (q (w 0xe1c1cb896c930f 0x124054498988ca 0xf0441884409323 0x20d40c98442932f) (w 0x154c2a785c0933b 0xd342a885c09343 0x217a4d1c9a1197e 0x318a4d2c3ab075a)))) (q (q (q (w 0x2fe24dac18b106a 0x1fcc52c49b781da 0x1542b980a89373 0x29661e3800a937b) (w 0xf045934b1f8792 0x1fcc36687f0964f 0x175c40a84f296c3 0x18044e34bab8baa)) (q (w 0x181c4e54bf98c0a 0x2ae44e349cb8bde 0x20d432049cb9396 0x318e53388ee9573) (w 0x33861d3871907a2 0x32be1e48caf0a69 0x33a618a8cc90a69 0x205c22083150581))) (q (q (w 0xf04203840b0fba 0x33ae1c88c82880f 0xe1c6038131080d 0x119420d8ceb094e) (w 0x2a862368aa0880f 0xb9e0b782e702e1 0x33b614c84030226 0x1af2677c5750f79)) (q (w 0x1f9c2de4cf18aea 0x2fc0a14cf38faa 0x1e643884cf583de 0x201c1ff4cf7901e) (w 0x33ee12e82da99f3 0x25e031855f012d 0x1bd4378854f09bd 0x33fe44484ec99fb)))))))) (q (q (q (q (q (q (q (w 0x340614d824d05ad 0x304c14f837505b1 0x341625d85a69a07 0x341e0aa88ed16c5) (w 0x29e2684c29b1825 0xa7c6844d0b8606 0xdc12d88649a13 0x343607080650976)) (q (w 0x662687c7eb0ba5 0x34460e981cf01de 0xfa2689c3bd0015 0xf4268ac3bd04ea) (w 0x20a42184d1781ba 0x346e2bf85a09a33 0x34761be80630671 0x220e2bf81171105))) (q (q (w 0x222a68fc03305ad 0x304a690c3070d92 0x348e0ac81530072 0x349601c820b02b1) (w 0x2f8a693cc6307a5 0x1682694c72f0972 0x1c1234cc9430d32 0x253434c4d2b8d82)) (q (w 0x238447489511146 0x1a6608f857b0bf2 0x202c15187231a55 0x21ac48e84ea9a57) (w 0x191432589329a5b 0x34c61468bb69a5f 0x502699c9511135 0x44c0aa4d35816e)))) (q (q (q (w 0xfb420680c51a6f 0xb6c16c824b0532 0x9743704d398772 0x232443b8d389a77) (w 0x34f64bc86e29a73 0x25062b088671281 0x34fe36087230dc1 0x34a26a0c93511cd)) (q (w 0x45443f4d438bfa 0x217c434857f02fa 0xc0c184892d1266 0x45606e83a9060e) (w 0xa6443fc1130821 0x19c03281149a8b 0x23a468e83390666 0x9645d088e711a6))) (q (q (w 0xcce0be8436822b 0x25341e987cf17a1 0x1b8c4bc8977156e 0x1afc14c87128673) (w 0x19aa6a3c6e105aa 0x19142d0466b899a 0x1c0874d498afa 0x353614383e69a97)) (q (w 0x353e2d184c310b5 0x94436285991555 0x22c41074d51876a 0x15fc5b98128841f) (w 0x37461748b18af6 0x15f431385a096e7 0x22ca6aac6791aa7 0x15f40bf86491aa6))))) (q (q (q (q (w 0x218c4b086529aa7 0x168429d85a28ca7 0xed44c284c68a77 0x24cc42c8867122a) (w 0xf9c1dc842a90b3 0x104c1f5486387de 0x1b2438249618772 0x355e01f82d6930b)) (q (w 0x356616a801105b1 0xfa26adc53b0ca5 0x1b826aec3b90826 0x12344404d5f84a2) (w 0x200c4fe4d61891e 0x35961d48d169ac7 0x2dba6b3c56f0d71 0x8040ac4d699002))) (q (q (w 0xdf416d4d6b8072 0x35be24384009adb 0xb626b8c3af0865 0x293a6b9c2db046e) (w 0x1b3c37b4d758fea 0x1ae42b78a349aef 0x35ee34286b89af3 0x10026bec20910d5)) (q (w 0xb526bfc3ff1a12 0x24ba6c0c24d0536 0x360442f892f8066 0x36163c98a529b07) (w 0x29126c3c4130955 0xffc60582991762 0x2d526c4c3af0912 0x2a4a5aac7e70fba)))) (q (q (q (w 0x1b146af4a93818a 0x7840ee84389abf 0x362e1df800a8873 0x3bc6c6c1010015) (w 0x28b24ecc9d91b1f 0x23741c14a2d8c0e 0x36461d78bae91bb 0x29bc261826317c5)) (q (w 0xa244d64d939606 0xaec38949ad8fea 0x1ce46cac8170da6 0x36661fc82d89b2f) (w 0x366e49686c510bd 0x36763c7882d1089 0x35ba6cfc7cb0e09 0x2efa6b7c3af0236))) (q (q (w 0x1b0c36f4bbf875e 0x368e1b984ac9b43 0xb526d2c1d702a9 0x24c26d3c35f06b2) (w 0x24c26d4c3b70afe 0xf9a498c3b50d8a 0x1e443dc4dab8856 0x36be3618d3a9b5b)) (q (w 0x1fc26d8c6cb1521 0x21aa2c8c591077e 0x6ba6d9c487090a 0x2aaa6dac17b03f2) (w 0x179c63c474d8e9a 0x2bd62f38af49b6f 0x36e609d858f1649 0x23d24eacd8d13a9)))))) (q (q (q (q (q (w 0x80c5ec4dbb926e 0x1b3c5484dbd81ae 0x1b7c3e5859e9b7f 0x370e1448ca89b83) (w 0x12c26e2c36f057d 0x304a6e3c39908de 0xb6412d8dc986fa 0xa8c5d28d010806)) (q (w 0x372e01f87291016 0x37361cc84730959 0x373e3eb87eb0b7d 0x374641988131959) (w 0x1bd26e9c6851569 0x37563f984d11b9e 0x32461cd856d1921 0x47c2f98bf70809))) (q (q (w 0xec41d9885a9baf 0x47408c8a789bb3 0xf0c1e2800a9bb7 0x377e18f82489bbb) (w 0x37862c0858314d9 0x2e2a6d7c76b1b5d 0x106c204840b057a 0x35422a83d09bc7)) (q (w 0xcc06981589bcb 0x257c2a68cf29bcf 0x196c2b486bc92bf 0x16f401584e099e7) (w 0x23ca6f5c5b91bd3 0x7ac09f4ded926a 0x222644484e89bdf 0x37c638187010542)))) (q (q (q (w 0xf4a19cc2610671 0xce43e687cb1676 0xf04205433984c2 0x37ce25985209677) (w 0x2dae5338a6f16d5 0xc825c3c3a1170d 0x36ec4a14df58482 0x61c2214dbb9816)) (q (w 0xf1c6654df78792 0x37ee6fb800b1bf3 0x37d26fec26b07a5 0x15942ab4df586d6) (w 0x216c48d84e89bff 0x15ec2bf87051c03 0xdbc4234e038f82 0x381e14186f49c0b))) (q (q (w 0x21840f08899024d 0x652704c40307fe 0x382e224844108ce 0x16fa706c4dd0015) (w 0xa0c61d4e0f8c32 0x384e3f785bc9c23 0x383270ac6cb0e2d 0xfb460e83bf077a)) (q (w 0x2fa65f481569c1b 0x385e397803f05b6 0x2f1a70cc20502a5 0x54a70dc3bd082a) (w 0x2292699c5c91a66 0xce270ec9b310ee 0x25d42cf433981ba 0x37467049758dbe))))) (q (q (q (q (w 0x38864a688f49c3f 0x254a711c93711d1 0x16842e38e2594de 0x23b40aa4e278af6) (w 0x140884e298806 0xe9c546410d821a 0x2a3627387008223 0x34fa715c02d09bd)) (q (w 0x3544524d3f84c2 0x38b64bd8700914b 0x5ca717c4d31701 0x38c607e85bf0046) (w 0x1752719c7cb0e01 0xc46f94e358226 0x161c2dc4df38dc6 0x38e62bd85c69c6f))) (q (q (w 0xb6a715ce2b0ddd 0x2dc09f4e3b84b2 0x38f62ec85d303e6 0x16fa566cacd0e31) (w 0xaec2084e3f818a 0x3572720c3c3102e 0x3fc60e4d5d88de 0x391606285bc9c87)) (q (w 0xbea723c0ad0249 0xce2724c01f0052 0x22e41e74e4b8972 0x269406483d09173) (w 0x3936440886b10b6 0x80c602cc0507a9 0x24d44a54e4f81aa 0x2e9427d87049ca3)))) (q (q (q (w 0x16fa729c80b0546 0x1b3c1634e558fc2 0x37642014e578d96 0x396e063885e9cb3) (w 0x21dc4648d9902ad 0x32c06d885a9b33 0x318272fc1551cbb 0x3986405811f09ce)) (q (w 0x2202731c7cf0b95 0xef46c54e659bb2 0x100c3e687049b17 0x25644aa88f7126a) (w 0x37b43824e679016 0x172c3e787cb0806 0x47c2f884e71cce 0x13942ec4e679016))) (q (q (w 0x25ec20187050226 0x92c37a4e6994fe 0xa2c2a284de9cd7 0x1de437786f10f7a) (w 0x7cc09f4e6d8732 0x39c616581549cdf 0x39ce14f829b14f1 0x173273ac9630cf5)) (q (w 0x29cc4504e7789ce 0x39ee43b81569cf3 0xe9c06e8ab31a2d 0xf3a73ec5e7023e) (w 0xe543da4e7f846e 0x3a0e1d383ce9d03 0x1c1a742cb0311c9 0x35c5724e879582))))))) (q (q (q (q (q (q (w 0x3a2e7428b749d13 0x367c2e34e8d84ba 0x1e4c40788469d1f 0x2d663f98b589d23) (w 0x137a62cc73318b1 0xd3c01387f30aa2 0x1de413f86f30de2 0x371467146f38d96)) (q (w 0x21a749c6cb1762 0x4ac0b64e958426 0x3a5e2728e388257 0x3a663c686d10e25) (w 0x3a6e1cf841f05ed 0x3a763c686d119c5 0x36c274ac2231d29 0x9843724db18e66))) (q (q (w 0x3a8625c8af69d3f 0x1b8a751c2671745 0xf42752c3cf0f9a 0xd543814ea7819a) (w 0x7ac0b94ea986b2 0x4c40ba4eab82ee 0x13bc6e94ead883a 0x2cae20e8b2a9ba7)) (q (w 0x1b82757c79d108d 0x24542624eb194d6 0x17ec4364eb39892 0x205c6f14eb58972) (w 0x3ade594881e9bc7 0x203c7574eb985aa 0x20643068ac69d5f 0x4c42074ebb826a)))) (q (q (q (w 0x10941ce838b010e 0x366e3618d9a881f 0x200c1d3845f1d45 0x1f34758881e9d47) (w 0x1f2c36f4eb18f86 0x3241e94ebd8b46 0x100a75fc261075a 0x11bc2154e719ce2)) (q (w 0x307a760c3ef07da 0x38c5724c1f89a6 0xe9c4018ba29d87 0x278612c89e09d8b) (w 0x2bb2763c4570865 0x2bea576c3bf0842 0x14d257dc7f504f2 0x180c0ac4ec9906a))) (q (q (w 0x205c1604ecb807e 0xeec4554ecd857e 0x3b3e139800a9157 0xf145f64ed1850a) (w 0x3b4e22d8a2a97db 0x3b5607180d51391 0x3b5e17b809f05f5 0x392e2fe872f1c95)) (q (w 0x5d2271c02309c5 0x5d276cc171003e 0x1e3438d4edb80be 0x20bc4244edd8da2) (w 0x21aa770c6811dbf 0x502185c92d0616 0x834765492d83de 0x3d403981ca841b))))) (q (q (q (q (w 0x3b8e02b82fe9d97 0x102a772c05905fd 0x3b9e1e28087026e 0x2a774c797108d) (w 0x1492775c5bd01e6 0x11c44b04eed89de 0x3bc6629884e9ddf 0xbfa57fc3bd15fd)) (q (w 0x3bd60288ef3850a 0x217a496c0bf1259 0x114c4fc4ef784a6 0xad42064ef9940e) (w 0x14426a85229df7 0x367e6cf85ca9dfb 0x3bfe2c580b70b81 0xbfa5e3c3c3178d))) (q (q (w 0x8417e4f0184fa 0x24b45934f0385ee 0x16f42a684e0964f 0xa040054f058b7e) (w 0x1fbc1f64f0784e2 0x502784c58b1e0e 0x164c3f84f0b878a 0x3c3e41888469e1b)) (q (w 0x29b2788c02b09bd 0x1432789c4b7097a 0x2b4c1f64f158abe 0x3022569c01f0046) (w 0x742604c7210d82 0x235a78bc46d030e 0x35c5f248d78612 0xd9c36582c69e33)))) (q (q (q (w 0x392401582ff0dea 0x3a5278dc007003e 0x3c7625484ab0716 0x2a78fc7ef0ba5) (w 0x16e42de802b016e 0x3c8e1e08c709e43 0x3c9676b805d05f5 0x2c22660ccc1010d)) (q (w 0xbda793c08300ba 0xac41c58f270042 0x1cdc70a438b9612 0x13443a18b829c2b) (w 0x1fb43ef8bf29707 0x2e5e3a18b969e4f 0xad439e8f2715e1 0x20644964af1902e))) (q (q (w 0x3ca61e084089e4f 0x3b8a795c4b90b45 0x205c70a4f2d873a 0x1f4c3784f2f856a) (w 0x38cc2e54f318fbe 0x2672719c95112f6 0x26761e48009000a 0x3cce22481ef1c15)) (q (w 0x2a42ab81bb0329 0xcf419d833f0886 0x1a4002802d0042 0xcfe3948e66867b) (w 0x3cd625e826b0dc5 0x3cde32a865b0a69 0x386219fc2a3067d 0x16fa2f6c11f0bda)))))) (q (q (q (q (q (w 0x28402d4f3989a2 0x3cf618b84469e77 0x50a79fc09d00bd 0xa041f64f419d56) (w 0x33f27a2c0fb1e87 0x5ca7a3c7d30fbe 0x168c0898031018a 0x24944a685cb0a12)) (q (w 0x1b8c4b7897712a2 0x15ec36087210972 0x168a7a4c5e309ce 0x178c25c87051ca2) (w 0x3946360857b09ce 0xe9c06e8d270805 0xe40198e649a4f 0x3d2e12082c09ccb))) (q (q (w 0x73403881870015 0x3b227a6c46d03a6 0x3b44bf4ec99066 0x33de3688cf692ff) (w 0x2fb274ec7391d39 0x163c4db4bed9032 0x35a62f28d68936f 0x377a335c7770cd5)) (q (w 0x1b2c4b84ddf878e 0x2e3e4088b8e92e3 0x3bd27a7c81318e1 0x1d0c77e4ef58e86) (w 0x2b8e3908ae29dfb 0x220a5c1c7f31705 0xed469048838766 0x37961d48de49a43)))) (q (q (q (w 0x1112749c7351d25 0x178c7304445901e 0xe2e20c838a9cc3 0x2eca5bcc61316f1) (w 0xf1c6744b97972e 0x25b6233896c9767 0x383204bc207012d 0x11b46fd42078fe6)) (q (w 0x37ee22d8e4e99d3 0x3c72379c7330de5 0x1fdc7754e0d8832 0x3bae3f58f209c9f) (w 0x38ca578c41915e1 0x20ac6a94e339012 0x375e4068dd69aa7 0x297252fc80b14bd))) (q (q (w 0x20247a44a5d901a 0x394e3948e529e3b 0x380a6c4c8071b11 0x117c08a4e038f96) (w 0x377e36a8dde822b 0x2de2441c0cb1105 0xe543794b799032 0x3bae3eb8eea8de7)) (q (w 0x2d6426886191b9d 0x1fcc6e786ee9e43 0x20cc3ad84489e93 0x15ec2f08c3c9ea3) (w 0x1d9a7a9c64d01c6 0x3d5618b87730f1a 0x255a7abc18b03a1 0x350438249578ef6))))) (q (q (q (q (w 0x1b0440582a31822 0x3d6647b89789a83 0x1b8a6a0c7231a81 0x2c0c43889351ca6) (w 0xa8c20188ef11e6 0x98436083a71016 0x33ee3978cfa9ca7 0xf1c369826f189d)) (q (w 0x9d4143800a84df 0x23b64768400989f 0x14d27adc41b0815 0x3d7e3bb8f5d8ee2) (w 0x1b4c58a8eaf057d 0x203c38a87110fca 0x97c127885e9d5f 0x221444c81289ec3))) (q (q (w 0x31ee2c78c7a910b 0x110a664c75b1991 0x3d9641a8f638316 0x1ed27b3c311068d) (w 0x1dc43784f6985e6 0x259e41989669ed7 0x2adc607ca6f181d 0x32b27b6c9b31352)) (q (w 0x1f944244cad905a 0x3dc618e84409edf 0x1fc4cc4f739066 0x3dde01c81569eeb) (w 0x9e41f74f798416 0x2c6658c89b29ef7 0x3df625c85fb1d79 0x1ccc6454f7f8e56)))) (q (q (q (w 0x259e18f89669917 0x207a7c0ca7316e9 0x13cc2ee4f839356 0x1eec2a487b49f0b) (w 0x3e264188ee89f0f 0x3ba27c5c4dd12b9 0x1d41a64f8d8fd2 0x3e460658d1a9f1f)) (q (w 0x16826c9c0db1b25 0x3ac41e94f9381ba 0x1bc43a184de9f2b 0x1fac3ec85890dee) (w 0x20d458f8b489f2f 0x26925a4c46d0316 0xeec1f540df81be 0x33e62448cf89f33))) (q (q (w 0x16fa613c03d184d 0x14d27cdc4d30206 0x1dec4ad4f9d8efa 0xe9c605495b869a) (w 0x3e763ba8f9c9f3f 0x2f1613b877d1789 0x11024adcccd12b5 0x3e861e3831508da)) (q (w 0x10fc0c28c070959 0x2b827d1c31508da 0x33344d14fa594d6 0x268e3f387d508da) (w 0x2d147d3c8531455 0x1b827d5cdf91f53 0xd341a387690496 0x3ebe53483d49f5b))))))))) (q (q (q (q (q (q (q (q (w 0x268c0db8fa31f55 0x2ecc18a843f030a 0x11b46fc80071692 0x9be157826e9347) (w 0x2d2423680751765 0x3ea47d04bb3800e 0xc545d9834d1312 0x1c5a4895708da)) (q (w 0x2ece068885a9693 0x3e863e687bf07fd 0x54a7d1c09f00b5 0x1f0c1fe48e391c6) (w 0x2b445d443fd880a 0x3ea60f08152880b 0x3eae1308a751a7d 0x3ec61d981170805))) (q (q (w 0x3a6a7c0cf8111cd 0x81a7d9c7410506 0x2b42014fb581fe 0x3ee613082d69f6f) (w 0x207a7ddcb0315c5 0x3ef62fd84b919ae 0x1dfa7dfc9b1103d 0x1fdc7774fc1864e)) (q (w 0x183455a4eef820a 0x33e61d78cf89f87 0xff261dc27b1875 0x145c2704fc58546) (w 0x17042de86e9005a 0x1fd41448c348a2f 0x10c43e886a9f8f 0x21f640c8bdc8087)))) (q (q (q (w 0x10225eec2a105b1 0x105c1f54fc99032 0x9641ea4fcb8772 0x3f3e096840c9f9b) (w 0x3f461dc841707d9 0xafa61cc2051871 0x1b144454fd38482 0x3f5e2c5800a9fab)) (q (w 0xffa7ecc279051a 0x37c1ea4fdb875e 0x3e561308f9481bf 0x3c9e2048f271619) (w 0x100a7eec4211801 0x1fd45f74fdf9ce6 0x3f8601882d897df 0x387a7f1c4e70b8d))) (q (q (w 0x3644334fe5823e 0x117c5384fe78192 0x3fae01684e09fd3 0x39aa7f6c4b917a1) (w 0x2f465e883d30966 0x276c33086590a69 0x4a27f7ca3d1cd7 0x13442dd4129912e)) (q (w 0x27e43688f549fe3 0x27e27f9c83314a6 0x14cc7f74ff58ef2 0x3fe65f386e29fef) (w 0x290204ec09d00b5 0x28be5178a391c96 0x2cea520ce4b1469 0x29bc5e84ffb8226))))) (q (q (q (q (w 0x2f464938921156e 0x2f427feca41149d 0x2f4606e87c10f86 0x2c4a7ffc60b1371) (w 0x3d52589c0c50966 0x16f27aac6d11066 0x1efc3e185b91626 0x400631c87f09627)) (q (w 0xbf2801c4d30a3d 0x3c92802c0a1014e 0x2e5e3658ed1172e 0x401e2dc802b0b79) (w 0x2e5a804caaf1fd9 0x8c2704b978e6e 0x8c00f85baa017 0xfc213ec27d05f2))) (q (q (w 0x402468b43f19da2 0x3b4c4ed50098bfa 0xa2c26d86f8a01b 0x40c26c85ba89b7) (w 0x136e3be84daa01f 0x3bb2808cb371455 0xf3a267c051099e 0x161c7ff4a7794ee)) (q (w 0x9227ffc65d1ddb 0x1b2c54747658eca 0x39bc2e94a8f84fe 0x404e41685349cdf) (w 0x28627f6c5fd1fd9 0x1e4c38950159016 0x406611e82bea02f 0x55a80dc92d0885)))) (q (q (q (w 0x2abc7f6501d83c2 0x30e63e18c389fdb 0x392e5278e4b1479 0x28d280fc9ef146a) (w 0x1f0c5278a3d2012 0x1e5c04350218f82 0x212442386912047 0x409e3fe8a56a04b)) (q (w 0x2d14814c3c10fe1 0x40ae2268a191442 0x149428f8f9b1e75 0x134439a860b09de) (w 0x40a279dc5870fe6 0x21545154f9b9062 0x30fa816ca4b2053 0x13bc62c4c3f8e72))) (q (q (w 0x1ce43d9502f9472 0xaec20450318f26 0x13942ac850aa067 0x1e4c3998c590f66) (w 0x32340108fa2a06b 0x2dc0844fa39726 0x3ffc2df8af3003e 0x3e8c27a85870d0a)) (q (w 0x15bc39f85290a3e 0x18547d1c7f309a2 0x40bc51d4a399472 0x28e651c860f1f46) (w 0x28ee2788c591485 0x294c7d1c7931095 0x28e651c8a3b0d0a 0x294c52286151ba5)))))) (q (q (q (q (q (w 0x20043ff87fb147a 0x20b47f78b129ba7 0x9845c78dfb0faa 0x18243c98731007e) (w 0x291451a8a4f0b0e 0x28e46e98a3d14a6 0x40b481381450796 0x291251cc8010ffe)) (q (w 0x13bc2224dd39002 0x1ffc6e98a530e72 0x28ec5174dfba04e 0x2f447af9034945f) (w 0x2e3c3ea882f1477 0x1b2c3c98731007e 0x28bc5298a350e66 0x407c3ff88010b2a))) (q (q (w 0x28e42ca90271bf6 0x183c63e4a2fa05a 0x2f462b790309473 0x27bc40e8a2f1455) (w 0x28be3c98b8e903b 0x31ba63ec661201d 0x3aba6fdc3a30ae6 0x3abe27787930e72)) (q (w 0x3ffe26b877d0df1 0x1b8a807c6cf0fe1 0x1e4c58a502f94d6 0x1ffc50c8a53162b) (w 0x14d2818d0271006 0x2acc5da503589ae 0x2f1472089f90226 0x40c078803f0016)))) (q (q (q (w 0x3cec2e08a35018a 0x288429a8fef0c0a 0x5145258a19148a 0x200c40090350336) (w 0x20c43f387d50fca 0x409c818882d105e 0x27e2559c7ff14a6 0x230c6e68a67176a)) (q (w 0xa6415e82d71d2a 0xfc42585cf0e36 0x1cb451a8b130f26 0x3fbc5278bbd04c2) (w 0x28645228a210a6a 0x200c400881d0ff6 0x20c43f387d50fca 0x409c818882f105a))) (q (q (w 0x28c2461cab30336 0x21fa559c7310e5a 0x230c529487f857a 0x3abc51a48c38ffe) (w 0x181422a8c39007e 0x292c5228a2113b6 0x230c52988311002 0x28f43ff90272062)) (q (w 0x2c4e3ff8a529187 0x1cc401f87331475 0x294c5228eaf146a 0x40c43f287d5105e) (w 0x230c2ff88010ffe 0x3abc5224a3ba04e 0x409c51d8b131ffa 0x2912461c8c31002))))) (q (q (q (q (w 0x16e251dc801169a 0x14d481a86090cb6 0x20b44178a3d148a 0x200451d87d50fce) (w 0x4f43848410977b 0x15242a280871666 0x11544ed47098ad6 0x190c32f8c3d178b)) (q (w 0x1e7454c87091af6 0x288429a86851096 0x20bc50c8a53148a 0x1fa43ea8831105a) (w 0x2ef406e85ff1476 0x1ffc4008803204e 0x1c263e087c30ff6 0x2ff25dec60f0d75))) (q (q (w 0x28e480f4bfd8c12 0x1e7429a8a9917fa 0x3b8442587e7105a 0x294c5228685169a) (w 0x1c2481387ff1002 0x1c26461881d0ff6 0x27ba40ec3731819 0x163c3f847098e12)) (q (w 0x28e681a86f49187 0x17025fec3c10821 0x14d2287c5bd0a1e 0x1a2c369800b099e) (w 0x1cf42e9871719ee 0x161c3058db909de 0x3c0c6ee44cf856a 0x1fa458a4c0d856a)))) (q (q (q (w 0x40b415a84190812 0x28643fd8709204e 0x20045214b159006 0x2c545894a438ffe) (w 0x30e6326869c962b 0x28aa226c44d1441 0x1f943ea87e72056 0x28a642a8a2899ef)) (q (w 0x28ea226c44d1455 0x1fec1f98a5719ee 0x286251dcb150ffa 0x28ee51d8cf79006) (w 0x1cf42778d0f0e2d 0x334c5c74d0f8c1e 0x1c4c3f28e90971f 0x334e3c9873d0ff6))) (q (q (w 0x1cec6bdc7930e29 0x3baa669ccd309e2 0x1c4c6ca86d11e6e 0x2b244ed4e918c12) (w 0x161c30480c501aa 0x276c32e86b69593 0x228c0a981f70406 0x181c56483d111d2)) (q (w 0x2bcc08987c3146a 0x2c5434286090b0e 0xad43fd8cd3099e 0x1cec74844cf8e12) (w 0x200451382b50ff6 0x18242c38af30f26 0x1c242678a270d0a 0x20048138a3b162a))))))) (q (q (q (q (q (q (w 0x1c6c5b88712899f 0x289e38487fb0f26 0x2c5434287d51089 0xad426787d7144e) (w 0x1e4c3fd8709204e 0x1cec5c744cfa04e 0x28b62ff8a2c944f 0x1a146878ac32041)) (q (w 0x1fec3848b151ba6 0x133c38482b50f26 0x289a267ca3b204e 0x133c67b4a278f26) (w 0x32f442444cf9626 0x3c2a51dc2b50832 0x28ec58684090d12 0x12ba564c2b50832))) (q (q (w 0x3d3c6608a99073a 0x3b5c3ed8cc0873b 0x1cdc5cb8ed10716 0x106415a8bed15e2) (w 0x115470689dc9627 0x1f0c8044b718896 0x2c4c5288a370f82 0x20045238af116e2)) (q (w 0xad47948a23028a 0x286c20c87fb14aa 0x1f0e3fe8709099e 0x3c0c02e80a10d75) (w 0x2eac09e8b0514c2 0xe2c54c8419056a 0x14d2589caf10e76 0x2a645898cf30cfe)))) (q (q (q (w 0x161c39d8e990716 0x2bc43e18a3f0c12 0x286c52a8a47056a 0x1c243fe81450ff6) (w 0x1f0e40084cf162a 0x286e3fd8ac91925 0x286c3428a3b1431 0x133c3e18b15028a)) (q (w 0x286e40187fb0e12 0x106442487e90739 0x286c5218a170d0a 0x133c3ff88030f86) (w 0xe763fd8709162a 0x133e20e82b51619 0x5da384c055010d 0x19b44254047808e))) (q (q (w 0xaec38b47c38f02 0x28ee05387b49437 0x8ac35d4a3f8f66 0x175c3f390250ade) (w 0x184434285d509e6 0x2e1c5304a99826a 0x4cc02980869593 0x3a02578c17102ee)) (q (w 0x4d459d4b138e76 0x2dc60118f04962b 0x15642864b8f8b7e 0x8a410b8086972f) (w 0x13741458982997b 0x33ce2a6866299a7 0x1ef267bc8311bed 0x1a440434d0f8746))))) (q (q (q (q (w 0x12bc424809f1c1b 0x103e15a840e9d03 0x3232748c1311659 0x13745c04eaf8ae6) (w 0x32f415e8b0c9703 0x1dd44c14ed78836 0x3c0e1ce89d09dd7 0x28ba5c0c7f31701)) (q (w 0x1a1409a8af30fce 0x40b450c90271ba6 0x2742781c8031e06 0x3c0c6e9902d0c22) (w 0x1b40e94dd3873a 0x3c2e01586f49e07 0x11ce4fc847313b5 0x11e479bc0f50015))) (q (q (w 0x21240b68691180e 0xaf425584af1d02 0x2c3476b87e9078a 0x4d458a8f5b1c82) (w 0x409c1e587fb0836 0x29141ce89d11ba6 0x374e4018a191002 0x4d43068e310015)) (q (w 0x2e7c70688489c63 0x14245b680409c1b 0x1ffc6e98a288083 0x2c3477482c09453) (w 0x3d6c20d83c30fd2 0x4d451487fb14aa 0x285c1ce89cf1486 0x3a063ff8dd31006)))) (q (q (q (w 0x1fa47408b0f1c19 0x29543fd8a291eb6 0x285c1ce89cf026a 0x374c52187ff1006) (w 0x200c54c8a169453 0x1fec1ce89cf1486 0x1ffc5148a4914aa 0x41c005439d9ba6)) (q (w 0xb429149cf81e6 0x1b4c50d4a178042 0xfb41408f049437 0x116c1ea4a298fee) (w 0x205c15e84109493 0x3a60748f3694ab 0x281a54cc02100bd 0x32745ef4dd3889a))) (q (q (w 0x2f7e25c8b0314de 0x281a64ec2991d71 0xdec75c4b37966e 0x3d8406f83ce9c1b) (w 0x19340718c7881bf 0x19c63388d6898f3 0x1044220836b0581 0x104412084409d03)) (q (w 0x8440e442419d02 0x49644c81249daf 0x2c1a44cc36b1e95 0xd3a583ca6714de) (w 0x300279bc779199a 0x9e40054c018fee 0x2cf45864f3b851a 0x3d2e06283ec967b)))))) (q (q (q (q (q (w 0x3ff642d88bb0551 0x40262c180ad0b95 0x110a80fc9930f15 0xf0412050219d92) (w 0x409e6178a208483 0x2dda79cc7f31e71 0x14f4759502b84c2 0x3c8639f8f20a05b)) (q (w 0x147a818c4591f99 0x3a9a81bc4d10e7e 0x3b5a06fc0df075a 0x11a44fc4ea7830a) (w 0x40e631e85929daf 0x29da81dc5790b8d 0x149253bc7c90f8a 0x40f602c84d10e86))) (q (q (w 0x2cae39b8ed11655 0x5ca81fc0fd0015 0x26ba820c0eb025a 0x410e28489239246) (w 0x2942822c26707a9 0xb42df4a519e3a 0xa8c70650479e0a 0x412625c8ae09c1b)) (q (w 0x3e965e784b91f49 0x724017863519e5 0x1b8a679c07103a6 0x113c510504b8986) (w 0x1b8a826c9f9089f 0x8f46e2504f8496 0x13826e2c7170e22 0x40d42e05051804e)))) (q (q (q (w 0x41560718a70a0a7 0x1b8a78fc7e31e3d 0x299c5818c110b36 0x1c8c64b86c111de) (w 0x415e44a81268b37 0x412a82cc28707dd 0x9d459c504b84c6 0x416e1518cf89673)) (q (w 0x38d282ec2a319c9 0x1c9c3838aa509ca 0x15fc61e4e358546 0x61c79e8534a0bf) (w 0xf2454150618792 0x418e09985d49507 0x346a6a6c0fb1a99 0xc5c29a4d1b81a2))) (q (q (w 0x162c005844118fa 0x11b43f787e70b12 0x139c74749a39346 0x317a2f4c5e90e52) (w 0xe147b34c5f8496 0x31f613f8f30870b 0x37f23e8c94d0fa1 0x34482f4e8f81ca)) (q (w 0x3a3c55785a69e63 0xaaa747c0e50986 0x1c7c6014f67846e 0x37a66f48e369807) (w 0x28a61f682831451 0x1612784c7f71e11 0x1cac3a5458590ce 0xefc07583eca0bf))))) (q (q (q (q (w 0x419e3f683eca0cb 0x2eba834c91b09d5 0xf47394405880a 0x41b607e8adea0d7) (w 0x16fa837c24b1869 0x13445c990719fb2 0x3ec14683e6a0e7 0x20d44199052a0eb)) (q (w 0xeb479850538fce 0x41de43d80449e63 0x303a83cc2b51585 0x41ee3218c0f94ce) (w 0x1c0a230c90108c1 0x319c2cf490186ba 0x41f63978bde98cf 0xfaa83fc3bb0881))) (q (q (w 0x37d2840c3b9082a 0x356c60a50838ec6 0x32ac1b68a8a9ab7 0xb6a545ccbf0aaa) (w 0x1ef2842c03f0e62 0xa2c79b50878ef2 0x422601384de9e6f 0x422e50c841513dd)) (q (w 0x169a846cd8d13b5 0x9e45a9508f8032 0x424676b8a2096a7 0x16825f9c81717e5) (w 0x34ea849c57b0bca 0x328a84ac6c10e46 0x3942651c5331066 0x178c7f14e518e42)))) (q (q (q (w 0x13945e150978af6 0x194425f859e9787 0x1b4c7a2800aa133 0x4cc0ba4f458fae) (w 0x2e1c7718086a137 0xac417b4ee38e8a 0x3b8e3a28b871dc6 0x9a401a801b1a79)) (q (w 0x197c0e9401b80ca 0x41844198534806b 0x418632b865f1a7b 0x1d422188351a79) (w 0x19e64b28678a13b 0x3d8e7648f630a69 0xaaa84fc03f05b1 0x3bc84642398472))) (q (q (w 0x7f46be508d93b6 0x42861438c349afb 0xdec12e8ff91751 0xe9c68b4ff98d82) (w 0x42963ab86d6a147 0xee4740892d1155 0x429e6a281569d03 0x3d8c5e9c65f17a5)) (q (w 0xeec5a48cb1211a 0x356a854c9db08d6 0x209641188250f8e 0x54a6adc11318c1) (w 0x1002855c20301ae 0x4f404350ad9bb2 0x42c61d683d0a15f 0x1f2c2d250b381a2)))))))) (q (q (q (q (q (q (q (w 0x3f4e1b58fd28b4b 0x30ea828c55120a1 0x16547fb4c3b88de 0x286e40b8a1a9fef) (w 0x2ff285ac8131675 0xf0452a4bfd9026 0x374e2498dd294ab 0x1c625a9c7f516a5)) (q (w 0x204c7cd4719873a 0x2a3e3998a8e9f37 0x16aa58ac41b1629 0x11b469e45ab8fe6) (w 0x2ce62348b389a7b 0x3022820c4172081 0x18647174c099012 0x2d7e1e08b5e9c5f))) (q (q (w 0x418284bc809212d 0xe7470f506188da 0x3e5e2978f969c3f 0x3942693c39d1a4d) (w 0x1ca47294e519012 0x3f964068fe49ca7 0x40ca513c811144d 0x205c20750338786)) (q (w 0x4176391905c881f 0x33825d1c39d1745 0xe745664ce1873a 0x3c6e1428f1a959b) (w 0x38c27a6cb491e99 0x1fcc8394e318b0e 0x3a363918e8ca0e7 0x17a2514c7f71451)))) (q (q (q (w 0x12f400d45e99012 0xcf6040833c8037 0x40ca58ac8191629 0x204c63a5033902e) (w 0x17862f08c78a16f 0x3a3263cc80b20b9 0x1cac7de4e8d8ffe 0x2f7e2fa8bde9f7b)) (q (w 0x2eca7a2c4231e89 0x34c00d4bb381ca 0x38d64058e348037 0x148219ec52f0679) (w 0x3c2c67e505d8e12 0x40e285dc3ef2173 0x14fc0da50398182 0x23b4855453f8b4e))) (q (q (w 0x42f613d8c3491db 0x1b5a85fc41516ad 0x3bea36bc763048e 0x2fca3b1c415102e) (w 0x2c44424efb882a 0xad420840b183ba 0x4d44e841dd902e 0x1c7c51850c1948a)) (q (w 0xa341f650c38e4a 0x13478250c581f6 0x196469e50c780b2 0xdbc16250c98cc2) (w 0x432e18f8ddf0ece 0x325a023c0fd008d 0x41aa866c11118c6 0x2184092506b806e))))) (q (q (q (q (w 0x433e016800a824b 0x1ccc4b886ef1436 0x3f42dd4a1b8d96 0xadc58650d189ba) (w 0x1d145c38b3ea1a7 0x2c748368dd4a1ab 0x435e268874320db 0x14227b5c6cd1ed5)) (q (w 0x3c400550d9897a 0x401c72750dba00e 0x398e7318c0aa1bb 0x27e286fd0510b75) (w 0x1dec3de50e1989e 0x439644d8152a1c7 0x16f2873c10303a5 0x35467050dba1b6))) (q (q (w 0x29fc4a88e6299c3 0x20d481a4e63823e 0x43ae41a87f0a1d3 0xb5a876c7770ddd) (w 0x24ec2b050ef853a 0x2334186487590ea 0x24ee3bb86f8919b 0x302a878c0d51809)) (q (w 0x4740ab50f3875e 0x15ec7f68b72a1eb 0x11ac23489d29fdb 0x1fac36990dc88d3) (w 0x375436789ce93a7 0x1fcc3a182830dea 0x9ec21550f789a2 0xa9c1528c12a1f3)))) (q (q (q (w 0x269a87dc3ff0802 0x105c43e4e2d9c5a 0x413c1f650fd8772 0x40be3e6902ea09f) (w 0x292287fc7450f75 0x116c5034a4981c6 0x24ee266893aa203 0x394881c26507a9)) (q (w 0x441e2fd8a34a20b 0x4222715ce2b0de1 0x19ac76445518aa2 0x1d469e50898fca) (w 0x1d481051099e2e 0x427478b502183a2 0x3cf278bc3bb01de 0x10547714f3d9066))) (q (q (w 0x442e02b80a8a13b 0x44361da830716cd 0x27e26cdcd9b0dc5 0x2d32854ca192152) (w 0x27dc4fa910f9062 0x1d846fa49f593f6 0x314c12387f093ef 0x37dc42384410b26)) (q (w 0x3632888c8311eca 0x1d47a681cf0172 0x277429a8b490cbe 0x20cc41a8a4d13f6) (w 0x33f24eec4691062 0xa341f749fb8fea 0x14d44ea8bd2949b 0x40401a49d59426)))))) (q (q (q (q (q (w 0x2514035800b0a6a 0x37e4220831713aa 0xeec2348f651bee 0x27c550403593ba) (w 0x74c1438c9919e6 0x1ac01a89d90016 0x37e418b89d5128a 0x11047b28df713ea)) (q (w 0xd61dd89dd08d2 0x204c5fe89f7108d 0x24b41dd844113e2 0x112c22189f50b8a) (w 0x298c01a44698776 0x27560809058806b 0x298c043865f1e05 0x276618c831f0a6a))) (q (q (w 0x2b3a4eec42b07d5 0x4ec85f49f18c76 0x284e5c3910a93eb 0x408a550c06d0395) (w 0x2b3e42488470d12 0x1f743f38c7f1f09 0x11d47c74bd38d0a 0x1ae43cb8a6298ff)) (q (w 0x1ddc3a34c999096 0xd9c15e8f870f72 0x15a430f86bd14c6 0x333463f4cf38cbe) (w 0x197c64c4c7f8ef6 0x36363428c998ad2 0x210c781cccd0f71 0x284c30f4f4d8d12)))) (q (q (q (w 0x298c0368f8599e2 0x21243448b4d159e 0x3e3e2b488470f2e 0x408e47089511285) (w 0x179c82cc11f11c5 0x3ea285fc0dd2146 0xe6c8714fa983b2 0x20c451050e38ada)) (q (w 0x444e5a68a4aa217 0x293a88ac855148a 0x197c52551178dea 0x19ac527511993b6) (w 0x2f3c40f8a350e3e 0x1ffc85588a31362 0x1e4c5e98a530226 0x1a146c6884b13b6))) (q (q (w 0x14d43ea87e5168e 0x291488a882f105a 0x93414e8d20a237 0x447e2be85a0a23b) (w 0x33a288dc5ff2235 0x11ac888912193aa 0x256443b90ab13b6 0x1654424866d1286)) (q (w 0x442c08f85e70b8a 0x448e23e8a210776 0x377c29a866d1931 0xfbc062908d1a66) (w 0x11ac1dd8f650336 0x3c1c84689dca24b 0x126489249dd847e 0x33dc2208a9b13ba))))) (q (q (q (q (w 0x124c0a2819b08d6 0x47c40085e70af6 0x11f451083bb2216 0x449650c9123101e) (w 0x1c7c4f78e07149d 0x207c259871d0e4e 0x228c53789b115ea 0x276c06b90ab113a)) (q (w 0x1f7c4078a53224a 0x47c40085e72246 0x2fd2703cb471432 0x448e52989510e3e) (w 0x211c33687931286 0x449640085e71092 0x1f4c50c847d2216 0x381e70387f5149e))) (q (q (w 0xb0412280091e19 0x35a40898411224f 0x1c9c40f89a712a2 0x33c430f8a1313de) (w 0x14d4529865f00da 0x3b84336878f0f26 0x8942ba8849108e 0x165456780830102)) (q (w 0x33c640988010b8a 0xee42f38145168e 0x105489351299c0e 0x34cc089840b0822) (w 0x211c770866d0f26 0x171456780831092 0x2d1c893c3b91026 0x44a44ed820301ae)))) (q (q (q (w 0x20042f3857b0b2a 0x1cb475c51299c0e 0x27e4527837b04ba 0x2eec6798c7f0cd6) (w 0x104484584150532 0x31fe1dc83f30816 0x27bc679c72d149d 0x3e1c3d98b871ebe)) (q (w 0x25444d3881f0e3a 0x1a2463f811316de 0x15a464c866d1086 0x204c40085c50b2a) (w 0x20bc29a88310fca 0x5145a38843905a 0x31fe8948e070bce 0x293c39682511d71))) (q (q (w 0x379c51a8ddb0cd6 0x20042f38dbd1ad6 0x28d26dec0d70406 0x1cb43988a4f0cd6) (w 0x36f445189b1103e 0x10448458299092e 0x20042f381130816 0x36f623f83b907e6)) (q (w 0x293c61f871f14a5 0x139427c8a350cd6 0x26c46308af5103e 0x2274451895114de) (w 0x35c6de90ab1136 0x442c29a8c7f13b6 0x44a43f2882f105a 0x381c40988010bce))))))) (q (q (q (q (q (q (w 0x1e4c6728a5289f3 0x269c4bd88470f02 0x422c14c872d103e 0x179c089840b0822) (w 0xee440983f31002 0x1fd452787d51c0e 0x448c5b74c3f89f2 0x2124423866d0f26)) (q (w 0x1fd45278c3f1002 0x204c2f384f90faa 0x13e688d8a071c0e 0x9143f886370b25) (w 0x104470282c10012 0x44822c9c8131092 0x11f450c4c3f8776 0x10448418f9a98ff))) (q (q (w 0x110c61f892d2072 0x30fe1dc88130882 0x3ae4531825d2151 0x422c14c836b0e5a) (w 0x110c496840b0822 0xdae50c819b0882 0x36f61f790f907d5 0x381606b864d15c9)) (q (w 0xe4e2b583931321 0x374851849911c5 0x445224ac4950bfe 0x286427c8495023e) (w 0x15ae5a68b46892b 0x197c7c7842d0815 0x1e3c69985350226 0x21244238ee10cda)))) (q (q (q (w 0x44542bd8499168e 0xf2c2ca8493028a 0x17fc27c80dd073a 0x28d24c8c4951026) (w 0x293c2918a211fda 0x27dc3bb854f0882 0xb9487187bd08f6 0x10442168c2905d2)) (q (w 0x13d429a81130816 0x19b43c9878f1a66 0x211c7708acf0aea 0x17142bd8a4b1092) (w 0x276c88a820310aa 0x51424a88131322 0x3741ce83cb0926 0x28d24c8c5ff09f2))) (q (q (w 0x12cc38e85030a46 0xc457b881f09ea 0x15d44a689a90f26 0x299c4238c31159e) (w 0x171424c8b4711d2 0xf046e991151a2e 0x26441d287e3092a 0x13e406e839d0796)) (q (w 0x1ddc52744958bfe 0xb9452987bd0e3e 0x102c208842d056a 0x54c40f81130e3a) (w 0x2d1c45189a90ad2 0x28644748a670932 0x442c29a847d16e6 0x1fa43ee882f105a))))) (q (q (q (q (w 0x124c0a285ff092a 0x13e406e839d0796 0x15b419e8bc0892b 0x21c7b28957199a) (w 0x110c0c284410622 0xba417287bc867b 0xb962058411085a 0x102c20882e90859)) (q (w 0x13e67588ba285d3 0x6bc0da808b0161 0x80c43b88ad2156 0x29ac7be408b81ae) (w 0x562058c72b103e 0x22e06b88770116 0x1256429849514ad 0x2d347708d8d2025))) (q (q (w 0x26465a3856d9022 0x1ada5e0c9db148a 0x3e12614cd670c3e 0x6f418c80870aea) (w 0x10ac84681bf036e 0x6144ee83e907de 0x276c22184411bee 0x17142ca8b450776)) (q (w 0x398432b8d78837b 0x1e5c529853514c6 0x326442584450f1e 0x207c27289dd8e3a) (w 0x29fc49b89a718c2 0x36ec605866d11ea 0x6f451083af1acf 0x2864649811f168e)))) (q (q (q (w 0x2f042e285e713b6 0x12544298493028a 0x15a43bd8f4c837b 0x197c0368d109783) (w 0x210c6784d118a5e 0x2e247af48438772 0x294c5278bd10f26 0x1cc4393872d146a)) (q (w 0x17fc0a288429713 0x276c5a38991148a 0x207a0dec1bd1087 0x139453f89a713ba) (w 0x47c2bd88030b96 0x19b460588f5126e 0x15b452283af1b76 0x17fc50c8a21168e))) (q (q (w 0x276c235849513b6 0x1ddc39f87b2926f 0x277605087ba9323 0x24da6a7ce5d1a9d) (w 0x2a0dec1bd1086 0xeec5a489d519ee 0x2ebc6f68d2a9087 0x35e64188848926f)) (q (w 0x3c5a6c6c1e30cf5 0x425a703c18720c2 0x1a145de4e5d8cda 0x2d945314bbd8ade) (w 0x2f3c51a856f177a 0x28d2513ca2714a6 0x1cc45c48a5316aa 0x1c7451389ef192e)))))) (q (q (q (q (q (w 0x2c4414c85ff103e 0x29fc4d488110d0a 0x44c4708a67148a 0x286470f90a31fca) (w 0x289e503839d092a 0x442c678856d1489 0x41e25aac3a50752 0x1cac5298a4f0f26)) (q (w 0x148a678c813179e 0x21c2728e6180ae 0x1ae433686890b8e 0x2bd484984b30c86) (w 0x298c5de8a450af6 0x33c451a856f16ca 0x171e2ff881f0e3a 0x293c4178f5f17a1))) (q (q (w 0x1cb45c48a3514a6 0x171c4f787310e4e 0x25444a689a9103e 0x345c47088e914ce) (w 0x3741ce814516aa 0x281c51385ff1026 0x1c0c3a888868b8f 0x171c5a34887982e)) (q (w 0x398a0dec1bd13b6 0xea450545c7901a 0x228c7df4a0b874e 0x3e8c2794a278e62) (w 0x1f9c2ee85d70c1e 0xebc4768113169a 0x17fc24a88031442 0x443c50c88110d0a)))) (q (q (q (w 0x35ec5294b55837a 0x207c14c871d0dfe 0x171c4d883fd09ca 0x42ac44d88a314fe) (w 0x12545228a19023e 0x2d5437fcc930bfe 0x4a4185489b837a 0x29bc2d08f910afa)) (q (w 0x227c2188db52156 0x243448788f91152 0xd4c21841299216 0x1772185c8f90116) (w 0x42ac2d181130af2 0x26a4259887714de 0x2645e785571366 0x333c5448a3509e6))) (q (q (w 0x294c34285ff01ae 0xc2c4d9489f8aea 0x33bc38e881f134e 0x17fc101849506e6) (w 0xc2c094849c8617 0x17fc06b8203092a 0x29bc29f41298112 0xc2c24e890d1152)) (q (w 0x35c10184950252 0x1c7467741298bfe 0x22c24e8ea906e6 0x251c4a7897b1222) (w 0x1f343e785a10117 0x17fc06b8203092a 0x22c60a430b8ffe 0x125418581290f8a))))) (q (q (q (q (w 0x1ffc2ff80d70406 0xc8423d89968117 0x164c17482ad21c6 0x19b4699811317fa) (w 0x212456785350f2e 0xf048938ee1108e 0x291440981451ba2 0xba64098ace8253)) (q (w 0x28d4259871d0a45 0xc484b8af5103e 0x30c44a8894d1352 0xea447088e914ce) (w 0x2124503866d16e6 0x35c1018595224e 0x20042bd85ff1026 0xba42ba8b4d148a))) (q (q (w 0x2e247c1430b837a 0x2e1c24e89ef121e 0xc2c510453f86e6 0x124c52984f50252) (w 0x15ec06b819b0b2a 0x17fc5a68a451002 0x4a60de82031136 0x293c3958aeb1d41)) (q (w 0x4a47578c8b146a 0xba404085750a7e 0x12545a68a451002 0x226c40980d70406) (w 0x42ba094c1bd0bfe 0x1a145e9884b0f2e 0x22c321889e8617 0x2b8a045ca530b8a)))) (q (q (q (w 0x1c7c51a881f14d6 0x3d7c2a98a4f199e 0x1ffc185808b0ed2 0x17fc40983f314a6) (w 0x20bc41685352216 0x2202045c6851f46 0x353c0478ea9023a 0x36a424e90ab02b2)) (q (w 0x244443b8a6f1262 0x269c4d989a912f6 0x1254360871f103e 0x15ec2ff80d70406) (w 0x3974359430b9002 0x269c572864312a2 0x28d430f8bcf0e4a 0x5141858a4f0cd6))) (q (q (w 0x29142b480d70b2a 0x34cc43f80868617 0x204c425866d0d12 0x139438e84448a7f) (w 0x25444d58e39103e 0xdec24e890b121e 0x34cc08981dd13de 0x80c24a884b0cda)) (q (w 0x20042bd85ff01ae 0x14fc64889f90f26 0x20041858a530f26 0x14d40458a450af6) (w 0x2084417882d2216 0x80c09487e50fd2 0x6f42ff889b01ae 0x15cc5e4408b968e)))))))))) (q (q (q (q (q (q (w 0x6f61d789368253 0x2d1c04587d51699 0xc2e560881e83bb 0x21a222c7d31091) (w 0xa846ed453f9dd2 0x1c0a2c9cd7305b2 0x25444bd85c91a8a 0x19b43c087d30fb6)) (q (w 0x1f543e98849108e 0x140c16690769043 0x2bdc40f801310b6 0x29bc4d3815507fa) (w 0xecc1d8887711ee 0x25644a989510412 0x12542e48d331b76 0x21fe08f857b0bfe))) (q (q (w 0x286244dcd75140d 0x29143ea87d3224a 0x774045889f9136 0x242e0ee8a449153) (w 0x22a44858fe51431 0x226c04548a9892a 0x1b0441089a6921b 0x1c7c40f88a90af6)) (q (w 0x2434400808b0bfe 0x1e4c42348219216 0x24363e987d50f27 0x294a49bc9511d2d) (w 0x20860458821121a 0x2c1c4ed86431541 0x34cc4a981f70406 0x44c4968d350b92)))) (q (q (q (w 0x19b43c782e50a6a 0x3b8442488471ebe 0x1f4c3ed8493028a 0x3741ce85ff03ba) (w 0x16543fc890b0af6 0x15d404088210796 0x22c3ea88a905d2 0x1a52045c8551496)) (q (w 0x18e434a41dd8c6e 0x18e64298a5685cb 0x2dac4d4408b8116 0x17fc39584b9103e) (w 0x47c56647f9873a 0x22a63428d789043 0x1654421844b2221 0x22c45483bb0896))) (q (q (w 0x261c0db8c289087 0x21fc33688a99022 0x112c2ca8145018a 0x22c4088a450ff6) (w 0xfbc6fb8f069217 0xeec225890b121b 0x242e04588131432 0x6fc84689670a69)) (q (w 0x195c486819b0896 0x112c421890b0cbe 0x3c3232fc3bb0116 0x2d342208f65048e) (w 0x165408080ef0016 0x40604583bb0896 0x314c4278685187d 0x265c5af8f6513b2))))) (q (q (q (q (w 0x112c24983eb0856 0x16540a281010776 0x6fc45441018116 0x4234336823f088e) (w 0xfac1f480c510fe 0x204c522842b1432 0x51408087fb1022 0x22c22585950926)) (q (w 0x2a080c3bb0336 0x4045a489d51c0e 0xeec045844b0cbe 0x227a080ca07168e) (w 0x11020dfc1010ad6 0x1a143e987db1de2 0x2d7c6fb8bc70282 0x5140df8415216a))) (q (q (w 0x4043e9808b0896 0x5042e28034848f 0x105485a8f4f16be 0xc9c70381bf07e6) (w 0x214c2ca8145048e 0x1f6c0cd808b0896 0xdaa01ac6970202 0x293c522837b1002)) (q (w 0x11a4222868513de 0x214c0a281bf07e6 0x1f6c2ff808b0896 0x1a5c08087f50fa6) (w 0x313c6d541bf806a 0x2d2424981451b1e 0x91e045844b1c0e 0x1a141b5c7931d01)))) (q (q (q (w 0x22c2258b49028a 0xd40df82471092 0x281c5a381010fa6 0x126c4109114806b) (w 0x286406e85ff092a 0xe4a080c0350116 0x33a4531853500d6 0x339c65a89451eca)) (q (w 0x404422581010782 0x2d1c04580350926 0x91e2b5892c837f 0x4041e090b50886) (w 0x6fc216808b0896 0xd41e58493028a 0x4067ce86f6806b 0x15b4522811f1acd))) (q (q (w 0xebc40185ff092a 0x6fe01a8a211432 0xe4e40f8a871815 0x366a0dfc1bf168d) (w 0x111632586450b3a 0x321429a8681152d 0x8941cd85751a22 0x6fc5a382e90102)) (q (w 0x112c01a8dd3209a 0x2d341b540358116 0x29120dfcdf91026 0x294a174c11f221e) (w 0x333c5178a35179e 0x26c42d086430dfe 0x227445187cf14de 0x125417490ab11da)))))) (q (q (q (q (w 0x200c4ed80d70bfe 0xba65a380351432 0x51420a82472169 0x2d1a123ca071156) (w 0x27e41748247037e 0x51450389db08ba 0x124c01a900d0896 0x11444ed41bf8116)) (q (w 0x22c01a81bf1442 0x2d1c5e08c98806b 0x276c417882d0a6a 0x20c48268a2108a2) (w 0xd631c808b006a 0x9b2045d05914e1 0x99c74141bf846e 0xba6719896e848f))) (q (q (w 0x79e339817b03cd 0x31ba1b5c27305ed 0x40d487644478a8e 0x125606a8a7088d3) (w 0x1d1413f84d11951 0x15ae4718a708937 0xf0485a846d2035 0xf1442b456d9062)) (q (w 0x191632c8f568b3b 0x28f2325c7770f79 0x3dd43c54659806a 0x1ffc1858c088cbf) (w 0x76480e46ff8bde 0x208613082da8f27 0x210e1dc84130811 0x200427387250e09)))) (q (q (q (w 0xa0c3a082fe909f 0x21fe0f5814090af 0x3d0a44fcf3b1725 0x1b92454c3b9082a) (w 0x11f46c848ab97ce 0x23b61518eb891c7 0x27d2485cf4102e5 0x11145ef490d8772)) (q (w 0x26a406880e51606 0x17d4395881f10da 0x421a2fac39d0972 0x181c5d149458e82) (w 0x30d24b3c72b12a7 0x207a4cbc7f701e6 0x14cc3bf49d58bde 0x23245d4477f8a5e))) (q (q (w 0x173441f8e3293b3 0x28be407901693eb 0x207a531c607194d 0xc7c2204a6b8c0a) (w 0x2a2606b85ec863f 0x2d4254bc03f1809 0x10fa550c3b9082a 0x2b062368e950622)) (w 0xea41338453079d 0x1f543ed8b5c959b 0x159f 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,222653386473476),(13,257522057164194992526507319301),(18,71334740861516989435388037),(26,5704785945),(32,54503702640835042062978554688285376516),(33,21762361988639290457923588),(35,65289853400915678338359429),(63,222654191878160),(69,217903743264660562530653118484),(75,1062181872851422762905601449992),(78,756693258285949060),(88,841834894010688850359902347284),(90,130869245464505973024653331),(111,14648101936199520034845),(116,89070979195029),(128,73752924623211514339631268),(134,954862087519273109),(136,11363649245956488470569),(138,17946403570428333224464582416668008473),(146,16321753078515690612342788),(148,1062960024790573201),(149,55616491376532992417751176),(167,148568824826174063128862687240),(178,109961968525449),(201,986391133604241540),(222,31133566412665653314379817),(223,30224768984009643862933508),(238,1144036915261628574),(243,8701393906630612214259998047576086),(259,69218973125745250625945748),(262,84628386370172851560062996),(263,29016581061176261829951504),(284,10847144907794861588519),(285,130869835760325128897200163),(288,619044377066945490596765434006),(289,75566940623001156505100451),(291,11363649245956488470573),(310,30224768984008544149979140),(311,1040434329870999715),(318,4706063786954326470570747131904133),(328,1026919682631073957),(329,1026915284316102803),(330,4706083584322330994628697533776004),(331,1126003273486491802),(370,1144052309028421790),(371,65288230010875998232559764),(372,883922437347187605057835679766),(389,197370256883800),(399,9224430486133851701411),(409,777463219122592087540249108499),(412,257522056795314166893839196185),(414,619031984027763429908021485701),(415,3800421132487614603289),(433,130870278536229392593797158),(436,131403519107230),(437,70126146975193350909771939),(450,56826413392396192471875724),(453,70125077104573321095487640),(457,292185284589678529463749853209),(462,974901),(499,846777897163456660),(504,69823915520289693616095378),(510,1396149973036613654),(514,255046175757377596626382954532),(515,7121285486199130292377),(519,8523265057399088947353),(540,94905178111042243969409047),(543,103366643761306),(546,59152755433120743936193198454640623620),(547,1044956624216236208),(550,105565599014965),(551,102258943959085),(560,14610109570293113913372),(564,604185469892033728732838142157),(569,106115556016156),(586,11363464595622852796441),(589,1031441426146500777),(615,1040432130579177622),(621,1044961021390069893),(625,1026937276964839561),(636,32644834507274264206811172),(647,73752592523266994701131924),(651,604185167217784900915444359316),(662,222658218901580),(669,12544182333624451440660),(671,1148555360443023504),(673,126941195970631135958433804),(680,116561655931021),(693,217895582830901704302031716372),(694,631414104466804369375133671576),(706,27204004159657835187290116),(712,75566940623001157109194899),(713,402911604487639949898563575517626958413828),(716,107598235323379625314517013),(717,2089338279965793412653543290380324),(718,1108003718182658195),(722,12544231877068844466196),(725,8560320693827207323812),(733,990910679573102740),(737,10330559516384881221640),(739,124824837894019089818902553),(746,999917878962077846),(749,1044961020786090153),(752,12544222867120810532893),(756,7261949420227588158694346490978342),(758,84628386433217747979804692),(762,3726679198787327926308),(790,126941712488478997090025498),(796,2080833),(802,66196547783655892404306060),(805,1044961021591658672),(809,3911142140323983622172),(812,14227611673),(815,4649079464410648657936),(818,123160135106716),(821,1099004218328064201),(823,103367511445551387431854150),(824,12618144956902162472982),(828,14610253704175035269150),(844,93393098625440303915671572),(875,126459139874987),(889,8523427196332261351593),(892,1062977070777794724),(895,3837386693624382169126),(900,905319193217540233),(906,1071984270166769830),(908,1396149973036736534),(933,13134581738870691110980),(934,124826092412250233525387314),(937,126941712560545388294848554),(945,8523220020303370723478),(946,75868766168444007664091299),(959,130307430506668),(969,10330573032681254363144),(993,17113669727),(1000,12581228962302216781874),(1020,3726625148993857298457),(1038,10921269720586299711496),(1040,89464348029142593159110664),(1042,841837614647162787488694763540),(1057,1107991623487627430),(1061,17114710238),(1062,3088727),(1063,13208332681419566948390),(1067,8449437547608025669768),(1068,4605269960899894192796785007406351595700633604),(1069,216056316706820),(1070,27202085455049552476389380),(1071,218255339962372),(1072,220454363217924),(1073,604172774547398091968487817364),(1074,126033025614159698469126149),(1075,224852409729028),(1076,224853215133712),(1077,217706389553168),(1078,31435797948646748888268820),(1079,3449141),(1080,3481897),(1081,3514653),(1082,3542139695506580029456),(1083,3547417),(1086,968375087236792473),(1087,963858841145106578),(1088,215507366297616),(1089,15237393441090730926099),(1090,25993897577256564964868112),(1091,318055458698229378802318810305425890917779585531789316),(1092,3173164278886963593232),(1093,124825206662251983023669283),(1094,126034501605920164077404172),(1095,128452353245149422426816524),(1096,14499546213186808733714),(1099,3252503),(1100,126455314186407),(1101,16442490932),(1103,8523427203479959412882),(1105,3514649),(1106,84628386370166254490329113),(1108,9002835366219214913669),(1109,10957852425724612870180),(1110,3547421),(1111,130568489947322884614144026),(1112,25692736069540179337207812),(1113,124826092304153396034289690),(1114,126035018195834416413818922),(1115,130568490019389275818967082),(1116,881506399244266231986502672420),(1118,3252519),(1121,75566940623001156840734867),(1122,2531625),(1124,3547433),(1125,3186987),(1126,14610298713230186733602),(1129,3481901),(1130,3547437),(1131,1022575348745992497062811754541),(1134,14905257468874591666192),(1135,3350833),(1137,11437445232199628939305),(1138,228706338275416),(1141,113944653095951862753304596),(1142,292185285143085351425903239204),(1144,3449143),(1147,3547447),(1148,3383611),(1149,3416379),(1151,3547451),(1152,886400735498763035597200678959),(1155,38083524784860919274651664),(1156,950371684984594581),(1157,534854781291855219797137703048),(1158,968374537346687123),(1160,3547457),(1161,3187055),(1163,3219781),(1166,3252551),(1169,3088713),(1170,3514697),(1172,12953460894),(1173,216061149134924),(1174,117658147291287),(1175,89464347790447414392070149),(1176,126035018231859363464044579),(1177,224307486343244),(1178,3481959),(1179,124828933210828237672472661),(1180,3318111),(1181,1044961021390299300),(1184,29017208385583305726230532),(1185,12617996332616766644249),(1186,1031438675689709737),(1188,292185284737256998297772924948),(1190,3514709),(1192,3383639),(1193,31434764804860238193000473),(1195,15906586797),(1197,8043627187986475761804),(1198,990909029164671124),(1199,1130522268021661844),(1200,9002880406064719110292),(1203,30528070440149266311970841),(1204,846779545692659869),(1205,3514721),(1206,7121285481251126616208),(1208,1099008066954502308),(1209,3449189),(1210,2190757759251544686370865824809028),(1213,3383655),(1215,959369535638675603),(1217,8707894651364685938852),(1218,108203214755541697383677987),(1219,135802304028826),(1220,7121285482900595490973),(1224,1071982619355881673),(1227,7859155248048000762003),(1230,120409141239955),(1231,2474709017822220544144454808125460),(1232,9003078578194030895252),(1233,7969952822574183719069),(1234,218256615301124),(1237,3449209),(1238,8449478081654275063981),(1242,986394433817075869),(1243,7933059316282608001171),(1244,8449599696438547857609),(1245,3383679),(1246,7416383839136856023180),(1253,117661167190105),(1255,117110136389781),(1257,73752998414692509659340981),(1258,1693418338057379913),(1260,130870020457456594485321764),(1262,1071984266475348105),(1264,6715371477258046119973),(1265,833265447134036008),(1270,126457260343401),(1272,122606016749714),(1273,97318120980524),(1274,562203297226368351743966718439428549238806),(1275,131403183644839),(1277,574473397570472579474476269700),(1285,102266795630643),(1289,62871558972274656884695180),(1291,8560226109437932511365),(1293,73753182900152591858458770),(1294,7896044164967907401751),(1299,1265576372383326249),(1300,4381527900321481439729077982666900),(1302,116561655046169),(1303,1148545463832297638),(1305,11363464595622852927529),(1308,604185469892033728732838142116),(1309,1071986469257224337),(1311,130857723297937),(1312,7379152539778986352665),(1313,15436791927),(1316,11363577191111095255069),(1318,73752924452054386326274181),(1320,345764772171009431550445834850400467492900),(1322,1040434330542137494),(1324,102816350879876),(1325,117657945514073),(1326,846844682090604492249562013718),(1327,886458763938104537795170590761),(1328,8523224525002375504008),(1329,1693418337855938585),(1330,17114816716),(1331,3416373),(1332,3088693),(1333,1693418338057461785),(1334,3911115109376611991556),(1335,3416405),(1336,1387141674270367764),(1337,3481957),(1338,1607818055877279780),(1339,37178453918299658996064292),(1340,1697253593662491852804),(1341,47189459978138878384724701075998933008),(1342,8707894628271988703377),(1343,3383607),(1344,2941285),(1345,75566940623001157109244051),(1346,869298094323663017),(1347,3088695),(1348,84628386433234242399084569),(1349,584378428857531167428916412589),(1350,886400735498763035597200875593),(1351,1099005318040756393),(1352,1044961022799421613),(1353,12544673261168609632338),(1354,169882466189400),(1355,1785032802502925496586122297548820),(1356,900812295524974729),(1357,126456052408487),(1358,11363649245956354228269),(1359,11363464594523139973161),(1360,9003042532902391062676),(1361,70125409069397757016703121),(1362,886458763938104537794700689430),(1363,21762362033678585266511876),(1364,6004197429661833059733218861064230),(1365,15237560108916392214578),(1366,9003002018649833939091),(1367,2793781),(1368,2793753),(1369,125357748199465),(1370,9076798002144061595846),(1371,3547445),(1372,8191345281055680061594),(1373,886400735498763035597200613417),(1374,9076798002144061595798),(1375,100065961246871),(1376,7121285480700766822554),(1377,9076870067985375895718),(1378,959370087072440467),(1379,9076770979996407218326),(1380,8523224525001905651848),(1381,3911115109377417396240),(1382,1387164214527172653),(1383,1103485275349573805),(1384,2548009),(1385,604184865318240770250125680773),(1386,1071984268623225001),(1387,16443154516),(1388,64382716314358482300223624),(1389,1071986469257093289),(1390,12544222866020157857812),(1391,69219378967641615043338372),(1392,1603338098971279396),(1393,13134568225872584286281),(1394,468424944620576788),(1395,13909241395078958186516),(1396,69218419556783805007446152),(1397,187474652233816),(1398,9002880406064584663187),(1399,9002857885867424555155),(1400,534855083523274103454310801556),(1401,9408839395470833500310),(1402,12544177830023884120084),(1403,1531271707766587412),(1404,9003002020299303198868),(1405,1031427681110368419),(1406,102258675392541),(1407,9002857885867424686243),(1408,35667149038294789903327252),(1409,3416421),(1410,106114751733918),(1411,126033911292098154500366356),(1412,8560158545546373832840),(1413,828762948092846230),(1414,101167352037526),(1415,869295345141883030),(1416,1396149973036736550),(1417,1071986469189820585),(1418,968380035307593881),(1419,1387138925356941332),(1420,1697886199932551188),(1421,9076626847213192241302),(1422,8560320698775009566884),(1423,12550824068),(1424,6936818046012461629590),(1425,9002984002600916123795),(1426,8523368657784919367830),(1427,77076917049169904617586839),(1428,3088681),(1429,69823915515782244624121992),(1430,1148519072331612310),(1431,8560118012050081652872),(1432,73751411787513495148585108),(1433,9003074085041173471428),(1434,1031425481348817032),(1435,98967589756989),(1436,8707705475438841536675),(1437,1107988325019869334),(1438,6789226070776260771984),(1439,8560118009301034098824),(1440,13135104154777997049892),(1441,9224218816401005355167),(1442,16845856894),(1444,102815948365981),(1445,9408947485160492425366),(1447,1531341526754951188),(1449,1062977070777671843),(1451,968375087236792470),(1452,8707908163813708046537),(1453,8560158546095726952584),(1456,75566940582470409327886514),(1457,1396185707433091094),(1458,1148545462288375977),(1459,94905362591999278646181930),(1460,12544182333623511703572),(1462,99135754527523827993837585),(1463,103367511432038939215175702),(1464,4949472509238775234879745149796489),(1466,1603340847884836900),(1467,1387144423317872676),(1468,8523364151435908800665),(1469,73752592536779443454714057),(1470,8781690636508180324518),(1471,8560248627436069265541),(1472,8449581680390569140357),(1473,8707921674611717644457),(1474,1099007517265797316),(1475,11879653534),(1477,824254399589310608),(1478,1108014716520554694),(1479,604183655912936430039030988937),(1480,8560320698775009304709),(1481,1040457422299799716),(1482,73752924596188818204934349),(1483,99139628415845147576139784),(1484,9002880405515030405284),(1485,8449478083303542390937),(1486,869291496448458905),(1487,106114214731921),(1488,11363577188362316185625),(1489,3837319117087701352484),(1490,89464311009554755215458312),(1491,981870491076845714),(1492,89464311135655545251635236),(1493,8191327264458147430550),(1494,1693410641006108727),(1495,11437445230550093021225),(1496,1040457422434017446),(1497,1769961386357833749),(1498,1387141124380270633),(1499,73753035317191153861034117),(1500,119859250946199),(1501,128655344099495),(1503,11437512782895236112425),(1505,108206203411816663474823266),(1506,85766001090613),(1507,1107986675685204131),(1508,1062963874759049385),(1509,455615133428830169469295992983),(1510,1693418337990279241),(1511,206715098931273),(1514,9261328500421825994916),(1515,84628054328766330044620820),(1516,84627943648301887787311124),(1517,129756332163183),(1518,89464348038147043567673352),(1520,106393699810843989130215456),(1521,7221379649562506678158901750562836),(1522,102762421346442267177754644),(1524,10957762314144546209800),(1525,206715166064695),(1526,968375087236694163),(1527,8449455562006669402260),(1528,8449478083853298319529),(1529,1040432681274720425),(1530,226507315019864),(1531,170981977817176),(1532,109961364119641),(1533,1004422576154566802),(1534,1148520721598955670),(1535,35667148997748648355184660),(1536,7859159753297432559769),(1537,13208400242012121243718),(1539,106114751766686),(1540,13208332683068834390054),(1541,11437373172956055093273),(1542,70126220762173494709846185),(1543,126033911292098154030465044),(1544,11363649243207575085076),(1545,16624427273292065200537604),(1546,12544339963460102823956),(1547,3800475185030400983044),(1548,1130504673822130342),(1549,9002984002600916377748),(1550,65289853454972069885542548),(1551,534854479687616651637969551493),(1552,1058449279075934362),(1553,10330847766002486419464),(1554,7932901677101242024083),(1555,812120101421584147896101838865),(1557,9113790571682373214404),(1558,11437512780696078565398),(1559,1387144423317872660),(1560,217895582757101217208311382024),(1561,32644797613767974040444964),(1562,9002853380617992962196),(1563,1067482319874031792),(1564,871539107576417617645687537693),(1565,869294245496037524),(1566,227807566732857313112256561172),(1568,84628054247692739853574152),(1569,70125113957525223174881433),(1570,84628054391824420939399176),(1571,103367511454560235954036806),(1572,213857293451268),(1573,66497856833785376866992273),(1574,134705677983913),(1576,56826413396899792099238028),(1577,131403183644834),(1578,75566866754954021060403378),(1579,106115221495968),(1580,140203236565190),(1581,31435465907253421579608084),(1582,10921089511176035156004),(1583,10921215660898096848934),(1584,103367511405016791560798230),(1585,2548021),(1586,1026913077574344741),(1587,56496895874739940316337276238619648082),(1588,8560284664479895593158),(1589,9076793500193768792262),(1590,131407546130650),(1591,1044956624216260784),(1592,9076626847213796319401),(1593,55617339931263982684496008),(1594,9076622340864785719440),(1595,73753035317191151377784965),(1596,13208364209366676987945),(1597,9076798002144061104275),(1598,9113754549483296104617),(1599,100059920719931),(1600,3726638652645578285097),(1601,7121289985950198530201),(1603,995415378645057565),(1604,106115489988641),(1606,1148544912532775088),(1607,106115422855328),(1608,130855642439825),(1609,14362787959),(1610,995415926790119602),(1611,11437445230550093045801),(1613,1148524020402225309),(1614,50477006868934906477879332),(1615,130855843790957),(1616,38387305910397901178519568),(1617,71031328720402176263028882),(1618,1126035709146652842),(1620,1044961020786090148),(1621,130856716443824),(1622,17114775787),(1623,8043699253827991871635),(1624,1058449279075934381),(1625,1058448728716058781),(1627,65289410679062857581273236),(1628,8191327264457341984921),(1629,1148547661311639727),(1630,106114550341785),(1631,8154384221869138354346),(1632,7932928714643804110992),(1633,12544673229832528240722),(1634,8080475629690918437011),(1635,66195256380948201331654803),(1636,1067482316921069746),(1637,9224218816401005453475),(1638,11879686302),(1640,1693418336983523369),(1641,8707894651364685750405),(1642,8449410519962276364451),(1643,13909331477518141128740),(1644,89464348038150891455676424),(1645,8781690607368437842089),(1646,1112518865702125732),(1647,1148548761762881719),(1648,18740564061042715864014870),(1649,8781695141208057897161),(1650,108203214782563847118823462),(1651,9224218816401341014189),(1653,7121289984300931088537),(1654,51511966255614090670908775577913057330),(1657,15301681193),(1658,117659959255191),(1659,1148521271623131283),(1660,1396185707433091110),(1661,89464237222574612355031048),(1662,604184865318429938479321612420),(1663,3763523139640452431888),(1664,89464347821972611783745544),(1665,402911603513980299844104984482434380791812),(1666,102762089264516543759417349),(1667,314463368523481624088825462792),(1668,16624242828369326241873924),(1669,146090526637718666236546646020),(1670,126033652970105136648265733),(1671,1062977069368483985),(1673,99517815996548),(1674,9002857885867424719011),(1675,11363577188362316300313),(1676,94904624722236330264117290),(1677,12544200349672429494291),(1678,742796666782169733297973993489),(1679,89464347758918368374235141),(1680,124825391170226766032961571),(1681,46524764840704485379734106967715774468),(1682,84628386437713650757304337),(1683,25691703047370651400871958),(1684,7221379648655332684584615657373716),(1685,13208332683067693391913),(1686,3763460089245669244944),(1687,1837526928593756245),(1688,73753035317191153861173381),(1690,963857191877664917),(1691,10330856773201271357448),(1692,4828446213876116401538299106672057831812964360),(1693,107598382910851810972770345),(1694,8043699253277296402579),(1695,13134568225872584024105),(1696,31133566412661804620914708),(1697,7221379648655221950059385349939220),(1699,3969935580539473968679928356883916310154911780),(1700,12544222869320035377172),(1701,7822230224806176006290),(1702,6936804533563640979589),(1703,7971828803990444490275611287429138),(1704,562205623273948927328412147479558953918485),(1705,1022641234502095135462077472788),(1706,7099685189522523655457626275430420),(1707,89464347903035205851840537),(1708,10920940892388331929605),(1709,103368729025234195102474310),(1710,9002880403315805757604),(1711,13134568226422339739683),(1712,1765480877145907216),(1713,100067638698036),(1714,11363577188362718978073),(1716,1540282755446382614),(1717,84628054184644544429195281),(1718,89464347776934416151093256),(1719,11437512782895235981337),(1720,94905178124558541550706714),(1721,10920940892388331905032),(1723,9003074083389556687011),(1726,1783461189653897241),(1727,6287839149721668752245907385352196),(1728,89464347821974261319671843),(1729,8052849504587070771455789512204306),(1730,17114718310),(1731,869298094457921696),(1732,767592648272532594379320647705),(1733,12148170884),(1734,12913288357932669026327),(1737,1032473428561955796012945842181),(1738,1071984270166646947),(1739,1071983718397567139),(1740,71946574860353840919886549875855400968),(1741,7220795340956863731536012347850756),(1742,140204243247326),(1743,59489889687644719326815724927050891286),(1744,13134568228071808999492),(1745,106115489857585),(1746,84628054148616846921859080),(1747,10920972448372451778596),(1748,126035018231857714397929491),(1750,1062978718635786415),(1751,13134563722822712401961),(1752,127008962420909),(1753,1783460091014864912),(1754,703177749821822150881258446868),(1755,12544200349122673451028),(1756,8523368657784315240595),(1757,28412966877252667945926681),(1758,4949383369092322121448492765479060),(1759,1044961019779457187),(1760,7221379650771543236788617971671108),(1761,1044961020786155693),(1762,609136625549358428175966994597),(1763,869295895300382880),(1764,1115653860228999157785186401443844),(1765,51513588684945883987831368965108867097),(1766,106114483224733),(1767,1022435876964696212),(1768,140203504656567),(1770,70126147119328882098208916),(1771,3837314614587719729177),(1772,216057726263300),(1774,12282388612),(1775,1058448727910678691),(1776,3911101602428839280644),(1777,8523265057399155925136),(1778,1387141124380139545),(1779,84628054184646193965113349),(1780,4949472510447811757483962417119432),(1781,604183656060523895077528502472),(1782,2941239),(1783,819743653069250706),(1784,487303957775044286251988678992109318160400),(1785,59155027327946957275563899344960913417),(1786,128654404575399),(1788,1126003273486409891),(1789,8560284665579138719889),(1790,11363649242107861958661),(1791,8707854107422362206348),(1792,3173164278886158188548),(1793,7261360160768445546277880891457540),(1794,3837359664329901973529),(1796,51509978373941032304083220645420351492),(1797,619035913221144618189733478546),(1798,2393581855892155243920844168437796),(1799,73752334255334215747051668),(1800,8449478083853298245780),(1801,9003002018649834152084),(1802,9076838541686392299686),(1803,2048741269480400219812491260272662),(1804,84628386437707053687554068),(1805,1107986125795172515),(1806,113944837495814414101848084),(1807,25691961333322227715874838),(1808,2793783),(1809,2810165),(1810,2810197),(1811,292182262422707962826025648148),(1812,2393542227302386202213211216969736),(1813,604186074354943536047022768328),(1814,113945612425733335698653254),(1815,9002970490153102155909),(1816,604179726793211598816805068946),(1817,1022571721747150195846537592854),(1818,7261870228035007897929715076751401),(1819,9003002018649968648388),(1820,103367511432038939215175750),(1821,89464347812967062064930824),(1822,609131789255712101706524459157),(1823,9002984002601856040981),(1824,127005875265686),(1825,65289853454972069885542553),(1826,9003002018649834405909),(1827,10256632915856673923093),(1828,8560118005452541960325),(1829,8412670100868289601561),(1830,6247130726749393099696240817471492),(1831,66498890031626628634001540),(1832,31133566489239492302782484),(1833,31133566426172603503026198),(1834,9113790569483148492948),(1835,1031449121452834983),(1836,118788399289918011486683140),(1837,14646867932857311076356),(1839,973105498932691701747524222984),(1840,70125372288515545213771921),(1842,16624611794784794387357705),(1843,31435871731112846156939289),(1844,4605438757239141006403171110384577788753887270),(1845,128657693253660),(1846,604184865318429938479321850029),(1847,4990007617582793537179848369430674),(1848,421996660355358394052522362193109764456468),(1849,16624242828372074685399044),(1850,14462814860124271362078),(1851,846786653983331405525145952278),(1852,2924825),(1853,15975276702193544249352),(1854,26297272793356932942602248),(1855,11363464594523139924003),(1857,1387141674270367780),(1858,196270745256024),(1859,113945612425733335698423846),(1860,3837337146331765121049),(1861,35667296643782474791059492),(1862,3984960646214125461545),(1863,30528771542542449228791813),(1864,9408668240540568117401),(1865,69823915659915026832359586),(1866,106114550341789),(1868,1108014716520554662),(1869,8560158544446459527332),(1870,129208120172745),(1871,107598382910851808959569961),(1872,12544240881519320178708),(1873,31435797948630255207292957),(1874,881506399096678750456002289700),(1875,56826413320329801267052684),(1876,108203214755541699262816303),(1877,7969822189595405746312),(1878,65288746528717261757423752),(1880,3984965149813752881188),(1881,25390246441303525124358148),(1882,3837377677628094578708),(1883,163285396422744),(1884,35667148997742050480013348),(1885,968391031162069145),(1886,7221379650771543236786418746949652),(1887,11363649242107258019859),(1888,4949358608175768619530508869763220),(1889,3837337146331765317661),(1890,3837319117087835594788),(1891,777463219196379063835288641562),(1892,16845996219),(1893,66498483964537087903080581),(1894,1112484776747786402),(1895,1031417234474549380),(1896,125905424130194),(1897,105557210341405),(1898,954846687443263509),(1899,103916399665196),(1900,7969822190145161576581),(1901,4381495706021261492624337459609732),(1902,1108014716453175462),(1903,140204243140827),(1905,7416419880579332604062),(1906,70125113957525223174865049),(1907,9076626847213527654544),(1909,71032841529075849917472932),(1910,1031445275377049801),(1911,959372835784401053),(1913,70126146975193350909526149),(1914,8449514110450958409861),(1915,14646953510047129419780),(1916,98967589724219),(1917,1040432131384688809),(1918,8449545644995675234437),(1919,9003002016999425630355),(1920,70124486732196270763475077),(1921,1071986467646316702),(1922,604183655912936430039030988932),(1923,99517145063570),(1924,7859263336088862007444),(1925,73753035317191151377883269),(1927,140204243271867),(1928,954875284611965077),(1929,32040260867454665727688722),(1930,812120101421584147895967424520),(1932,102762421346442267177754649),(1933,604184865318240770800217137285),(1934,4381456082568430915963916080717860),(1935,999917878962077875),(1936,8707894644217054699668),(1937,9076640358562769789097),(1938,574464631308560197744541761668),(1939,6789226075724600008856),(1940,1107988325019869350),(1941,102762421305909871135760404),(1942,70125113998062017867710609),(1943,1040457421293019305),(1944,3394597273063037247507),(1945,619035913221144618189733421202),(1946,107598235323386771469148165),(1947,8449455557607280443525),(1948,8449581680390569533588),(1949,125906229436562),(1950,8670816494189718904986),(1951,900812295256481924),(1953,73751264213560905203613829),(1954,69823841719803699407298706),(1955,74659729681894429093560452),(1956,71335183677956398759051412),(1957,9002839869819446394901),(1960,1067482316853887130),(1961,29319661241962540181110813),(1962,129208119943341),(1964,2924855),(1965,9076667379610442473622),(1966,130307497607372),(1967,15906676954),(1968,1787958191875989522),(1969,8633995064186697564317),(1970,986391685037965469),(1971,10847144907794660253733),(1972,8781713130314444120229),(1973,1099007517265797284),(1974,113944653095951862283403284),(1975,140204243181790),(1976,9224430486133851701423),(1977,1058449279075893423),(1979,84628054184646193696653329),(1980,84628386437713650757320721),(1981,73752924452054386326397076),(1982,881516070650823149021578207252),(1983,107606942218116409842016276),(1984,1391671665398423588),(1987,130857454641328),(1988,140204242854063),(1989,8449599694786998206597),(1990,140204242788527),(1992,12544200349672429264915),(1993,102762089264516544363667481),(1994,762603709034301523601597472788),(1995,71335072952453208495915140),(1996,9002857887516893552788),(1998,130307497607341),(1999,11437373172956055117849),(2000,1396170314471628838),(2002,463926292661215268),(2003,1572991),(2004,10330573032681254363156),(2005,32644797613770723155132457),(2006,7221003337553885376090680167538786),(2007,1697890048424574996),(2008,11437512780695071825939),(2009,1031430429688012966),(2010,69218973125745250625945753),(2011,93696104699460626340290579),(2012,89464348029142592689324040),(2013,15385071002865149583433),(2014,4353918045686252249124),(2016,1067481769849749549),(2017,9076798001594171441305),(2018,11437445230550092947478),(2019,1031427131153162388),(2020,968375087236792486),(2021,9002857885317668741268),(2022,11363464594522804396052),(2023,74355727132375418844422291),(2024,9002835366218879410324),(2025,100067035119783),(2026,124825317342716425280978979),(2027,117112149655684),(2028,1031441426817654949),(2029,11437512784544772055078),(2030,73752334178765874249744537),(2031,51509978297187238379037696593942937604),(2032,10921089541962830520358),(2033,846786653983331405525146026057),(2035,1842001386934575125),(2036,11363442076524667445268),(2037,1026932878649893029),(2039,128657692196892),(2040,8449599696438547783828),(2041,129205166456876),(2042,15906676780),(2043,121510733455388),(2044,257522661737762757282076401705),(2045,1107988325019869207),(2046,16322195845417702990692356),(2047,8560320691627646886052),(2048,74357940935343790536409266),(2049,70125667490469417988964485),(2050,8560230603689764896913),(2051,9003002018649834406021),(2052,103367511405016790553763859),(2053,1026932878649893001),(2055,75566940623002805772632227),(2056,105564659490869),(2057,140204578652364),(2058,12214788199),(2060,819750800968704165),(2063,1765480330611736622),(2064,544750443698973227946163257492),(2065,11400511223751936237593),(2066,1148555360443490448),(2067,1387210944174006292),(2068,1572961),(2069,11363649248705535975465),(2070,32946327961800136819097604),(2071,13909313461468149473316),(2072,11363487112520941248532),(2073,127005942538403),(2074,1053968221517553861),(2075,8449581680390435315910),(2076,117661972979867),(2077,103370942634526338850676806),(2078,69218973125754597615673497),(2079,959355791340642450),(2080,7969817698090406273160),(2081,113945095817803035383988232),(2082,11363649245956354187284),(2083,604183655912936430039031128212),(2084,13134545706773861965860),(2085,107598235323386772274356229),(2087,59155595175988692269867840611656941636),(2088,125357748953229),(2089,75869098223371226216620180),(2090,11363577188362450542621),(2091,14462634679850527547410),(2093,11437553339481406758953),(2094,534852968530387177594783252633),(2095,13134581738870489555012),(2097,8191327264457341788313),(2098,9002839869818506780819),(2099,9003033526252892094612),(2100,215511124738119),(2101,22064925534484117701410825),(2102,574473397201542202150675054745),(2103,9002853380617992831013),(2104,604183958144391325998468341908),(2105,69823915664425224804671636),(2106,8449455563656138006661),(2109,126038670552069171094781972),(2110,8458014897930527936529354805551140),(2111,1126003273486475434),(2112,9002857885317668872340),(2114,10920801280799883427865),(2116,1130537662258159803),(2117,101716972716072),(2118,99516675170332),(2119,102762089264516541343498245),(2120,103915996004396),(2121,1531274456680013844),(2122,13134568225872583958569),(2123,12618036868861838139465),(2124,102762421305909871135793181),(2125,65289927187891973579284616),(2126,7416415375880193605790),(2127,89464347903039054343880729),(2128,9002853380617992831109),(2129,11363577188362450542617),(2130,1067479570826682530),(2131,5679683810836719810398215905419272),(2134,118788399289921860918231044),(2136,1387141674135879699),(2137,1387155418501259283),(2138,1148520721666203798),(2139,9408663734191557648528),(2140,604184865318429938479321612437),(2141,40546159957512831434937174097583816868),(2142,9002853380617993003156),(2143,26297272793356932942659609),(2144,100615448084504),(2145,125357748199527),(2146,73752924434039987816833157),(2147,4949472509238775234862699766775945),(2148,8154420250116200046739),(2149,41543162098846422859991187079067631779),(2150,31133566376635756515336233),(2151,108312969625746),(2152,8449599696438547390597),(2153,828762948495499414),(2154,7416419872882348507272),(2155,69218973125754595669475481),(2156,812120101569158100485777981445),(2157,73752592536779443454361757),(2158,73752592536779443454517410),(2159,68916889258320926084333709),(2160,99516876472364),(2162,15200513451097743081492),(2163,66498779238544706290942085),(2164,9261319493223376789691),(2165,74357940935341590908985522),(2167,89464348038143194538729480),(2168,217895582757038166813796671496),(2169,11437373172956323569689),(2170,84628054391811776958373896),(2171,8449581680389965389993),(2173,6287839162113416680235834298990596),(2174,118209782390937),(2175,1071971074013790377),(2176,98960409075741),(2177,11363464594522804224005),(2178,11363577188362316259333),(2179,13422501973),(2180,66498963701488990584733843),(2181,17114816570),(2182,94905362591999278646140963),(2185,140204511518816),(2187,9003056067341779763300),(2188,121509792972828),(2190,15237474508084322050083),(2191,12544200351321898524692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481076,get4 s2481076 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481076 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fc25a3c8130811 0x20cc8744b4d877a 0x2cc61de8b3096a3 0x1b8a54bc259152d) (w 0x1b046a08ba509f6 0x29cc438872f04c2 0x17325aacc1111ce 0x47c4a88e330f86)) (q (w 0x2d76394909e8f87 0x111206dc0db1a09 0x29bc83e8d290196 0x11163978d931606) (w 0x1cbe1d78d6f1fbd 0x30425afc72d103d 0x2a56401872d152a 0x13ac01c8e5f1235))) (q (q (w 0xa8c14f81e51a5a 0x29fc2018c0b0536 0x172c4a189b310ee 0x47c2bd89a712a2) (w 0x2dae81686e289d7 0x39da2e7c5cf09e1 0xb2c7b34b738cda 0x2ef62f98e8c9713)) (q (w 0x28125e0c4592089 0x3382502c39d1002 0x2f145034bd1823e 0x1d0c5c88ece978b) (w 0x132c29a4bd3a1ae 0x2f7e50583ce8997 0x2f9e0ad80b71bdd 0x28a2602c7d31855)))) (q (q (q (w 0x49a614c3bf01e6 0x49e20183ff03c2 0x7448108071163d 0x146c2df4c2b8316) (w 0x30fe76c8eda8a37 0x2d9c0bd817d1a15 0x260a627c8270866 0x1fdc26e828d20ce)) (q (w 0x216c01b850a990b 0x309c56588810ab6 0x163c09785d8806f 0x1cec6068bf28b1f) (w 0x139c45f8b889917 0x440468aa700fe 0x54c7d4835d1ce2 0x100c63083d302aa))) (q (q (w 0x254455b88771f3e 0xe744a3894f14fe 0x2a9e08f80dd074e 0xbea5c4c63b17f5) (w 0x42c239ec0590e7a 0x1fcc82940c98192 0xd84090803697f7 0x1b243638fa10806)) (q (w 0x19bc38386730f9a 0xa8c27385e9109e 0x1ed201bc7311002 0x1f0a337c7390f1a) (w 0x19ce3ff872509ce 0x4063f987eb0201 0x340a3e1cf9d1aed 0x1c48734c999a02))))) (q (q (q (q (w 0xee4096840a994f 0x16c40804cb5882e 0x3ac63941018b12 0xcec1b2832098e7) (w 0xa6c183888a8677 0xd5467f43658d8a 0xfa43f690b89117 0x1f7c7b74ccf87ce)) (q (w 0x46c0fc815299c3 0x33a61008f7683f3 0x220a49cc9391aa9 0x1cb45354cef82fa) (w 0x33fe01080a899e3 0x43c2681c73f16b1 0x41b2301c603007e 0x440a682c4d10c32))) (q (q (w 0xea421b4d0b81b2 0x161c30685bc9a23 0xdae156836a9a53 0x42da699c04d1de5) (w 0x204c5cf8cbd1f1a 0x351620c839f095e 0x35563958eb112cd 0xbfa0dbc1b71581)) (q (w 0x40f26b3c059084a 0x5845874d758c32 0xf042204161997a 0x110a6bdc4291af3) (w 0x363e00483c713e2 0x110421f83c913e1 0x211c4248d8f18a6 0x106c2554d8f9062)))) (q (q (q (w 0x36ae2fd8cd09b23 0x110a6e9c0b91711 0x3646fe4ddb88c6 0xa243668eea9bdf) (w 0x2e9444582d69bef 0x3362445c03f210a 0x23c16b4cd9807e 0x115482a4dfd9d72)) (q (w 0x12ac1c884289c0f 0x1c9c7624e5d895a 0x1d043de4e5f84b2 0x1dc43d94e63873e) (w 0x2a741338f809ce3 0x1bec40d4e77874e 0x1cce3998a529037 0x13ca530ca6114a5))) (q (q (w 0x1bec16144f38df6 0x1e7e37d879e8587 0x294a27ac6fb09e9 0x1b4452946cb8d96) (w 0x1c463888a528da3 0x294a38bc71714a5 0x1c5452947138e26 0x1c6e38d8a528e2b)) (q (w 0xb02163c6fb058d 0x1bec16242c18df6 0x2a6e37d8a9a858b 0x294a39cc73914a5) (w 0x205c52947358e6a 0x1d1e37d8746902f 0x294a39bc73714a5 0x2054529473b8e76)))))) (q (q (q (q (q (w 0x203e4078a52902b 0x294a387c70f14a5 0x1b4c52942b5856a 0x1e363c68a528da7) (w 0x294a3ccc79914a5 0x1e54529479d8f3a 0x13be2778a528f2b 0x294a15dc2bb14a5)) (q (w 0x1c2c52942af855e 0x1c363868a528e17 0x294a159c2b314a5 0xae452942bd857a) (w 0x2c965928a528573 0x294a5d8cbb114a5 0x32345294b939726 0x27b637d89ec991b))) (q (q (w 0x294a66dccdb14a5 0x36245294c4d989a 0x351e6a38a529b13 0x294a6cacd9514a5) (w 0x36e45294d979b2e 0x378e6f18a529b73 0x294a62ccc5914a5 0x3a64529497192e2)) (q (w 0x3a5e74e8a529d03 0x294a749ce9314a5 0x338c5294e419c82 0x1bce3798a5299c7) (w 0x294a6d8cdb114a5 0x38545294e999dba 0x2de65bc8a529c2b 0x294a137c26f14a5)))) (q (q (q (w 0xfc45294e9d9eaa 0x226637d889887e3 0x294a267c4cf14a5 0x2b245294b339666) (w 0x2a3e5478a529593 0x294a589cb1314a5 0x2b0c5294c0d981a 0x290e37d8a429587)) (q (w 0x294a757d03314a5 0x2954529440f881e 0x37166e28a5294ab 0x294a120c6fb0481) (w 0x41cc5294b2b9656 0x3b767978a529db7 0x294a5f9cbf314a5 0x1d8c5294ee19df6))) (q (q (w 0x3ba67a28a528ec7 0x294a775c6fb2149 0x1bec8654a1b9436 0x2e365c68a529de3) (w 0x294a4e9c9d314a5 0x28bc5294b7d96fa 0x227e44f8a52945f 0x294a645cc8b14a5)) (q (w 0x19bc529473d8e7a 0x1b5e37d86d68cdf 0x210237dc7971095 0x39bc2ec4a538cda) (w 0x205c15a87169cdf 0x15cc7304ef38e76 0x1c9c7064e618e8a 0x386606a8e189c1b))))) (q (q (q (q (w 0x254a77dc60b0ba5 0xea412c8f0d8e62 0x32640aa4f1788a6 0x232443b8d6b007e) (w 0x3cbe22f8fcc9933 0x207a4c2c4e91309 0x106c76c4f418bfe 0x3ef27a2cddd026a)) (q (w 0x115c6274f4d84ba 0x3d3e2f78bcc989f 0x3f727aac367057d 0x20543f84f578fee) (w 0x205c2084f678b0e 0x12a410b8c069edf 0x23c0214f758956 0x7845d48fb906ae))) (q (q (w 0xe9c1ce8403192e 0x28c04340438546 0x28e255836703d6 0x367e4a8897b1b3d) (w 0x5527bbc0ff1a51 0x47c5b14f818232 0x3e160988b0c9f07 0x41127c6c72715c9)) (q (w 0x7ac2564f8f88be 0x20f44a14f9b827e 0x10340188d369f3b 0xad440b8c0d14c2) (w 0x30364098f0e94c3 0x1c5a69bc0c507a5 0x11541e74f9f89e2 0x32f40ba4fa38752)))) (q (q (q (w 0x2f4e30c8bd29f53 0x1f843f7822918e9 0x313e8868c4e98eb 0x9163ef82450811) (w 0x144e3dc85130f69 0x1c52592c60b1649 0x36144224fb98e76 0x2b9e573881e9f7f)) (q (w 0x3f3620b83b92189 0x1bda526c0fb1499 0x13bc2c74fdd8fd6 0x12a410b89289fcb) (w 0x227c0798eda9fdb 0x40362da83ec9db7 0x1fc280bc131187d 0x3614423501b8d96))) (q (q (w 0x16ac2e0501d901e 0x16ae3f984d11baa 0x310a6eac8312039 0x1b3c0054c43884a) (w 0x161c07685bea067 0x9cc14284f50016 0x13443f990d71aea 0x15342a385289aeb)) (q (w 0x41161b0878aa07b 0x413620c839f1915 0x2d1a64dce951935 0x23141ea4b478782) (w 0x5c401880c505a6 0x8a46f148c582ea 0x41661b39018a0a7 0x212c65e8aa9095d))))))) (q (q (q (q (q (q (w 0x1cf237dcce10df6 0x107c1f64aa9855e 0x3a6a670c3bd04e2 0x3a6e13882af0e76) (w 0x1022830c73f1639 0x104c1f650678582 0x326c6c7506d8772 0xe44354c9b9f12)) (q (w 0x3ca26c1cd8305b2 0x10541f64f89902e 0x1b2c68150738772 0x3f3e1e28fcea0ef) (w 0x3b925ddcbbb0695 0xdbc1634ee58e8a 0x10e621c8e46a0f3 0x10c414c830106e1))) (q (q (w 0x23e453f83af07fe 0x7ac0f48b209c8f 0xe442378a849643 0xac45e58b0e950b) (w 0x26241a34bcb997a 0x10846a6498988ca 0x1fdc08390a0a0fb 0x39563e98e54a107)) (q (w 0x104c1dc846f07d5 0x2f0c2ec50878fee 0x206405b80bb0822 0x2e9427d8d2a8177) (w 0x134430c8ade974b 0x236c6be83829787 0x11947ba40938126 0x3dd61d48ba291b7)))) (q (q (q (w 0x3b2433084d90b81 0x436a26cc1030fce 0x27ba330cb491346 0x268e5278a212056) (w 0x2f32815c5ef1fc5 0xe7c6214bcd8c0e 0x427e22f8a9c9887 0x2136815884d1e9d)) (q (w 0x37b63838ded0805 0x142c491c923103d 0x42863988607007e 0x1c5a852c39d103d) (w 0x12b2854c81509de 0x2044b650ab873e 0x185452550af810a 0x89e1138a4a8c2b))) (q (q (w 0x292a30bc6171495 0x894525469f8d3e 0x8861108a4a844b 0x292a32ec65d1495) (w 0x196c52545638ac6 0x15a62b48a4a8cb7 0x292a342c6851495 0x1a0c52546818d02)) (q (w 0x1a263448a4a8d07 0x292a343c6871495 0x1a8c52546a18d42 0x15be2b78a4a8d47) (w 0x292a2b8c5711495 0x15d452546a98d52 0x1ac63588a4a8aeb 0x292a355c6ab1495))))) (q (q (q (q (w 0x1a9452546af8d5e 0x186e30d8a4a8d4b 0x292a307c60f1495 0x182452546118c22) (w 0x1a9e3538a4a8c13 0x292a116c22d1495 0x195452546ad8d5a 0x195e32b8a4a8cab)) (q (w 0x292a33fc67f1495 0x864525421b8436 0x85610a8a4a8433 0x292a117c22f1495) (w 0x1af4525422b8456 0x1ace3598a4a8d7b 0x292a35bc6b71495 0x1ad452546b98d72))) (q (q (w 0x1aee35d8a4a8d6b 0x1a4a332c6970cc9 0x1a5c2bb46938d2e 0x188634b86208aef) (w 0x199a331c6970cc5 0x1a5c11946678d2e 0x187634b861c8467 0x176a311c6970c45)) (q (w 0x116412345db8e82 0x1a5e2b28990848f 0x3f924c8c4190955 0x1d146214a4b8c26) (w 0x284e0408a129887 0x3d3a37fc7210dfd 0x20247f14f4f9012 0x3f9620d8fec9fc7)))) (q (q (q (w 0x322a6bac6191ae9 0x10945e54c8b884a 0x166e130859a9797 0xd92234c52f08d1) (w 0x1ca466c436584aa 0x2136404884c99b3 0x43ea339c5f10ce5 0x1cec53050b19016)) (q (w 0x42e622b8c4e94c3 0x1af2000c001110d 0x1eea443c61b045a 0x21c49490c58f2a) (w 0x1af40f6822f2197 0x15bc3de50d78d66 0x20443428d9ca1c7 0x1adc05286b29b3b))) (q (q (w 0x3b6e30a8edaa1cf 0x1aca874c9a71e9d 0x37a2876c5690cb6 0x25ec8744de98b0e) (w 0x18bc31b85b8a1d3 0x19544948c6ea1e3 0x8b40b886bd03e6 0x43e62b780ff0842)) (q (w 0x147a87dc22d02e1 0x19fc2778e970996 0x149a881c56f0c2a 0x1a1c04387090ae2) (w 0xa0c832510f8c26 0x3b861dc8ee0a223 0x147a88ac7330de9 0x36fa88dc4ef0c1e)))))) (q (q (q (q (q (w 0x18fc3f84dbf8e82 0x18dc800463d8c7a 0x1ad634186b48c7f 0x213a2b8c5710a41) (w 0x36421fbc7cd07ee 0x38747a04fe59fca 0x66c0844e1d81ae 0x100c50e89c28213)) (q (w 0x2fdc82d49c399f2 0x241474a1d8ffa 0x15a435e5001800a 0x448e11e82c0a243) (w 0x2c6606e8b191e81 0x39f4242808d041d 0x35bc34c8c0b217e 0xea41e888e114fe))) (q (q (w 0x195429a408d873a 0x2cc234cc65b090b 0x203c7df4e7d81fe 0x8bc1d184ac9f7f) (w 0x39c63c68e70a17f 0x44961dc88170fe1 0x449e0be80c7035d 0x13bc77d87392205)) (q (w 0x26e277dc587102a 0x28e2881c5890caa 0x432a51cc7f31ed6 0x138a865c22f0436) (w 0x446c35e852718d2 0x1ce430784ef2196 0x86435a51298ade 0xae429a870918d6)))) (q (q (q (w 0x2ec47498527099a 0x3a5c40a84ef2236 0x1ad639c861b0ade 0x411c0bb8b711839) (w 0x2dc607f87f70842 0x3a5e07f842102e1 0x106c1168f4510f9 0x405e0409016a257)) (q (w 0x440c3358b850a69 0x44b636587f309a2 0x13bc2ea82bd221d 0x1ad430d81351762) (w 0x400411f90ce8d6b 0x1dc441987671d3a 0x1b2c3c68f6b170a 0x443e23284a89d3b))) (q (q (w 0x438a02bc05705f1 0x195c35c50e38e8a 0x2b441ff512f844e 0x2b4615183af19b2) (w 0x12b2898c6b1095d 0x175a899c467044e 0x44d608983f914a6 0x340412d83751b91)) (q (w 0xa8c01f8cd916ba 0x44de2ba86ba9b93 0x21a89cc56f0a4d 0x2a9289dc21b045e) (w 0x207c4d38a7f12f6 0xfba89ec5f3023e 0x183c359513f8faa 0x20542778c6aa283))))) (q (q (q (q (w 0x45166c28b12a287 0x2f228a3c6850ba5 0x15343344bc9872a 0x5f40bf8a6c8cd3) (w 0x2e6457f833aa293 0x7a43ea8833087e 0x12a42558b051686 0x1bfa19dc41f0776)) (q (w 0x4842e54b438546 0x1adc2a386ba9733 0x2c0c6f982daa297 0x37ce4d989a91192) (w 0x1aea748c3b91d21 0x3a628a6c21b0d0e 0x17c0954c9d993a 0x453e3408fbe8257))) (q (q (w 0x24a489181371619 0x2c844945151871e 0x104c2318d870952 0x1bbc2a287b29643) (w 0x41d683a800a9b0f 0x2bbe57d87f515de 0x14828a9c225010d 0x139c71651558ade)) (q (w 0x3b12716c7251e9e 0x4b4595515784ce 0x108c88844cf899e 0x5c1ea4b2b8fea) (w 0xe3416340198032 0x1346998fcd05f6 0xa0c3fa8423000e 0x44461de83ec85f7)))) (q (q (q (w 0x37065378b031b81 0x16648acc25514d9 0x169c2be857f01c2 0x456e5378b030b3e) (w 0xcc412a91490361 0x192432889328363 0x54067859f10ce 0x1b946d087cb0d8a)) (q (w 0x1cac25c86df1efa 0x1dac8ac49338bf6 0x15bc2944da18eda 0x1d2c32f4f7d8e8a) (w 0x1c045b681e306be 0x249484b8c611812 0x26c44a8897b1606 0x1b0425c89a71352))) (q (q (w 0xa0c7b5474b89ce 0x20646388cc0a2b3 0x170430a84e0a2bb 0x1400480f321ba) (w 0x1d0c58e515f8fee 0x458e06e8b16a2c3 0x1af28b2c8eb1e81 0x459e2b782210c36)) (q (w 0x45a63f783bf1cdd 0x1c4a616c39d1859 0x98c68f516b8d96 0x6ee0dd8ac09a3f) (w 0xd3a8b6c60d1701 0x5da8b7c39700d2 0x16948255171997a 0x21a2d2c0e10986)))))))) (q (q (q (q (q (q (q (w 0x6361e48443031a 0xffc08b829b10b5 0x2612856cdd9215a 0x46c4358c13123a) (w 0x36458b491d823e 0xefc461498584be 0x1c545be84f09187 0x15bc04387950566)) (q (w 0x1cdc11790cb0436 0x45d62b484dea2e7 0x3e2620c82b51f11 0x45de20c839f0951) (w 0x41e28bcc22d095d 0xfd42e45079967e 0x18644dc43f58f9e 0x139481d850ea2f7))) (q (q (w 0x160c09085c88a1f 0x45f62b787b2a077 0x83a65bc61b196d 0x432c35c517f86fa) (w 0x460e2b786bca303 0x15bc30f51858c2a 0x14d28c3c6b90d6e 0x13c0b751898f1a)) (q (w 0x20548b5518b81fa 0xa6438e87810dfa 0x45ae22d84948dfb 0x46362c584d30015) (w 0xdde1bf837710d5 0xdfe12c87311745 0x463e1158219010d 0x451a2d5c7430b55)))) (q (q (q (w 0x451e30485871022 0x322a5e5cbcb095d 0x40fc51e440f881e 0x10741cf8bca9917) (w 0x3c2e7858f469797 0x2e7e0988b9f010d 0x5d27a3cf851609 0x3c2a81fc0590c36)) (q (w 0x1c1a785c7d30fbe 0x184452251919072 0x10741708b0ca327 0x38942e442e19796) (w 0x2c3c65e816ca32b 0x2c3c7d45197883a 0x4b407691969f53 0x8b430b8176a333))) (q (q (w 0x467620e84aea337 0x10228cfcbcb05de 0x5848238e550fb6 0xb8c20e919f18ea) (w 0x2f2c1428029005a 0xbbc20e917898eb 0x291a8cfc8511796 0x56c78251a19a8a)) (q (w 0x12bc3e987e102c2 0xbbc20e8f291616 0x56e5e5827305c6 0x112c0ad8f751445) (w 0x9c46a28a091fca 0x17bc38e8bcb0496 0x103c2798ebb2342 0x466463a919f0016))))) (q (q (q (q (w 0x3ea20adca3d146a 0x1d140ad4271883a 0x8f47a38b3e82b7 0x465a171cbcb083a) (w 0x2c245e58029173e 0xb748ce42ef82b6 0x4b45868bcb1413 0x32f417182ef0016)) (q (w 0x56e20e815b1612 0x2f2c1588cbd1411 0x3e1458284ae85c7 0x5860b082e3083a) (w 0x45e2177c5750d79 0xb8c20e8f85160a 0x28d478e8a449413 0x288e139824b149e))) (q (q (w 0x275c3388e250bc1 0x2942338ca01146e 0x291a338c67110a2 0x288a338c67110a2) (w 0x2f2c207815b02c2 0x2c1417e8745083a 0x275e171841d1f0a 0x351400582810ce1)) (q (w 0x103c5e5824b1886 0x9c4096811305c6 0x87c4eb815b1412 0x56e0b0841d02ee) (w 0x2f2c0ad82850015 0x275c0b08271025a 0x103e014800a82b7 0x9c409689d702b6)))) (q (q (q (w 0x103a0adcbcb02c2 0x20645f691971636 0x1074171815b026a 0x574257415b9796) (w 0x56c176841d05c2 0x3e145c3415b9796 0x57620e82ad06d6 0x28dc0ad88531449)) (q (w 0x57400583c5216e 0x28da0b0c053009a 0xf140968853165a 0x1c9420e815b144a) (w 0x3d7c3418ede84e3 0x214c37c8855146e 0xb8607e8f0b0056 0xb840b688550431))) (q (q (w 0xa146998b870262 0x5740b082710016 0x1c9438f8a251462 0x5860ad841d0e3a) (w 0x22a2138c04d1e01 0x1b2413642e18fee 0x3ff2171c84f1812 0x1bc5dd42ed86be)) (q (w 0x2a2037c5310a9e 0x56c515436b8aea 0x8ac59e440f90aa 0x37742eb8ed90d0e) (w 0x21f43f7840f0c22 0x291440c8135083a 0x19c61dc8762881f 0x10be21787c90869)))))) (q (q (q (q (q (w 0x10d63e687c50865 0x1d8e0bf817b1595 0x1f2602c861b2271 0x2c32454c92b1ce9) (w 0x275e00480851d9a 0x214c20b8e9114ad 0x105c1dc840a9403 0x2b8425991549413)) (q (w 0x28962728d5a9447 0x1c24115857102ea 0x1c9c5174571810e 0x13c438d4a318e3a) (w 0x291e1ca8ee4946f 0x1ef23e4c7450f91 0x29461ca91770686 0x1902585c63d0c81))) (q (q (w 0x1d943f841ef83de 0x3c9c4c347658daa 0x2cb635684ae9637 0x102a5cfc609158d) (w 0x1f842c5858710fe 0x15cc5094bbb8fde 0x2f2e89d84ae9427 0xbfa593cb272169)) (q (w 0xebc6274c758e86 0x34ce0328063189f 0x2a6a2c61721f5 0x30b26adc0f10206) (w 0x13d481b4e258546 0x39d62b786151db6 0x1aca748c6cf22c1 0x46342dd4ecd8ade)))) (q (q (q (w 0xfb45e389ce9db3 0x1fdc1dc84151e0e 0xb8a76fc58b0fc2 0xbb471641bf837e) (w 0x648164f018dfe 0x3a9445c83ab075a 0xeac73f4019879e 0x38da73fc0c91ffa)) (q (w 0x339415a4ea58c12 0x24a43dc4ce58532 0x3c7689d86b89e17 0x16e406285df17fd) (w 0x403a5ffc39d0b82 0x14e42864f298786 0x86c4944f478a7a 0x40b60f580869f53))) (q (q (w 0x28e20580a30951 0x5da85ac22d0955 0x20c02a85711526 0x12a22b8c57b0c36) (w 0x355a549c4ab1f52 0x24a42564d578e62 0x15bc30d86ba9f53 0x200c3938abaa16f)) (q (w 0x200c393830b1577 0x333e3fa8cce8617 0xb5a7dbc3b31f6d 0x445200ac00f002a) (w 0x15bc64650fb8d96 0x44563ca8370991b 0x19cc616835d0555 0x29fc1d3811f1816))))) (q (q (q (q (w 0xd76336884c8557 0xfba709c7db1c25 0x2afc5d551399e76 0x19ce33989a6957f) (w 0x455636783c70fe1 0x17044d08feb07dd 0x46362258c809fd7 0x3a1638f8e8515c1)) (q (w 0x31d20ccc0050331 0x16ea63ac42300b2 0x1204200519781fe 0x2ecc8478b168803) (w 0x1d325d9cd1b10b6 0x1854881474d8e9e 0x161c30485bc8e9f 0x1fcc7ee8bfe9a37))) (q (q (w 0x27cc3a287b49fbb 0x18ec0f8869293e7 0x134c08385bea11f 0x1548b851038fee) (w 0x348a8b8c42101fe 0x37f448e4d239bce 0x37641b082510806 0x13a448d90ad10b6)) (q (w 0xa8c63c8d2b1f62 0x379c695c72d1006 0x29fc4bd88771192 0x200c67889a71366) (w 0x100a8ccc2050c0a 0xfd653f895107ea 0x161c0a14dd79bae 0x8b40bb41438b16)))) (q (q (q (w 0xf1c18f519d8c36 0x161c310431f9066 0x181c06e80b0a33f 0x468653189a914de) (w 0x1b928d1cd4914d9 0x206479451a584ce 0x17048cf85baa34f 0x10c40ef885ca33f)) (q (w 0x14ac18488291a22 0x2c0c6a341df8752 0x9cc748452b9192 0x205c6cb8a3690bb) (w 0x5ca51bc6d30576 0x15da0b9c1711e7e 0x15bc8ba4a3b9476 0x351e1ce8daa9a23))) (q (q (w 0x6ca6cbc21522a5 0x9543b683312292 0x29cc8248ae304d2 0x169c4a7894b115a) (w 0x167a0d9c4b90bf6 0x28726d5c57d0c92 0x12e48ad4a1d8e4e 0x3a463b6876b0e56)) (q (w 0x40aa480c3611201 0x24aa79fc5cb03c6 0x2ad2495c76b0eda 0x214c3a551538c12) (w 0x378479f8874a2b7 0x1b7c282905f0eda 0x25ec58189250e02 0x269c4d489b112a2))))))) (q (q (q (q (q (q (w 0x17bc36087ff0e56 0x17bc42a881f09ce 0x1b04380835f04aa 0x3024273872b0ffe) (w 0x24944d88f4e8a0b 0x17bc395850516da 0x1ffc74290e909ce 0x9a474245058bde)) (q (w 0x14162f787ff0a0a 0x160455586291fc5 0x2540ab462992a2 0x26cc43b803b0a16) (w 0x288204ac9b1124a 0x3547c7450b88ca 0x30266f28a2096db 0x12cc6f0c7392235))) (q (q (w 0x3cfe2b786e516ea 0x35826f0c56f1bc1 0x11945674d619bb2 0x417e0429018959f) (w 0x27e2232c46513f1 0x3f6c4ff50e98732 0xff46b0840293ff 0x32a44fc4d619ce6)) (q (w 0xd4e1a9830c9953 0x3f6e1d7848916cd 0x4d43e987db1eb5 0x45d68c786baa237) (w 0x75e0ed81d714b9 0x14d20edd12f13b5 0x2cfc1634a5da232 0x401404180a1225f)))) (q (q (q (w 0x40163dd8f870aee 0x3d4a8d4c27f13f1 0x39a27a9c3a908aa 0x1b4c0054e699016) (w 0x2a4654889f8a357 0x16248d6c5530a69 0x27e28d7cf391fe2 0x1854896427784ee)) (q (w 0x20542788714a25b 0x24a28d8ce810f1a 0x432c3de86b90d06 0x221e2b78886a367) (w 0x46d608f85e702a9 0x28d436590a91489 0xa8c39882990e3a 0x389a854c72d149e))) (q (q (w 0x297463480e309ca 0x190c336862f0a6a 0x3e9c86588870d76 0x15bc7388a3d0c36) (w 0x46de31786ba9c4f 0x15bc30d90cb110e 0x19ac29a8fa72373 0x39c42f28e271136)) (q (w 0x2144896856f147a 0x1b2c40189d114ae 0x1c7451790a90e5a 0x389e15186cb0532) (w 0x118c1dd866b1ec5 0x2884503889b13b6 0x46d46c480dd01ae 0x250c4ac887711ee))))) (q (q (q (q (w 0x1b2c2e291870cda 0x28f401a8a2b028a 0x424c55891b4a377 0x46d632b8a5c9563) (w 0x2ac406b91bd93b6 0x28ac86591bb0c86 0x15bc51e8e71006a 0xb3452b8851225a)) (q (w 0x1c7451790a90e5a 0x389c15186cb0532 0xb366798731146a 0x1844116858716e1) (w 0x17043f38440945f 0x6e44c490cf12ba 0x6dc5678311030e 0x2d240dd8e951582))) (q (q (w 0x1d0c13f8d66836f 0x9fe3a08c7c8377 0xc163c283050ea5 0x300a3a9c56f22e9) (w 0x2e42e047858ffe 0x3fd43de40b98182 0x309a060c37306f6 0x20648a9498989ce)) (q (w 0x2b066fb89f89563 0x2eda4dcc6151371 0x3d9a39ac28d0e6a 0xa244fc4bb78fee) (w 0x300e3428fbe8513 0x27e263ec6851095 0x1ddc6c34c919922 0x2f3a6c3c7331acf)))) (q (q (q (w 0x3cda6fbc5fb11d6 0x6440c9808700d2 0x432a0c9c8310886 0x1ada713c56f0e72) (w 0xebc5554e958cfe 0x42a61e287f09f7f 0x3dea4e2c8531389 0x3edc7044f7b877a)) (q (w 0x36641ab8c129c13 0x23240a48147002a 0x2d746ac8e00828f 0x5360a682d69ab3) (w 0x376442d840304a2 0x347c7d884e91236 0x21a400a8d249b33 0x380648d891f10b6))) (q (q (w 0x25ec896cc79149d 0x29ac8ddc9a722eb 0x2faa8dfc7271006 0x1e4464f4beb8e4e) (w 0x327e25984cb0dbe 0x1fdc0628c11140d 0x24a464f8e370b76 0x295c4298a2b2276)) (q (w 0x1acc34286870cfe 0x28d42b785df230a 0x3546a04c9f8c0e 0x470e89d84aca383) (w 0x281c1dd84631ee2 0x3b248a689292382 0x33e44298a211456 0x276c29a8d9d14ae)))))) (q (q (q (q (q (w 0x327c32e86550cb6 0x200c51a8d990ade 0x1b042f986070bbe 0x260447b87270546) (w 0x23844608a4518f2 0x2fac2f98a4f12de 0x45d44d389d1237e 0x45d44d38f41147a)) (q (w 0x327e4e887271006 0x2e146ccc65b0a69 0x1cfc268874f1dda 0x3dc63f98a35148a) (w 0x45d630385ff147a 0x3ade39388031d6d 0x168429d86491595 0x10a28dfc0d71ad6))) (q (q (w 0x89c25684af08e2 0xdcc1ab91bf13b6 0x2a94383811b1ab2 0x1b243638fb114be) (w 0x25ec43b8a6f0f96 0x26cc4d4830b14fe 0xd47a08a2b134e 0xb2440183f3147a)) (q (w 0x274464f91751d6e 0x328a8dfc7270546 0x6dc26b9035195e 0x1f8c66e850b191e) (w 0x28ac2ec89f91fea 0x44c6e486870cfe 0x297c5528e350906 0x269c5108a7f12f6)))) (q (q (q (w 0x1c9c401881f143a 0x33641258c9f0546 0x18242c38eb713a2 0x13dc279914714ae) (w 0x3dc44e89175148a 0x23720dbcc9f237e 0x200c89e407f80fe 0x1fa46ec2a30e4e)) (q (w 0x46c43b8147041a 0x1764522414786ae 0x260c37b86230fb2 0x51c78a84b319ba) (w 0x33646e4824b1fea 0x380427484f7007e 0x1b242728d5906ae 0x297c089811b0d7e))) (q (q (w 0x3ec45528abb0e0e 0x29fc4bd8877124a 0x200c4d389b31362 0x3adc64f82a30e4e) (w 0x274446e81b70c0a 0x274446e81b714d6 0x13ca0a3c7271006 0x161c4088ac71e72)) (q (w 0x43c47af41b78c1a 0x23768dd8bea841b 0x10845768afb20e9 0x226c46e8147140e) (w 0x2fac4d3897b18f2 0x37f2651ca2b193f 0x216c37b88810496 0x32be06780150966))))) (q (q (q (q (w 0x1eec51e85591871 0x28d43cb917b0e7e 0x12bc01b81f7197a 0x18bc3458929148a) (w 0x1bec33686370d1e 0x51c7af82a30e4e 0x25ac49289511d6e 0x269c53f897b1362)) (q (w 0x167a31bc8dd17d6 0x1a3e32685a1195e 0x291401b8d031469 0x1a3c51e80ff036e) (w 0x28745df8a570c6e 0x11c423189db1442 0x226c5038a2b0842 0x29bc4a88eb7028e))) (q (q (w 0x200c4d889251352 0x2a940f0811318f2 0x29fc3938a5f0546 0x2aec36487cb0d7e) (w 0x23745f589a712f6 0x34bc66141b79946 0x340c39f8a3d0df2 0x49c01b8ff5146a)) (q (w 0x92c42d8867112a 0x2a7c1e78fb7002a 0x51c0a281b714e2 0x26cc55b89511d6e) (w 0x26c449289a914de 0xa8c3938a7f1006 0x1b243e587cd0d7e 0x269c4bd8abb0d8e)))) (q (q (q (w 0x288201bc8dd17d6 0x87c65e8bc50622 0xe641e58349095a 0x112c0a38a2b193e) (w 0x27e446e8779006e 0x37f41ab807e836f 0x92c0db439985aa 0x78475b88030732)) (q (w 0x1c9c52f82a3154a 0x2fac4d3897b14fe 0x112c12c8ca2836f 0x328a1ccc037036e) (w 0x26cc55b8907176a 0x6dc2258aa503c2 0xd5c4018dfd006e 0xa8c75b839905aa))) (q (q (w 0x29fc393897b14be 0x21544288beb134e 0x28d47768a3c806f 0x3cec60e41b7948a) (w 0x27e21abc42101fe 0x204452b43998f86 0x161c27285d90c6f 0x5600a80428d1f)) (q (w 0xa8c6a086c984c2 0x2b642108a2a8df7 0x1fdc07f85bf0a22 0x1bec503451189e6) (w 0x293c0a287270a22 0x232452b88110bb2 0x1a3c383898111ee 0x51c15187271006))))))))) (q (q (q (q (q (q (q (q (w 0xdc42a86010bbe 0x4092288c58710a2 0xdb451a8a0722e2 0x1a2c4238a211c16) (w 0x28ac88588111092 0x30b452b83a5075e 0x1c1c4c088f70806 0x4c570468f8546)) (q (w 0x2324581826305ae 0x37644c0897d149e 0x1c9c4018403154a 0x24d489640138546) (w 0x13a448d801311e6 0x44c099812f0d1e 0x51c39388030a22 0x21542f586010bbe))) (q (q (w 0x17dc51e8851006e 0x8346814013806e 0x295c2688bc315e6 0x161c5c087f3146a) (w 0x23dc2018113147a 0x31ac7af420d874e 0x6dc52b88111a06 0x1afc2728a3d146a)) (q (w 0x8344c08abb0e0e 0x51c15187271006 0x17ac30085f70bbe 0x8360098851006e) (w 0x281c07f8f391469 0x4c1068a3d0b0e 0x18042fb85df028e 0xdc2f58a45006e)))) (q (q (q (w 0x139c7438f4e8027 0x83673a8a35006f 0x3fe4570906f13f1 0x1a2429f45118e4e) (w 0x3954290884900aa 0x442c51085110966 0x23dc581856f11c6 0x1bfc4c0897d146a)) (q (w 0x4c30b82a318f2 0x1560a380ff0fee 0x295c02a820d149d 0xa8c393880310a6) (w 0x15652284f50026 0x1cfc0608fe10a4d 0x1b0430d856f149e 0xdc75b830b146a))) (q (q (w 0x200c02a8a3d0bca 0x4c0a382a30e4e 0x319a02aca4509ea 0x221c39f8a6f0c86) (w 0x28d44d4861b0ade 0x17942bd8037103e 0x17bc75b82d6841b 0x466c51a824b0062)) (q (w 0x185c07f8e75040e 0x1c9c401820d147a 0x108452284f50546 0x4c02a8a2b028e) (w 0x3fc018919a8a23 0x17944648a3d05ae 0x31e412e830b1302 0x27e42888a4f0d82))))) (q (q (q (q (w 0x28ac11684211b8e 0x51c151872700aa 0x304202aca450026 0x2adc47b88c9002a) (w 0xa8c63c82611302 0x28ac06082d8802b 0x179410680311d6e 0x40dc39f8a3d0a4e)) (q (w 0x186c2b78015149e 0x1545038037146a 0xa8c3938803148a 0x13d40098147028a) (w 0x1fac7178bc2806f 0x1cfc3de40558fe6 0x97c70440c18ade 0x8361d383cf14e2))) (q (q (w 0x1084185cdc713f1 0x19743304511845a 0x5d405b81768cc3 0x83412783ce82eb) (w 0x367429a420d874e 0x24d438384e518d6 0x1a3e408872711e6 0x1a3c20181131695)) (q (w 0x1a1435b86bb0a8e 0x184415188031022 0x4c11683a7006e 0x13f4444468f828e) (w 0x1c1c16a82d7011e 0x2384473897b10e2 0x27e412c8a331cbe 0x1c9c401844b0a16)))) (q (q (q (w 0x13f601b85c50546 0x1a1c3a984f30ba9 0x13f42568929071e 0x416c08981e1091a) (w 0xa8c4018403175e 0x8b41d380370c22 0x12b237dc1470026 0x24a4246848f09fa)) (q (w 0xdc33686871082 0x23c44df8147045a 0x23cc49a8abb0f8a 0x123600988030df6) (w 0x112c2858a3313f1 0x17540998929095a 0x8b401b8611091a 0x23bc53381470026))) (q (q (w 0x23cc49a870709ca 0x200c39382a30df6 0x5fc0bd8678891b 0x112c239843301be) (w 0x17540998c07095a 0x2ed442089f90cda 0x1f14272848d0912 0x24d44df8abb0e0e)) (q (w 0x23cc4788a6711f6 0x1a3c52b86fb11de 0xa8c3938803045a 0x4c01b86110b8a) (w 0x123651583a7028e 0x238c247d10b2225 0x19e63f3911289fb 0x24d438384e50ba6)))))) (q (q (q (q (q (w 0x204434284fd11e6 0x200c246885314ae 0xdc30882a30e4e 0x123650381470026) (w 0x108427ec92922f1 0x15bc8a684fc8d1f 0x45e237dc4210c22 0x4cc61f47798842)) (q (w 0x1bec3bc83a31252 0x108411686110592 0x123401b8013028e 0x12347d38a56891b) (w 0x44c2728dec891b 0x1bee4088af30ba6 0x4c01b848f0919 0xebc33c86fa891f))) (q (q (w 0xa8c3938803091e 0x123434281470c22 0x197a009c013006e 0x2bb4005403786fa) (w 0x11bc6a68e7d028f 0x1084577448d8842 0x197e33089f8891f 0x30421a3c34713f1)) (q (w 0x232455b82a30d92 0x19864d38a7f1366 0x19e61af83611621 0x2bc2188c31113f1) (w 0x1b262128085042e 0x172a18dc31b0491 0x31c2c180b512b2 0x3d3a05ac3b702fa)))) (q (q (q (w 0x1fb477446738ce6 0x1f0e5348f408df7 0x1ada408c39d1bca 0xa0c10348898c22) (w 0x26067848b7091bb 0x27e252fcb3913f1 0x343464c48db91b6 0x2aee0658c40954b)) (q (w 0xdd442f879310d5 0x340412d8fc506fa 0xfc66c8dc916ba 0x79424847938546) (w 0x1c142748943107e 0x246c01a87cd075e 0x360a0f2c3611206 0x100c08d8c1306fa))) (q (q (w 0x96c42d836103ca 0xd8612682a31f62 0xff4382811f09d1 0x216c48d83611f42) (w 0xa8c7d8825b049a 0x100c6ec81e4849b 0x369c019891d1f8a 0x1e4c12682d71bfa)) (q (w 0x25ec4a880130bfe 0x3ec44d988c910ee 0x1c9c7a089a714fe 0x35b20f2c8030546) (w 0x1e04009424d8072 0x25ec8c8909686c3 0x11ea481c4e712a2 0x11bc4fc447b864e))))) (q (q (q (q (w 0x11d623a89f888df 0x27e2236c46d13f1 0x9ec4fc4397872e 0xe561ca89f884f7) (w 0x27e2145c28b13f1 0x9d44fc4287850e 0xd0e1a189f884eb 0x27e23bdc77b13f1)) (q (w 0xc9c23c47738ee6 0x11de193847688f3 0x27e21a7c34f13f1 0xc9c14843498692) (w 0x1df63be89f88523 0x27e203ac07513f1 0xd2c4fc434d869a 0xc8e19383228697))) (q (q (w 0x1e2190c3270641 0xc9c03d4079864e 0xa3e193828e80f7 0x27e21c8c39113f1) (w 0x1c44fc4315862a 0x1dd63ba89f880e3 0x27e21a0c34113f1 0xc5c4fc4345868a)) (q (w 0x1f6193807c862f 0x27e21c3c38713f1 0xe6c4fc43898712 0xc3e18789f88737) (w 0x27e2189c31313f1 0x1ac4fc406980d2 0xa56193829480d7 0x27e256ccae913f1)))) (q (q (q (w 0x2cd44fc4ae9965e 0x2bbe67389f895db 0x27e2579cc3513f1 0x32c44fc4b2f9896) (w 0x2ce666689f8966b 0x27e25a5c32718a5 0x101c4fc4bc398a2 0x2f1665f89f8880f)) (q (w 0x27e25f5cc0713f1 0x26b44fc4c0799d6 0x30766e189f8935b 0x37d261acdcd13f1) (w 0x39b44fc4c39864e 0x312e6ae89f89883 0x27e2628cdf913f1 0x255c4fc4c539f5a))) (q (q (w 0x136e26d89f892af 0x27e213ec27d13f1 0x3f1c4fc4bef97de 0x30ee61d89f898cf) (w 0x27e25a4cb4913f1 0x3ffc4fc4a8f951e 0x327e193901098f3 0x2cda651cd3d13f1)) (q (w 0x3cdc4fc4b37864e 0x27de19389f6995f 0x27e2658cf3d13f1 0x126c4fc4cbfa042) (w 0x15b62b689f88937 0x27e22edc5db13f1 0xe144fc4cc3a192 0xcf619e89f8870b))))))) (q (q (q (q (q (q (w 0x27e2666cdbd13f1 0x265c4fc4b319662 0x25164a289f8932f 0xa4a615cc2b13f1) (w 0xc9c3bf4293864e 0x2b3e56789f88eff 0x27e266ec3271b1d 0x329c4fc46f38de6)) (q (w 0x339e72e89f8994f 0x27e2589cb1313f1 0x9bc4fc4ceb9b62 0x340668a89f884df) (w 0x27e2080c10113f1 0xc9c8004cb39966 0x2a1654289f89a2b 0x27e2665cccb13f1))) (q (q (w 0x420c4fc4d2f9b7e 0x350683e89f89a7b 0x326a6a6d08713f1 0x3b044fc4c9b864e) (w 0x35768a289f89ab3 0x27e26b6d10913f1 0x334c4fc4d8fa2de 0x2f265e489f899a7)) (q (w 0x27e26d8d10f13f1 0xc9c77c4dbd9e06 0x36fe85e89f8864f 0x27e2545ca8b13f1) (w 0x291c4fc406f80de 0x142e28589f8948f 0x27e2528ca5113f1 0x256c4fc427184e2)))) (q (q (q (w 0x323e64789f892b7 0x27e20ddc1bb13f1 0x64c4fc427f84fe 0x123624689f88327) (w 0x16e24fcc29320c9 0x433a2dcc54f0aa6 0x3d946b64dc384ea 0x341e08f8d069b8f)) (q (w 0x28d26e6c2871fad 0x16f26ecca45067e 0xa1c0054ded9db2 0x37644e84df5877e) (w 0x37341f74dd99432 0x332c7eb4dcd9662 0x332e3f38ed71a7a 0x37e614382751fad))) (q (q (w 0xa1e0838287183d 0x307e4ae8dcd0b81 0x38062bf80cf0b41 0x3daa1c9c8030725) (w 0xf148334e098e82 0xc941a54e358012 0x44bc17e4e5d800e 0x2a363948a8c85fb)) (q (w 0x274200ac7230029 0x3fb425546598cb2 0x100609184009cdb 0x2b7a73ac4631cd9) (w 0x32a43778f490052 0x117c3014adf9fea 0x232301c259040a 0x403437a408d81ba))))) (q (q (q (q (w 0x37666ec89ee9cfb 0x62743c3a71431 0x313275bcab71606 0x1f4c89d8ab509e6) (w 0x195433f8de90d6e 0xc441a44ab58c12 0x10641c58bca9d83 0x112276cc39f0e82)) (q (w 0x24a48994ee9963e 0x192e2b4864a9df3 0x2b0e3ca82b31585 0x54a781c46522ed) (w 0x3cf608c8f37818e 0x1cb469582a31a3d 0xefc0798bee9a57 0x3dc63c68ada9e93))) (q (q (w 0x1af435c867f0c3d 0xe7c20c8a609f43 0x3eb681190a294c3 0x3a9435e84b3172d) (w 0x9dc1cc4b978c12 0x3e060638f808733 0xe0c48e8e5911b1 0xb5c6fe8eb90066)) (q (w 0x1c9c15188031b4e 0x24762988e6a91b3 0x101e20383c120a5 0x355c842835500fd) (w 0x93c6094da78abe 0xfc55d87929cb3 0x1dbc296898e8f27 0x2f8c29e8d210002)))) (q (q (q (w 0xed414e82510afa 0x26bc4988d511abe 0x412c53789a712f6 0x636089a91606) (w 0x21a498d14d1251 0x29bc4d389510ae2 0x158c35e45719352 0x93c1d58ba2931f)) (q (w 0x2f761bc8bdc97c7 0x36f2639c41718e5 0xc4466d4d518ad2 0x3ec026817699b7) (w 0x6ee1c881ba9f6f 0x273a7e2c5871649 0x9be3fb8dbf04de 0x2e9a7e3cff512e1))) (q (q (w 0x110c1208193017e 0x20c44098aef18a2 0x1e5c66f41938782 0x167479489f10582) (w 0x226459384490b0e 0x386c4e749f1968e 0x1fcc838906c964f 0x3fc5918356968f)) (q (w 0xd5e26887f30c32 0x323a591c3bd201d 0x278c4ef4ba7a276 0x3e8a4efc493084a) (w 0x36124f1ca2104c2 0x43cc5104cdf8e3e 0x276a7f0c9d1148a 0x389c8c14227844e)))))) (q (q (q (q (q (w 0x2040a14fed8c2a 0x34044e7414380be 0x10ae3fb8ccd0856 0x3522666c7f51ef5) (w 0x33527bdc5f701c6 0x2e2a7ffc2b7061e 0x463c0bb817100a6 0x400632e89da9717)) (q (w 0x383a806c72b22ad 0x13445e980ed0b16 0x41542394bd38fe6 0x403e1528e4c9c1f) (w 0x40464ed8fd721b5 0x276a07cc0f913b5 0x119c6bc50218442 0x14b4467502393b6))) (q (q (w 0x233e0718f8e8a5b 0x3e3e35f86c11de5 0x168a5afc39d16bd 0x295a36dc7cb0db6) (w 0x3cec1f65025a29e 0x3a4449950378fea 0x13443a783989267 0x161c3058f389d23)) (q (w 0x3ce47ec8d04a097 0x139c6cf4d0581fe 0x330e6618dc69b3f 0x295a082c10513b5) (w 0x1f8c29f8dc790a2 0xe746b1453f8fd2 0x884108853e9ac7 0xc444ad4211843a)))) (q (q (q (w 0x256a7ecc46d0a7f 0x72431a843d1d4e 0x1c407a821103a6 0x201c4fe505388da) (w 0x8463b5067873a 0x436a63bc7db0fda 0x295a837c65d0c2e 0x1f8c64dc8511936)) (q (w 0x41c68298a2b08ce 0x7cc753801d02dd 0x38ec4f7401d81ea 0x119c7d44e3b940e) (w 0x41c4233869f003a 0x3be200ec2111456 0x41c400e81cd030a 0x84407a8a2b08ce))) (q (q (w 0x74a753c639003b 0x29740398ecb0876 0x215465686810a6a 0x3a9c00e87e30336) (w 0x212200ec0f50422 0x295a21dc7e90fc6 0x1f8c4298a5d9092 0x3ea2656c01d0fd2)) (q (w 0x2d2c1088467215e 0x32b451583c720a6 0x1c6c39888ec9d4f 0x184430d84f1146a) (w 0x23b63f187ed0bbe 0x28d40898e53149d 0x1d4c0fa8e811c56 0x21c21e875b0f62))))) (q (q (q (q (w 0x1f8c3ed87ed12da 0x28641e38f550a62 0x27bc1dd8a070782 0x1aec05384ab084a) (w 0x84423384ad003a 0x27bc12c88ed071e 0x3a9c8338a19140e 0x12ac2128f5506e6)) (q (w 0x295c5158467095a 0x414c00e8cad0876 0xf041e382110776 0x7340c28928814f) (w 0x119c25680a70cc6 0x32b429985311456 0x42ba053c0f50422 0x414c77c838f0642))) (q (q (w 0x84423384ad014e 0x119c64d40a7878e 0x295c42880a68877 0x1fa43f1801d1092) (w 0x10941dd83c1084e 0x84451584670956 0x66c8da401d995a 0x41bc21d8a2a814f)) (q (w 0x743ed87ef078e 0x2c3f19053195a 0x286200ec3c70792 0x459c05389a31ba2) (w 0x295c7418a4913b6 0x3034510421190a6 0x3b145d18a190752 0x1a143c78a450bca)))) (q (q (q (w 0x8848b386bb014e 0x31f2110c56f0c36 0x291434287530f2e 0x299c4d4881f0bca) (w 0x96411089db1492 0x214c52b839d13de 0x3a2a110c61b08b2 0x459221dc71f0ffe)) (q (w 0x341a476c0d708be 0x277c8bc496d807e 0x3b1c18187629347 0x35c6a947638862) (w 0x31f647c8fda93bf 0x12e425f84c310b1 0x320e1168c8290b3 0x326e89d86af1b59))) (q (q (w 0x2e8a656c0d71b6d 0x284450589e10bca 0x2f3a4f0c9fd141e 0x27f60718a7114d2) (w 0x3e92508cf451bc5 0x18445784dad84ba 0x19d44594dd1a31e 0x9a46d048b3a292)) (q (w 0x169445988589b43 0x29bc581859f2132 0x24ca42cc57b104e 0x22ce2fd8a6f1606) (w 0x102420582bd2059 0xc1c1848a6c9267 0x394e2b787ba860f 0x3a2e38e871f2189)))))))) (q (q (q (q (q (q (q (w 0x2e824eac72b13a9 0x19fc8a047c38f86 0x1ee43a387949743 0x1e543da4ea78f7a) (w 0x3be6417914e9d97 0x212a444c67f1111 0x1224723502d8d12 0xc340bf852c9c8f)) (q (w 0x2c5a186c4310866 0x37412c89431c46 0x27bc52289d11432 0x1964515452d947a) (w 0x3548008d1a9c47 0x44ec6735053818a 0x158c29a50678622 0xf42838c6b320df))) (q (q (w 0xaf43895075a0a6 0x1fcc32d8b94a0fb 0x26cc75b89a8972b 0x420e20c915c9d6f) (w 0x2afe33f8abf0c81 0x306a843c687010d 0x5dc6f180230fb6 0x306e07e841b008e)) (q (w 0x28d2857c4631525 0xf0487550bd8e62 0x432631985c0a18b 0x370e6e18df90b7d) (w 0x1fd433591b90a69 0x37e62b78e710d96 0x1af402d91431bf5 0x13bc30786b50a4e)))) (q (q (q (w 0x376a35ac56f1c4e 0x23dc67c8a211b16 0x2864166894312b2 0x1a0c0ee82e5224a) (w 0x1b2c52b866d0c76 0x291467987f50e4e 0x25447ce83fc83bb 0x251c166811f14fe)) (q (w 0x35c89290931432 0x76c32186310c66 0x291429a81dd0d72 0x39c435a8df913a2) (w 0x1cd43358e270ade 0x1b2c52b871d0592 0x28f467987f50e4e 0x295c4288731146a))) (q (q (w 0x3cbc557909283b7 0x1ef46f090e9148a 0x38c3218f5f0cd2 0x15bc73880a713b6) (w 0x43a47fa80c083bb 0x424c4a78ab71e5e 0x18bc35d860f148a 0x29c4ed80e303ba)) (q (w 0x42f4713856f1ce2 0x776393871d0c86 0x148c1ba829918b9 0x13942598d2d0e2e) (w 0x38e46b585a3023a 0x21c42bd8d69102e 0x14b44a888a3129a 0x23a447389d1148a))))) (q (q (q (q (w 0x3fd412c8f2f11c2 0xb9607186cb0592 0x24ec2728a17051d 0x14b429a8e391c82) (w 0x3cbc4708951148a 0x46cc49490e903e6 0xb2407182e50f7a 0x177c73888870ffa)) (q (w 0x1ae433686bd0c1e 0xa3a172ce270ade 0x133449d8dff00e6 0x14b429a8f5f1c82) (w 0x19b434a81f3186a 0x4742458d2c8cd3 0x26ec6b48e391082 0x209c5da88e112a2))) (q (q (w 0x291429689b51442 0x1e54043808913a2 0x3fd449487bb0f02 0x276c33491b30d06) (w 0x177c307866d05ca 0x221c35e8e710d72 0x1ff41648e270ade 0x28f40ee8a3514ae)) (q (w 0x1c9c67981db1b8e 0x76c503871d0e62 0x5ca044c6391456 0x108410341db825e) (w 0x1d3a103c0ff0c2e 0x1b2c5ac8f5f10a2 0x33cc0448a3514ae 0x22638e87310e4e)))) (q (q (q (w 0x1d9a172c22f06d5 0x10a45e5452d9fa6 0x4dc31e80c28cd3 0x19a440b8ddd1436) (w 0x185c30485b509e2 0x1ea404386830d6e 0x162432a91b30aea 0x1e543c6913b206a)) (q (w 0x1fcc59984dd0d96 0x1dd63ba8cd28cd3 0x33e24a1c4631991 0x276a4acc11118c6) (w 0x14543db49b59dde 0x1fdc21089f88f6f 0x1b3c13c8b1c93f3 0x15ce2b98d0e942f))) (q (q (w 0x1aea50dc4131525 0x38a2557c60f0cfe 0x47c2f38d2705a2 0xb361d382cd01ba) (w 0x381a168c41b2339 0x3312599ccf918c6 0x1dac46b463d8c7a 0x30d62108e7491af)) (q (w 0x267a0e9c1d313b5 0x44fa2f1c4b90bc6 0x3d944ed499f8fd2 0x185c32a85bc98bb) (w 0x384c6e64c638b12 0x3732662c7f70b7a 0x1eca687c7f70fde 0xe8c0954a3b9476)))))) (q (q (q (q (q (w 0xedc199412b9252 0x21ac565885f0612 0x119421689f08667 0x64e41888130326) (w 0x26cc12c8ab71c1d 0xe9c401881f1746 0x3d846fe43b78896 0x12462488907120a)) (q (w 0x3cba435cf0f14ad 0x18041bf490581aa 0x27c63f48c18920f 0x295a60cc39f1905) (w 0x32944244c838d0a 0x329c6cb86a70622 0x197c4188cf70016 0x197e32e8b4908da))) (q (q (w 0x14d423487eb1729 0x1854268873f170a 0x1b92418c7f30e9e 0xfba652c5370a72) (w 0x308e12582cf1846 0x13c267bc3110881 0x276a601cc591806 0x11b44ed446b88d6)) (q (w 0x34b60478f149a4f 0xd2a1bbcef706ed 0x11f41ff4dc79536 0x42cc77b83ce9b9b) (w 0x85c84d4ddba20a 0x14c42344de1960a 0x8140da44698fe6 0x204c66e4dfd81ae)))) (q (q (q (w 0x22ae45582d499bb 0x210a703c683010d 0x28e20983b90146 0x6bc0da80652291) (w 0xcf46598f62835f 0xcf61e48cc2836b 0x21a26cc7d509b1 0x329c0f486450a7e)) (q (w 0xcf4005807103a2 0x14fe5a486591ab6 0x7a4322c64512b5 0x2c653807103a2) (w 0x112c32c8d5b067a 0x1164249844d1692 0x6d20f4c45b13b6 0xcf400584d9087a))) (q (q (w 0x7440f48b491ab6 0x356c19e800b00e2 0x11345a4844b0cb2 0x116422d89db0926) (w 0x2c0388644836b 0x112c5a48d5b067a 0x6d47f7831713b6 0x113432c859508b6)) (q (w 0xc5c4b484590926 0x19642ca81b51fde 0x1164249844d0896 0x13c20dac45b13b6) (w 0x1c44ad41d19ece 0x32c465181850016 0x112c2988533062e 0x6d400e84591692))))) (q (q (q (q (w 0x124c226845b13b6 0x1d47ec808683d3 0x2cbc65f8535030a 0x745a480e91eca) (w 0x7442a80a6803b 0x116c4ed84590896 0x7a40da8493089a 0x2d246ad8c2a803b)) (q (w 0x3b348768484814f 0x3a652286851b3a 0x177c30385f3146a 0x9847d78b5e836b) (w 0x1c7c64641e9803a 0xc5e531881f146a 0x2ff43c08cdf19c9 0x286408988131e1e))) (q (q (w 0x21dc5388c0902a6 0x269c4d9897b156e 0x7a44f78395062e 0x28f400e839d036a) (w 0x295c10180d5006a 0x2e1a0dac85510a6 0xc5c4f78cdf205a 0x3a42f981e9103e)) (q (w 0x26a45318a350c2a 0x295c0da8bc114ce 0x28f41ce885510a6 0x6d652780d5006a) (w 0x365c59c89571975 0x3b348c286890d02 0x7a632e86150ade 0x451c52282ab1e01)))) (q (q (q (w 0x298c4d386c109e6 0x216c45d839d146a 0x3be44ab8d5c8557 0x27bc55b80c90556) (w 0x98413582571366 0x7a451a896714c6 0x28f400e839d0752 0x18e40da89db006a)) (q (w 0x33dc3ed865e83d3 0x35b40058ca71b2e 0x11b45a480a71ab6 0x19740f4910b1442) (w 0x6d44ed8035147a 0x29e52788550c72 0x206409e86870bad 0x1e047168018827b))) (q (q (w 0x295c6ea8c0d0e3e 0x99c01a839d10a6 0x2b3451082471432 0x29c5278a9d0f9a) (w 0x664d48b03003a 0x3a143958efb1469 0x18242dd84b30dc6 0x26a45818019148a)) (q (w 0x28f432e8267073a 0x21540da89db006a 0x2a743e68bc1018a 0x6600e80a7149e) (w 0x1c7c52b8b452039 0x288400c881f10a6 0x29c527839d159a 0x46145b28d968033))))))) (q (q (q (q (q (q (w 0x27bc38e8a570ade 0x2d7c40f8853146a 0x6453389a914c6 0xd451e865d073a) (w 0x293c42a81b513b6 0x28d407486388033 0x642ef86070be6 0x6601a8a3d10aa)) (q (w 0x181c30288311469 0x29e00c8035147a 0x342a074c68114ad 0xcf400541b5803a) (w 0x2d242368d5b194e 0x288466e8a1883d3 0x11ec52b8de522d6 0x276c42983cb0926))) (q (q (w 0x3be423490128557 0x26a45e686cb1806 0x27bc3a082ab14ce 0x21544188a35152e) (w 0xd451e801d073a 0x295c10180d50032 0xaae05389db10a6 0x42f45e68a8f13dd)) (q (w 0x207c42a8831146a 0xc5e01a8a3d0fe6 0x300c0c982c904d9 0x20c400883a50756) (w 0x564510910b1432 0x45ac42a83d507a2 0x2adc43b80c91bca 0x295c15583171366)))) (q (q (q (w 0x276c06a820310a6 0x51400e839d0796 0x28f400c87f30db2 0x3f72008c0a7006a) (w 0x12cc1d48b770496 0x139c2b685091442 0x748a38a451bb2 0x24944d98ab71fea)) (q (w 0xe7405383171362 0xfc85e80110cba 0xf2c164842d146a 0x20c42798493028a) (w 0x64e01a8a3d0032 0x11b40f482250a7d 0xd451e865d028a 0x64c06c81be83d3))) (q (q (w 0x92c52b8a451f8e 0x2ddc617885320ea 0x28d40f48a210752 0x28f43f986d91062) (w 0x269c4bd8011006a 0xc5c4d98ab70192 0x741ce8019014e 0x1204807419390aa)) (q (w 0xd7c3e78e7f1816 0x746cf8e330b96 0x254453f8725014e 0x26cc55b81b5134e) (w 0x20c451a839d179a 0xd451e801910aa 0x240472641bf8326 0xddc12987cd093a))))) (q (q (q (q (w 0x52408e83d507a2 0x25ec39281bf0296 0x740648911134e 0x2f344d98ab7036a) (w 0x28d401d8193073a 0x28f400c88551062 0x469c50c414b806a 0x182482990db14e2)) (q (w 0x6d632e87f30b0e 0x139c284803f0295 0x2adc49281b5148a 0x2f3439289b31362) (w 0x44053801d073a 0x6442a8831146a 0x18e2053c035147a 0x215441880a71806))) (q (q (w 0x29e01a8a3d0032 0x214c0a5ca6514ad 0x6425984d7014e 0x2ffa053c035147a) (w 0x442c62c83a90e4a 0x7431c87e70fe6 0x29c75284f1146a 0x20c4008865d0fe6)) (q (w 0xd451e801910aa 0x27bc3a086f4836b 0xf5481886cf0496 0x1fcc00e80c51ab6) (w 0x4401a8a3d0032 0x21220c9c0a70326 0x17042bc902b0cda 0x254455b88130326)))) (q (q (q (w 0x19cc4d389b31432 0x214c52b8c03179a 0x29c7528a45036a 0x2154418865d146a) (w 0xe7400c87f30022 0x1272008c035147a 0x276a00cc37908fe 0x23dc10640a79b2e)) (q (w 0x13c20c9c39d156e 0x6d62078edd0b8a 0x3fa20dfc05517a5 0x185c8cb41e994d2) (w 0x17cc08f8dd6841b 0x1a843528dea84db 0x1d1a155c7e10fa6 0xc5e3dc87b3170e))) (q (q (w 0x28d216ec2dd20b1 0x20642ce433d8c0e 0x8e61ad823886ef 0x3f321adc7f51541) (w 0x11bc6a043798fea 0x10f640a8a4a885b 0xb82122c3c30489 0x106c7c242e1820e)) (q (w 0x9fe7fa827e889b 0x332a22cc7f71eed 0x1cfc49d445b8776 0x11ee366877488db) (w 0x393a1c5c15b0715 0x74741447f9fae 0x14fe3fb90dc89b3 0x274a2b6c7d52111)))))) (q (q (q (q (q (w 0xe84094459d8fae 0xe861ca89448253 0x321206dc5fd01b5 0x1fd452645cb820e) (w 0x19163a091588c73 0x44aa32ec7331ce1 0x18648c5465f8c36 0xcee231833a8ce7)) (q (w 0x222340c80d2075 0xe7c87140899462 0x1dd61418c748d0b 0x27b20aec74102b9) (w 0x1b2c39a416182c2 0x21262118fb68e6b 0x2c8a45dc2771ffd 0x1fcc748493b8fea))) (q (q (w 0x256e30c8d04928b 0x30a24b3c8351505 0xed41b249698b16 0x274e3ff8bcc86cb) (w 0x2f5a518c8012055 0x162c8af4a4b8c0e 0x29963f19168949b 0x44e217dc74105f5)) (q (w 0x106c85a4a698fde 0x12363fb848c9507 0x361a3a9c61b0ea5 0x1b1c1824a978d96) (w 0x1b1e3fb8c1e860b 0x100254ec41d1715 0x20245464401901a 0x24ce40b8932951b)))) (q (q (q (w 0x235a166c80d0599 0x3bec89448299052 0x2a861d78dcc91af 0x28a2591c64d1bf9) (w 0x1c8c7fc4a299e12 0x179e2f38aa6965f 0x3552553c8031e99 0x1cc470e46078c0e)) (q (w 0x2d963998e9c9693 0x38b2568c80b15a1 0xe748d04b779012 0x4de09b89d69717) (w 0x2d201bc359006d 0x7640eb40b58232 0x75e0ad8ed88233 0x367a0ecc7f315bd))) (q (q (w 0x17cc1c949d79012 0x1b5636a8ef08727 0x2c256fc7f52175 0x17e422240b18bf6) (w 0x270e40389c2888b 0x18a2545c5311515 0x201448146299012 0x23601a808c9207)) (q (w 0x23b25e0c7f51cf9 0x20341fa48ed8bfe 0x9b6406826c87eb 0x1d2a5e6c61921f1) (w 0x1ca46e4474b9012 0x2f5e3fb8fea97a7 0x456a5fec4571a65 0x203427548099012))))) (q (q (q (q (w 0x2036398888a89d7 0x44d205dc0bd0175 0x115c62740bd87f6 0x10e130804287f7) (w 0x1d8a2b8d18f0ae1 0x115c0d9476388ae 0x1e4e2fe87928367 0x295a445c60b1579)) (q (w 0x20b452b48139026 0x20be4178a56905b 0x295a407c80f14ad 0x1e3c52b4abd9b0a) (w 0x1e5e3cb8a568f1f 0x295a3cec79d14ad 0x1a2c52b46918d22 0x1e6e3cd8a568d17))) (q (q (w 0x295a3ccc79914ad 0x212c52b46898d12 0x211e4238a569097 0x1a52422c84514ad) (w 0x20dc3cf4695906e 0x206e41b881a8f3f 0x276a0c3c18713b5 0x6e44ed41898312)) (q (w 0x60e0c189da8373 0x276a0c2c18513b5 0x62c4ed41c18382 0x1ce03989da8317) (w 0x276a03ac07513b5 0x3dc4ed406d80da 0x3be07789da81ef 0x276a078c0f113b5)))) (q (q (q (w 0x119c4ed447188e2 0x87e10f89da88cf 0x276a10ec21d13b5 0x7144ed42238446) (w 0x70e0e189da838b 0x276a081c10313b5 0x1c44ed40f581ea 0x71e0e389da80e3)) (q (w 0x276a035c06b13b5 0x195c4ed42138426 0x89611289da8caf 0x276a10ac21513b5) (w 0x7344ed447588ea 0x72e0e589da839b 0x276a0e7c1cf13b5 0x66c08641c98392))) (q (q (w 0x65e0cd8196821b 0x1da0cac19b0329 0x66c03d40778336 0x1f60cd807c80f7) (w 0x42a332c19b0cc9 0x66c23c410b8336 0x8c60cd823088f3 0x8ca333c19b0ccd)) (q (w 0x66c23b42338336 0x11de3a38abc8337 0x3a45c38c370995 0x46143a286b303da) (w 0x1f4c52e48378ade 0x1e5c04349db8faa 0x2af43608b7694af 0x11dc3de4bff8f02)))))))))) (q (q (q (w 0x11de30a86a50f72 0x167a352c797108d 0x1dcc6de4aeb95d6 0x30365c390fe9807) (w 0x1adc8738215010d 0x30a63448086983f 0x13c2615c0070215 0x1e64422871b1906)) (q (w 0x3d40bb4c378da2 0x36945ec4c4f809e 0x212a2fec5fd007e 0x16e46f44bd98f02) (w 0x17c462245b98b0e 0x31666938c50988b 0x31d607c90010b75 0x2be2642cff715f1))) (q (q (w 0x29d474f4af98caa 0x3e46944a7584c2 0x3e480085bc991b 0x1ce48be4ca38c2e) (w 0x29bc5b483d2994f 0x1ac0e74b6994ce 0x320c4458baa839f 0x32c62c386090c6e)) (q (w 0x15da659cabd1f71 0x87c258409b8136 0x32fe1cf8cbb884a 0x193c03384b7111d) (w 0x64f8eda 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,513166082437292778762465653930821398372387),(1,222653386473476),(8,4362510361),(9,60480052191273),(10,272377942209205329481682984984),(12,96716463916148332607905824),(13,257522057164194992526507319301),(14,4362575925),(18,71334740861516989435388037),(26,5704785945),(27,38085258972453684080091166),(32,54503702640835042062978554688285376516),(33,421999318527433381537781990646886460227588),(35,65289853400915678338359429),(42,1031449123533430937),(43,70125113921492577663877265),(52,79724056453164),(53,79724055724060),(54,112709673787420),(55,507614962566603453970093580332),(56,77524495597596),(57,112709405286428),(58,112709404557340),(59,918813498284212253),(60,918813498284212269),(61,918813498283499549),(62,918811848412078109),(63,2361403943108284235792),(68,124255954870313),(69,217903743264660562530653118484),(70,215427258723198010165697937433),(73,14610042008051426533401),(74,933438224939442465862746030097),(75,1062181872851422762905601449992),(77,941364485729394785),(78,756693258285949060),(81,1107991623823188149),(83,95668316930076),(88,102763048585289166102274068),(90,292180448849430019954954149907),(92,9003002016999425663123),(93,59487334344218904820009654034025472098),(94,519992334797597210414073269576043617116183),(96,1062975419631140960),(100,1387141674135920659),(109,12544200348022356516869),(111,14648101936199520034845),(116,122610244370528),(119,99515802738716),(120,117107988783132),(122,84122639835164),(123,99516071190556),(124,117108257234972),(128,8449568168489088360492),(129,117107988668444),(130,117110136283164),(132,6641512495602214141981),(133,7822104116319625445405),(134,954862087250812957),(136,11363649245956488470569),(138,17946403570428333224464582416668008473),(140,103374594954741094015049759),(146,16321753078515690612342788),(147,6288235307460345269194200354848786),(148,129755862343825),(149,33234614855291837218351555659726741636),(155,9113520335360544202899),(158,7969961829223414095968),(161,527426234952074045781106040964),(163,73751596286481078164856964),(165,16845996158),(166,732891938611960216696983330839),(167,148568824826174063128862687240),(173,106115154387097),(174,1031424931324518553),(176,900820541056557159),(178,109961968525449),(185,534850550051423518200377278596),(186,7969822190145161552008),(193,87421577486364),(194,102815008776220),(195,102814740275228),(196,120406926319644),(197,120409073868828),(198,9224218816400736805008),(201,1072082068140118048554359242776),(202,981871590588432413),(203,981886983952621597),(204,981886983952621701),(205,864795044786577437),(215,386578382959300113187698798991781612724244),(216,25942869597533353661171181106715396557194116964356),(217,17614360282431007803802349858273337364),(218,8449509606301105332326),(219,1031445266718949448),(220,88521089064988),(221,8449514115398290841644),(222,31133566412665653314379817),(223,1031441426146467993),(224,121508719714332),(225,88520686411804),(226,121508719665180),(227,121508719599644),(228,6936696432327499284508),(229,8117288053044910587932),(230,8117414157133414563868),(231,66497856775236931906011164),(232,619043772456574327831085334630),(233,8117414157133011845148),(235,8449509611799603126368),(236,70126147119328881762574380),(237,4381532849058733664330256722583684),(238,4645219032813786020883967240478761),(239,52174369200956177065852290730133962756),(242,3800412115392084123673),(243,8701393906630612214259998047576086),(244,13909092758696585568276),(247,75566055071195379098968215),(252,84628054247696038992486420),(259,69218862355207165412843616),(262,8117526766917120106592),(263,29016581061176261829951504),(264,419265763121656381521395675806344688345124),(265,106113677910044),(266,88521357131804),(268,88521357598816),(269,106113677910112),(270,88520954880028),(271,106113677860892),(272,4077180324432435598404958967734317),(273,106113677795356),(274,88520417607708),(275,106113677393948),(277,88520954880096),(278,106113677860960),(279,106113677795424),(280,7084274890716094791709),(281,5940563244048148340765),(284,1324114368425951271),(285,130869835760325128897200163),(288,619044375517414482605505691751),(289,75566940623001156505100451),(290,124806919282851),(291,11363649248705267540013),(294,89464347776934416151158801),(310,124825428221363991295082521),(311,7859155248047731818540),(312,70124486732194070666453036),(314,99516876611628),(315,125905155678252),(317,99517145063468),(318,4706063786954326470568547907051564),(319,135805055344684),(323,65289853477492267045396524),(324,125906229436460),(325,125905155432492),(327,6641584561993418833965),(328,1026919682362613805),(329,1026913085091373101),(330,4706083584322330994627046051708973),(331,1126003273486491802),(341,611611296406903128170872504416),(343,92919941062758),(345,96218610196582),(346,100616656707686),(348,96218475946086),(349,100616522457190),(350,100617059360870),(352,783718705347706983),(353,819747502366670951),(354,819750800968704103),(355,819750800901554279),(358,31737512881189049751379993),(360,60755643703090422297460832),(366,100067437764773),(368,959367338091946117),(369,59485042114987792789856810694053347332),(370,7121235925710293500000),(371,65288230010875998232559764),(372,883922437347187605057835679766),(374,33549683922831348083081220),(375,990910676015915104),(381,8449424030210529992807),(382,574459795531526292528778248295),(386,126941712551537639015440429),(387,27203635112165480195047428),(389,869295895300276268),(390,3501383071578177811993991674164262495066538013),(391,96218744381484),(392,102816082649132),(393,129204361715756),(394,102815814148140),(395,71939794157208304476209255),(397,71032730632417732812112035),(399,129205234262179),(400,1053937981793255469),(401,1053944579064422445),(403,98960140623917),(409,28683330100590361112347419116522316636333254246404),(412,257522056795314166893839196185),(413,106115422920873),(414,13422501913),(415,3800421132487614603289),(416,130304812867628),(417,130304812818476),(418,130304812621868),(419,6936768498718703976492),(420,8707709976289287110700),(421,8707655929794820931628),(422,8707709976289286914092),(423,8707709976288884260908),(425,10994736876432382058530),(427,8449568162993476640921),(429,1031424932129874068),(430,1004359347591594057),(432,131398552182825),(433,130870278536229392593797158),(434,124825317383255969222696995),(436,131403519107230),(437,6493974569610130817120),(443,118209849516179),(444,1031424932129742981),(447,26599061526401721494249513),(450,56826413392393993112879148),(451,106114751782956),(452,11879702572),(453,8560190076241860485289),(456,106114751733804),(457,3837314614587719827481),(458,11879653420),(459,106114751537196),(460,9003042552144851132460),(461,11879456812),(462,974901),(464,125908041408556),(475,477901980746452708171297759273),(499,846777897163456660),(504,69217792367483099657945190),(506,1022566885453503855631052095510),(507,108202661276641798750887959),(509,6368991071057130167259431679688708),(510,1396149973036613654),(512,11437373174605322534943),(514,255046175757377596626382954532),(515,7121285486197787639852),(519,100616656592982),(533,4320628671379120338306127640068140),(534,869294244153565228),(535,11584834534455803985946),(538,11585001168741595570202),(540,52177837646502966409797950340929347605),(541,486445391383560228),(542,968384431072108646),(543,103366643761306),(546,1032472521720003615055436611609),(547,1044956624216236208),(550,869295344537821337),(551,102258943959085),(556,990910129817165977),(557,959382731657486380),(560,14610109570293113913372),(562,106115557187628),(563,106115557187612),(564,1044961022799683789),(565,103916399665180),(566,125907840344228),(567,106115557138476),(568,106115557138460),(569,106115556016156),(570,103915995889692),(571,4787213234525329643263960667897952),(572,851282596234371101),(573,1058471820808724524),(575,8117540287061851127940),(578,1053963823135424608),(582,959372835649953836),(583,1031430430157873305),(584,221505006782052518720837757383968545600017609749938194),(586,11363464595622852796441),(589,1031441426146467884),(613,1053962173867958469),(615,8449433037409784758374),(620,1387144423049437220),(621,1044961021389742124),(625,1026937276964839561),(629,7646686324320866824156624250544153),(631,118210990497894),(633,13423403111),(634,14362927207),(636,32644834507274264206811172),(638,869295893756715104),(642,31133566489232894897692717),(645,106115556130860),(647,465546823864372793967988000721574549979223),(648,869294244153262124),(649,1071986467176767664),(651,604185167217784900915444359316),(653,604185167070210948325566480521),(661,4828678967348492693808195167154765567896133668),(662,619041959436878880845826687143),(669,12544182333624451440660),(671,8117540287063797440674),(673,126941195970631135958433804),(680,116561655931021),(689,114912724066400),(692,14027432032),(693,217895582830901704302031716372),(694,138004078862523),(695,14027399264),(696,513179209902563516877869396443401156223061),(697,1062977068898721937),(698,14026940512),(699,941364485729419361),(706,27204004159657835187290116),(711,9076770979995400216723),(712,75566940623001157109194899),(713,402911604487639949898563575517626958413828),(716,107598235323379625314517013),(717,255046176753636891193059483689),(718,8375812720143709413478),(722,7221379649562506696173298448048133),(725,69219120699707185345888404),(732,604186376438783949220636958920),(733,990910679573102740),(737,10330559516384881221640),(739,124824837894019089818902553),(741,8707894644215914078341),(743,122610110759111),(746,999917878962077846),(749,125907236102188),(752,12544222867120810532893),(753,302088503152122026567689191444),(755,12581071318170431037465),(756,7261949420227588158694346490978342),(758,84628386433217747979804692),(762,3726679198787327926308),(766,84627943648301887720202260),(769,29319144589005041095122969),(771,32644723700693638750437401),(772,119311441764448),(775,119311441666144),(776,119311441272928),(778,119311307448416),(779,119311307055200),(781,119310501748832),(782,977398781111894113),(784,977398780306587745),(785,977397680794959969),(788,1022569605905550898165438816306),(790,126941712488478997090025498),(795,16577650814),(796,8449455562006669238405),(798,609140252142318295131740078227),(799,9076897086833958805682),(802,1099007517064077481),(805,1044961021390094432),(807,1052279562348547183656856559645),(809,3911142140323983622172),(810,121510733455456),(811,121510732496924),(812,14228324417),(813,121510330736736),(814,129207985897574),(815,7933005281335362920544),(816,7646725943238417530594296628322328),(817,995415378645057633),(818,121510262743069),(819,995415378107310109),(820,325349159708378895057096490936897555447904),(821,1099004218328064201),(823,1062978718166024294),(824,824258248953741414),(825,7859218286896569565317),(828,1396176911071617071),(831,122610245099616),(832,12617996333166656675859),(833,122610244640864),(834,1062960025931423840),(835,122609976205408),(836,122606217838688),(837,122610245099646),(839,869294244489273440),(840,122609976205438),(841,1004422578033639521),(842,1004422578033639551),(843,130857253314761),(844,128657693253728),(847,122610379333728),(848,122610379268192),(849,122610378874976),(850,137455463686270),(851,122610110439520),(852,122609573568608),(853,121510599204960),(854,121510598811744),(855,121510061940832),(856,119311038685280),(857,999920078052524128),(858,4706086069572359507212711395901536),(859,999920078052130912),(860,999920077515260000),(861,999917878492004448),(862,990910679237263456),(867,66498779274588898083373100),(868,65289927228429318027944084),(869,15369789542),(872,15772442726),(873,15235047526),(874,5071186779642752109867098759782503),(875,125359560679527),(877,102762568938416952952135700),(889,8449509609049883983916),(892,1062977070777794724),(893,8375637053915691892838),(894,1031442519617773607),(895,463926292795432998),(900,905319193217540233),(901,128106460668006),(902,131404995551334),(903,135803042062438),(904,9076870068534930620518),(905,9076870068534930358374),(906,1071984267951915110),(907,9076843043636752203878),(908,1396149973036736534),(909,9076870065234516426854),(919,51509978307092269850572739081467461636),(921,15638241382),(922,9003042542797995417702),(923,128108473950310),(924,15638012006),(925,15637749862),(926,60755311598653848641806438),(931,1049464070926041191),(933,7646780412902451459828877739335753),(934,15237542090670196015154),(935,1031444725486919776),(937,999909629873037408),(945,52174673550995853722001449922404261904),(946,609140252474319156062939545763),(953,15906725932),(954,8449514108801690968217),(956,869294245697232992),(957,15906480172),(958,130307497500716),(959,130307430506541),(962,1612349146651205702),(966,16040943718),(967,16040943742),(969,421999322097139948265497162241276593381401),(970,16040452198),(971,16040452222),(972,131407411134566),(973,131407411535998),(974,131403384602726),(975,1076488965479981159),(987,71939794175218854493814921),(993,35667148984237849472958489),(996,905332388095271008),(1000,12581228962302216781874),(1020,3726625148993857298457),(1028,7646725943238417602669485000040513),(1030,49183180312028507539387515983102156816),(1031,16576921702),(1032,3837305605739063255065),(1033,16577388670),(1034,16577650790),(1035,16577388646),(1037,1112506767919538279),(1038,10921269720586299711496),(1040,89464348029142593159110664),(1042,841837614647162787488694763540),(1044,124825649640847370432765997),(1046,16846250110),(1047,16846119038),(1048,125908377215072),(1051,4807475834972584935293668211802208),(1057,1107991623487627430),(1058,1126035162746568830),(1059,137455464202366),(1060,7969808684294551576709),(1061,15973728382),(1062,463922444504809545),(1063,13208332681419566948390),(1067,8449437547608025669768),(1068,20942943166926939699011218037539565487110533969535262878048274),(1069,216056316706820),(1070,1031441426146468003),(1071,218255339962372),(1072,220454363217924),(1073,604172774547398091968487817364),(1074,126033025614159698469126149),(1075,224852409729028),(1076,224853215133712),(1077,135255903658110),(1078,31435797948646748888268820),(1079,3449141),(1080,3481897),(1081,3514653),(1082,3542139695506580029456),(1083,3547417),(1086,968375087236792473),(1087,963858841145106578),(1088,215507366297616),(1089,15237393441090730926099),(1090,25993897577256564964868112),(1091,990902431893364832),(1092,8117553798958835507296),(1093,9076798001594171465878),(1094,126034501605920164077404172),(1096,14499546213186808733714),(1099,3252503),(1100,94019519832167),(1101,16442490932),(1103,8449568162992671047782),(1105,3514649),(1106,84628386370166254490329113),(1108,38085074460002242498494494),(1109,267426484283500693791774654500),(1110,3547421),(1111,130568489947322884614144026),(1112,25692736069540179337207812),(1113,126034243351505880654127133),(1114,126035018195834416413818922),(1115,130568490019389275818967082),(1116,881506399244266231986502672420),(1117,8449433042359063699500),(1118,3252519),(1121,75566940623001156840759443),(1122,294034540509158277070653126133723999551524),(1124,3547433),(1125,3186987),(1126,14610298713230186733602),(1127,11363649259700249534493),(1129,3481901),(1130,3547437),(1131,8412683682045311631456),(1132,32704556153697492603533131002793633204890478346265),(1133,869297544768987180),(1134,69218973125745250625986708),(1135,3350833),(1137,11437445232199628939305),(1138,228706338275416),(1141,113944653095951862753304596),(1142,292185284737243469905697939481),(1144,3449143),(1147,3547447),(1148,3383611),(1149,3416379),(1151,3547451),(1152,108203214755541699262930991),(1153,1022576859681883557470640087078),(1154,11363433064927097757721),(1155,29319144620534637137338409),(1156,950371684984594581),(1157,534854781291855219797137703048),(1158,968374537346687123),(1160,3547457),(1161,3187055),(1163,3219781),(1166,121510330736668),(1169,180877582467160),(1170,3514697),(1172,12953460894),(1173,1769974583719051309),(1174,117658147291287),(1175,89464347790447414392070149),(1176,7969961828124573704288),(1177,6789226075724264374374),(1178,3481959),(1179,124828933210828237672472661),(1180,8215217717723365528774725096161300),(1181,9224480048271284674723),(1184,29017208385583305726230532),(1185,8744815142966182453426),(1186,8449568162991462678572),(1188,292185284737256998297772924948),(1190,3514709),(1192,3383639),(1193,31434764804860238193000473),(1195,15906586668),(1196,314467297569306890674326806566),(1197,8560320691627378516121),(1198,990909029164671124),(1199,1130522268021661844),(1200,9002880406064719110292),(1203,9076897086833690108051),(1204,65289853472986468395065491),(1205,3514721),(1206,2576083923407506437765246639874068),(1208,1099008066819752038),(1209,3449189),(1210,2190757759251544686370865824809028),(1213,3383655),(1215,959369535638675603),(1216,310373412108430551338146010648559171608724),(1217,8707894651364685938852),(1218,11363442076524398977029),(1219,135802304028826),(1220,6652887872659338177943479205044241),(1223,8117540282665146777696),(1224,869298094457823392),(1227,7859155248047396642860),(1230,120409141239955),(1231,1130506872711053460),(1232,9003078578194030895252),(1233,7121235930105386532904),(1234,218256615301124),(1237,3449209),(1238,8449478081654275063852),(1242,959372835784400924),(1243,7933059316282608001171),(1244,8449599694789079015520),(1245,3383679),(1246,7416383839136856023180),(1249,767587508751158565484297076774),(1250,105563317854232),(1253,117661167190105),(1255,117110136389781),(1257,206715098832921),(1258,1693418337856053321),(1259,1022569908321459731210250272790),(1260,130870020457456594485321764),(1261,16443490430),(1262,1071984266475348105),(1263,1022641234502095135462077472793),(1264,35561149218651181134845172021163638829),(1265,11364032074464669016093),(1270,109962437927015),(1272,138001058816166),(1273,8781713139110066520108),(1274,562203297226368351743966718439428549238806),(1275,131403116503085),(1276,564565040335286340711240327213),(1277,574473397570472579474476269700),(1278,31132976130364993710759965),(1279,767579046048907176074101030950),(1280,824258248282677313),(1282,14362771575),(1284,1107986125795041430),(1285,102266795630643),(1288,534855083855356024229456904294),(1289,905316444572622988),(1291,8560320691627378516131),(1293,869298094457921632),(1294,4685936913866316767273),(1297,7221072669752793914038463840911396),(1298,103370500061300551664197717),(1299,1265576372383326249),(1300,534854479650705149092980662420),(1302,116561655046169),(1303,564565645536151493112904228960),(1304,12618036868861838114889),(1305,11363464595622852927529),(1307,1071974371340607590),(1308,8560320698775345209508),(1309,8781713156154846675041),(1311,130857723297937),(1312,7379152539778986352665),(1313,14362271847),(1315,7416419872882415575084),(1316,11363577191111095255069),(1317,10330505466592283009044),(1318,68916889244805178124820576),(1320,70125372252478500045627436),(1321,115460643593078191449555006),(1322,842273747377504358),(1323,131402243899518),(1324,102816350879876),(1325,117657945514073),(1326,137455464071294),(1327,8707705475438841454636),(1328,693304759422878855196909445140),(1329,1693418337855938585),(1330,65289927250954464466985112),(1331,3416373),(1332,73752924555641026247819410),(1333,1693418338057461785),(1334,3911115109376611991556),(1335,3416405),(1336,1387141674270367764),(1337,3481957),(1338,267426484283500700389649825833),(1339,37178453918299658996064292),(1340,1697253593662491852804),(1341,47189459978138878384724701075998933008),(1342,8707894628271988703377),(1343,3383607),(1344,2941285),(1345,869298094457692256),(1346,106115020169260),(1347,3088695),(1348,84628386433234242399084569),(1349,71334777741484991117131820),(1350,108202919603130170765549609),(1351,1099004214502015020),(1352,1044961022799421484),(1353,106115490054240),(1354,3726638649896664899604),(1355,1099009166331715686),(1356,900812295524974729),(1357,100067035111527),(1358,65288746551240207293907040),(1359,11363464594523139973161),(1360,11437512786194039496742),(1361,70125409069397757016703121),(1362,4828678943751653043220439213687511945685704724),(1363,32644723754743981238755369),(1364,60755311598652749063069798),(1365,15237560108916392214578),(1366,9003002018649833939091),(1367,8080642292567367745632),(1368,8191322759758202986592),(1369,125357748199465),(1370,4624931672357409889326385618821216),(1371,3547445),(1372,8191345281055680061594),(1373,84628054382817221684649992),(1374,16040050790),(1375,41542837540674451530038806990527070304),(1376,8671001156069300281388),(1377,1108011414159958118),(1378,959370087072440467),(1379,9076770979996407218326),(1380,6789226070776260657254),(1381,3911115109377417396240),(1382,1387164214527172653),(1383,1103488024128643116),(1384,255037713276658311368978759705),(1385,604184865318240770250125680773),(1386,1071984268623225001),(1387,16443154516),(1388,69218419556781605782618156),(1389,1071986469257093289),(1390,12544222866020157857812),(1391,4706086072897311371058759033307300),(1392,1603338098971279396),(1393,13134568225872584286281),(1394,468424944620576788),(1395,35667148997762394196836372),(1396,8560118012049812946988),(1397,35667149015778442175201348),(1398,1031425481080111148),(1399,9224218816401341014060),(1400,534855083523274103454310801556),(1401,9002853380617388851244),(1402,12544177830023884120084),(1403,1531271707766587412),(1404,9002997515050206527584),(1405,1031427681110368419),(1406,102258675392541),(1407,9002857885867424686243),(1408,35667149038294789903327252),(1409,3416421),(1410,106114751733918),(1411,126033911292098154500366356),(1412,8560158545546373832840),(1413,5071211541165059937815837818896562),(1414,101167352037526),(1415,869295345141883030),(1416,1396149973036736550),(1417,1071986465028489260),(1418,968380035307593881),(1419,1387138925356941332),(1420,35667148984234000980934681),(1421,611599205820410789887447711896),(1422,8560320698775009566884),(1423,12550824068),(1424,106115422937269),(1425,85837312243827926678839308),(1426,7933059333877948137574),(1427,9076757451603191341205),(1428,3088681),(1429,1031423831812808851),(1430,8154438267813982765152),(1431,31133566403660103058563113),(1432,9002857884216949112876),(1433,38386530984999625062400029),(1434,1058449279075934252),(1435,98960409075757),(1436,11879563308),(1437,1107988325019869334),(1438,6789226070776260771984),(1439,8560118009301034098824),(1440,13135104154777997049892),(1441,3800484190580187258921),(1442,16845856894),(1443,567041827846159142921621119124),(1444,35666890729827963559452697),(1445,131403116462125),(1446,75566940623001156505215139),(1447,1531341526754951188),(1448,1130529414847176891),(1449,1062977070777671843),(1450,31133566426172603503026196),(1451,968375087236792470),(1452,8707908163813708046537),(1453,8560158546095726952584),(1454,89464311009550906924777497),(1455,1693408991134523433),(1456,75566940582470409327886514),(1457,1396185707433091094),(1458,73753145997634154232348774),(1459,94905362591999278646181930),(1460,126033763704625419623104532),(1461,484580203336479633740105084101842656444420),(1462,11363649242107526488089),(1463,103367511432038939215175702),(1464,4624924244112600568754731773853849),(1465,846818388839539144148914872342),(1466,1603340847884836900),(1467,495452590436966473),(1468,7933045818130055766118),(1469,73752592536779443454714057),(1470,8781681621609257156710),(1471,8560248627436069265541),(1472,8449581680390569140357),(1473,8707921674611717644457),(1474,1099007517265797316),(1475,11879653534),(1476,122608030015634),(1477,3984951630217771130905),(1478,1108014716520284262),(1479,604183655912936430039030988937),(1480,8560320698775009304709),(1481,1031441426146426982),(1482,8449581680390569566304),(1483,446491011316805195399534578862154670743560),(1484,846786653429897554816791928851),(1485,8449478083303542390937),(1486,869291496448458905),(1487,9076766475296261193824),(1488,8117553798962057125984),(1489,3837319117087701352484),(1490,7261835529744121383076156460572708),(1491,869297544097431596),(1492,89464311135655545251635236),(1493,8191327264458147430550),(1494,1693410641006108727),(1495,11437445230550093021225),(1496,1031442525658071142),(1497,7971828866552503242797710313955362),(1498,1387141124380270633),(1499,75566202622626670157643878),(1500,119859250946199),(1501,7859263336088996159640),(1502,32644797613785566025162777),(1503,11437512782895236112425),(1504,4706086072897495897044092261384356),(1505,56826413396897592673140780),(1506,8154384221869138329644),(1507,1107986675685204131),(1508,1062963874758991916),(1509,869295894964846688),(1510,574471583702078268170074005600),(1511,206715098931273),(1512,26296424243129542303260697),(1513,732891635790272556924393431063),(1514,9261328500421825994916),(1515,39383004309275765649627078342993133716),(1516,14899200111),(1517,129756332163183),(1518,89464348038156389416509448),(1519,11364032118995359801380),(1520,106393699810843989130215456),(1521,3837319117087701278755),(1522,102762421346442267177754644),(1523,100066363891861),(1524,10957762314144546209800),(1525,106114751643692),(1526,968375087236694163),(1527,8449455562006669197356),(1528,8449478083853298319529),(1529,828762948696875110),(1530,226507315019864),(1531,170981977817176),(1532,109961364119641),(1533,9261296970277437530260),(1534,777464730353653584870536093709),(1535,1076429586952806473),(1536,7859159753297432559769),(1537,1071985917890379820),(1538,1112510068736827588),(1539,7121289982101303795756),(1540,1387210943368503321),(1541,11437373172956055093273),(1542,1071971074013733022),(1543,126033911292098154030465044),(1544,11363649243207575085076),(1545,16624427273292065200537604),(1546,12544339963460102823956),(1547,3800475185030400983044),(1548,869298093518168160),(1549,534854479392446216914869461094),(1550,1044961020786155564),(1551,8191345279403995955228),(1552,1058449279075934362),(1553,381156796218863712594284294307411040403481),(1554,7932901677101242024083),(1555,812120101421584147896101838865),(1556,1004398384079945824),(1557,7822153657564995403805),(1558,1396146124611698710),(1559,1387144423317872660),(1560,217895582757101217208311382024),(1561,32644797613767974040444964),(1562,106115422920857),(1563,619044377251466962980691558496),(1564,128654337433645),(1565,869294245227429932),(1566,227807566732857313112256561172),(1567,534850550051423522048869318800),(1568,604184865318429938479321849900),(1569,905329639316308121),(1570,84628017435285878737109000),(1571,103367511454560235954036806),(1572,213857293451268),(1573,9002880403315805683756),(1574,134701919838310),(1575,65289410679057909309022236),(1576,1126003273486327852),(1577,7221003337553774560498457678463020),(1578,75566866754954021060403378),(1579,106115221495968),(1580,1126002722118926364),(1581,31435465907253421579608084),(1582,986391685037965340),(1583,10921215660898096848934),(1584,103367511405016791560798230),(1585,9002997513396912554080),(1586,1026913077574344741),(1587,1031427131152957484),(1588,8560284664479895593158),(1589,9076793500193768792262),(1590,131407546130650),(1591,1044956624216260784),(1592,9076626847213796319401),(1593,6752323570481449033864),(1594,7969952814325564178460),(1595,1044961019644944517),(1596,8560320691627646812204),(1597,9076798002144061104275),(1598,15237582595026074394666),(1599,100059920719931),(1600,3726638652645578285097),(1601,122609975935072),(1602,9002997515050206527516),(1603,995415378645057565),(1604,106115489988641),(1605,729667262273962068),(1606,9003002018100078125084),(1607,106115422748716),(1608,130855642210348),(1609,14362787959),(1610,995415926790119602),(1611,11437445230550093045801),(1612,589386341256043423616385643722413902561284),(1613,71335294322379397130362976),(1614,40878527726902943940413098003691544612),(1615,105557210341421),(1616,38387305910397901178519568),(1617,9002970490149880463388),(1618,13134550210373220933668),(1619,1071986467175972960),(1620,1044961020786016300),(1621,130856716443824),(1622,12544200349122673483801),(1623,8449455549359735218220),(1624,968391027940376672),(1625,891805646093008998),(1626,1107986125795041427),(1627,60755311598650549368684640),(1628,8191327264457341984921),(1629,7121289985950198472732),(1630,106114550341785),(1631,869298093518168092),(1632,7932928714643804110992),(1634,66498890031614534005981228),(1635,66195256380948201331654803),(1636,1067482316921069746),(1638,1031427680908894356),(1639,574473397053909695618212077732),(1640,1693418336983523369),(1641,8707894651364685422636),(1642,8449410519962276364451),(1643,13909331477518141128740),(1644,89464311009554755215458329),(1645,71937986142083756294193196),(1648,9002880402215488741524),(1649,8781695138458540515430),(1650,886420382720331309042683936869),(1651,58337607591931671437574188),(1652,84628054184644544429211665),(1653,125906228920364),(1654,51511966255614090670908775577913057330),(1655,124824727087445609443172371),(1656,13872483023717459632153),(1657,15301681193),(1658,117659959255191),(1659,9224218816401005469740),(1660,1396185707433091110),(1661,89464237222574612355031048),(1662,604184865318429938479321612420),(1663,62870636617056572025176197),(1664,9002857885867424636972),(1665,1062975421309165769),(1667,314463369556517323107945578504),(1668,16624242828369326241873924),(1670,126033652970105136648265733),(1671,7859263338287885090860),(1672,954878033189175392),(1673,99517815996548),(1674,810740302977589293),(1675,11363577188362316300313),(1676,94904624722236330264117290),(1677,9003002018100078084192),(1678,742796666782169733297973993489),(1679,89464348029135995418124293),(1680,124825391170226766032961571),(1681,46524764840704485379734106967984250900),(1682,84628386437713650757304337),(1683,103916398542876),(1685,487335863019468834027238653766407148609561),(1686,812120101421584147895967686673),(1687,1031423831812890668),(1688,73753035317191153861173381),(1690,963857191877664917),(1691,1387190602403561508),(1692,4828446213876116401538299106672057831812964360),(1693,107598382910851810972770345),(1694,959369537114906668),(1695,13134568225872584024105),(1697,7221379648655221950059385349939220),(1698,64382421166437909583265888),(1699,1693400194034868265),(1700,12544222869320035377172),(1701,7822230224806176006290),(1702,7859182270745813352492),(1703,7971828803990444490275611287429138),(1704,8781713141308351840300),(1705,1022641234502095135462077472788),(1707,10920801276951391404057),(1708,4949358608175768597010310904315948),(1711,13134568226422339739683),(1712,51510160994855627351303945042962546692),(1713,12215287927),(1714,11363577188362718978073),(1715,9003083092240293970125),(1716,1540282755446382614),(1717,84628054184644544429195281),(1719,11437512782895235981337),(1720,94905178124558541550706714),(1721,10920940892388331905032),(1722,8449568162991865798759),(1723,9003074083389556687011),(1724,1126003273486491818),(1725,619026846056127573486665531544),(1726,1783461189653897241),(1727,6287839149721668752245907385352196),(1728,89464347821974261319671843),(1729,402911603513987728995903871717833168855058),(1732,767592042776271838820677640217),(1733,12148170884),(1734,12913288357932669026327),(1735,71333744647242472825593900),(1736,869298094457749657),(1737,1032473428561955796012945842181),(1738,1071984266945257574),(1740,1053963823471042656),(1741,7220795340956863731536012347850756),(1744,4021845121112090124306),(1745,106115489857585),(1747,49183403438341793131292977990675447833),(1748,126035018231857714397929491),(1749,12544195846072802246685),(1750,3800484189480675549225),(1751,13134563722822712401961),(1752,869297544769175596),(1753,1783460091014864912),(1754,703177749821822150881258446868),(1755,12544200349122673451028),(1756,7969961824275611672678),(1757,28412966877252667945926681),(1758,1071986467646193708),(1759,9002853380617724395564),(1760,1032474637598514425730978979908),(1761,604180029024652981778672402476),(1762,609136625364764877852272533606),(1763,584362711161498060632718368812),(1765,51513588684945883987831368965108867097),(1767,1022435876964696212),(1768,64986551989824697419333728),(1769,122608030015637),(1772,7896107283539995852903),(1773,119997251173940307905888301),(1774,12282388612),(1775,1058448727910678691),(1776,534855083855360537176006926472),(1777,7121267469050499432550),(1778,1387141124380139545),(1779,84628054184646193965113349),(1780,604183656060523896177241456840),(1782,73752592536779442850381972),(1783,11363649242107861999621),(1784,487303957775044286251988678992109318160400),(1785,513181702691900304932342930458189138042916),(1786,815249949919035436),(1787,31133234438832368334053396),(1788,574473396648049796948838629472),(1789,8560284665579138719889),(1791,8707854107422362206348),(1792,12544200349672429297683),(1793,7261360160768445546277880891457540),(1794,3837359664329901973529),(1795,1004423125104984160),(1796,1099007517063979172),(1797,619035913221144618189733478546),(1798,292184982358124542765692166180),(1800,8449478083853298245780),(1801,990910679572963476),(1802,9076829517442761146470),(1803,2048741269480400219812491260272662),(1804,84628386437720248095547414),(1805,1107986125795172515),(1807,25691961333322227715874838),(1808,2793783),(1809,14228652184),(1810,11437445226701668032534),(1811,905329638778912864),(1812,2393542227302386202213211216969736),(1813,604186074354943536047022768328),(1815,9002970490153102155909),(1816,604179726793211598816805068946),(1817,1022571721747150195846537592854),(1818,74355727132373219955335271),(1819,9003002018649968648388),(1820,103367511432038939215175750),(1821,89467152236011009591320584),(1822,609131789255712101706524459157),(1823,9002984002601856040981),(1825,65289853454972069885542553),(1826,9003002018649834405909),(1827,68626222931689740055304434475642347575),(1828,8560118005452541960325),(1829,8412670100868289601561),(1832,31133566489239492302782484),(1833,1071984268153323616),(1834,1112507869512106132),(1835,1031449121452834983),(1836,1115663763749165848855449471942660),(1837,14646867932857311076356),(1838,4787228078621724427730910991917100),(1839,31133086752279891898900521),(1840,905332389907341457),(1841,1062975420101042345),(1842,16624611794784794387357705),(1843,31435871731112846156939289),(1844,562187348295793579882683085095202246246438),(1845,128657693253660),(1846,106115490054297),(1847,609131789255712101706524459154),(1849,16624242828372074685399044),(1851,32644797613770723289374765),(1852,2924825),(1853,15975276702193544249352),(1856,1108014716520022118),(1858,4353895527688316682276),(1859,12214247475),(1860,3837337146331765121049),(1861,936845491261218917),(1862,3984960646214125461545),(1863,30528771542542449228791813),(1865,69218936178212807294337126),(1866,8117553799512282366048),(1867,65289853441459620326613142),(1868,1108014714238320742),(1869,869294245227552870),(1871,107598382910851808959569961),(1872,12544240881519320178708),(1873,31435797948630255207292957),(1874,9003002018100078477408),(1875,71335036009419418331635880),(1876,108203214755541699262816303),(1877,7969822189595405746312),(1878,65288746528717261757423752),(1879,101167352012902),(1880,3984965149813752881188),(1881,25390246441303525124358148),(1882,3837377677628094578708),(1883,933438225419107352476956139556),(1884,35667148997742050480013348),(1885,968391031162069145),(1886,7221379650771543236786418746949652),(1887,11363649242107258019859),(1888,71333560175304735185993772),(1889,3837337146331765317661),(1890,3837319117087835594788),(1891,777463219196379063835288641562),(1892,16845996219),(1893,1062977067220852838),(1894,999920078052466784),(1895,1031417234474549380),(1896,125905424130194),(1897,105557210341405),(1898,954846687443263509),(1899,103916399665196),(1901,8449568162992670687328),(1903,959382731389051049),(1904,100617462030438),(1905,7416419880579332604062),(1906,7416419876731041906841),(1907,9076626847213527654544),(1908,1126002722589589636),(1909,1067478471247413351),(1910,1031445275377049801),(1913,1017922379719188582),(1914,8449514110450958409861),(1918,8449545644995675234437),(1919,9003002016999425630355),(1921,869297544702009388),(1922,604183655912936430039030988932),(1923,99517145063570),(1924,7859263336088862007444),(1925,1071986467646480542),(1926,22065110055974098377670681),(1928,954875284611965077),(1929,32040260867454665727688722),(1930,812120101421584147895967424520),(1931,2693490376279687766041),(1932,102762421346442267177754649),(1933,604184865318240770800217137285),(1934,8191345275007225151584),(1935,999917878962077875),(1936,8707894644217054699668),(1937,9076640358562769789097),(1938,574464631308560197744541761668),(1939,6789226075724600008856),(1940,75566940623002805772673187),(1941,102762421305909871135760404),(1942,70125113998062017867710609),(1943,11363433064927097757716),(1944,3394597273063037247507),(1945,619035913221144618189733421202),(1946,107598235323386771469148165),(1947,84628054144112147782877203),(1948,8449581680390569533588),(1949,125906229436562),(1950,84628054391811776824156179),(1951,881478295150072605618696093732),(1952,1693418338057363481),(1953,73751264213560905203613829),(1954,65289927228437015951573145),(1955,99135939067030405934293000),(1956,8449568155845845475372),(1957,9002839869819446394901),(1959,206715098947657),(1960,1067482316853887130),(1961,3579060210200438284317),(1962,819752450236145826),(1963,7859182273494592667801),(1964,2924855),(1965,9076667379610442473622),(1966,130307497607372),(1967,15906676954),(1971,75566866754954021261688934),(1972,8781713130314444120229),(1973,1099007517265797284),(1974,113944653095951862283403284),(1975,824256599484973158),(1976,8707921676259642646630),(1977,1058449279075893423),(1978,3837319117088104030244),(1980,84628386437713650757320721),(1981,12544222869319833788445),(1982,7969898771131109802080),(1983,107606942218116409842016276),(1984,84628054391810127288229896),(1985,11437553330685313736729),(1987,130857454641328),(1988,869297544702009446),(1989,8449599694786998206597),(1990,3800443658184346116116),(1991,891813342875525219),(1992,12544200349672429264915),(1993,102762089264516544363667481),(1994,762603709034301523601597472788),(1995,71335072952453208495915140),(1996,9002857887516893552788),(1997,58337607591929471877439634),(1999,74357498213481072429416550),(2000,544759813796547567840174211168),(2001,1387141124380196893),(2002,463926292661215268),(2003,1572991),(2004,106115489857694),(2005,32644797613770723155132457),(2006,28412966877251568434323481),(2008,11437512780695071825939),(2009,1031430429688012966),(2010,69218973125745250625945753),(2012,1071965574308085862),(2013,15385071002865149583433),(2014,4353918045686252249124),(2015,124826092412243085021896759),(2016,1067481769849749549),(2017,9076798001594171441305),(2018,968391031363125350),(2020,968375087236792486),(2021,9002857885317668741268),(2023,9076626847212990832787),(2024,9002835366218879410324),(2025,100067035119783),(2026,124825317342716425280978979),(2027,117112149655684),(2029,11585127268431583174698),(2031,51509978297187238379037696593942937604),(2032,11437945198284961726519),(2033,103366958029716727928602697),(2034,106115490046105),(2035,1842001386934575125),(2036,11363442076524667445268),(2038,8117526769666704064608),(2039,128657692196892),(2040,8449599696438547783828),(2041,129205166456876),(2042,15906676780),(2043,121510733455388),(2045,1107988325019869207),(2046,16322195845417702990692356),(2048,121510329843740),(2049,70125667490469417988964485),(2050,4827787950300406179649483396931681),(2051,9003002018649834406021),(2052,103367511405016790553763859),(2053,1026932878649893001),(2054,30528623901022121380716589),(2056,73752592536779440232890396),(2058,12214788199),(2059,534850550051491080441796223129),(2060,819750800968704165),(2061,75566940623002805772632166),(2063,1765480330611736622),(2064,88520954478620),(2065,9224241334399477825564),(2066,1126020311822418016),(2067,1387210944174006292),(2068,1572961),(2071,13909313461468149473316),(2072,11363487112520941248532),(2073,125909316288644),(2074,1053968221517553861),(2075,8449437547608159715474),(2076,117661972979867),(2078,8560284664479895593096),(2079,60755311598650549368701024),(2080,7969817698090406273160),(2081,113945095817803035383988232),(2082,1648386740300103743),(2083,604183655912936430039031128212),(2084,13134545706773861965860),(2085,1031442526463664276),(2086,106115154387046),(2087,59155595175988692269867840611656941636),(2088,125357748953229),(2090,11363577188362450542621),(2091,14462634679850527547410),(2093,11437553339481406758953),(2094,534852968530387177594783252633),(2095,819747502366695583),(2096,1031448573777617060),(2097,8191327264457341788313),(2098,9002839869818506780819),(2099,3914970575483541187373877135409196),(2100,215511124738119),(2101,22064925534484117701410825),(2102,9002880403315805683860),(2103,1053962173599522912),(2104,70730351792736313047326816),(2105,9002835366219215044756),(2107,1062975420436652134),(2108,4848070355068280757613172922318951),(2109,126038670552069171094781972),(2110,74357719601438150637248614),(2111,1126003273486475434),(2112,9002857885317668872340),(2113,7932969247040450404496),(2114,10920801280799883427865),(2115,1004420926081728608),(2117,101716972716072),(2118,99516675170332),(2119,122609909063777),(2120,103915996004396),(2121,1531274456680013844),(2122,13134568225872583958569),(2123,12618036868861838139465),(2124,102762421305909871135793181),(2126,7416415375880193605790),(2127,11363649242107862163485),(2128,4353791929502516191257),(2129,11363577188362450542617),(2130,206715166064693),(2131,5679683810836719810398215905419272),(2132,75566940623001156505231507),(2133,106115489931424),(2134,973114566983039884643423952900),(2135,869297544769216608),(2136,767553956484434837747664027652),(2137,1387155418501259283),(2139,999909628933513312),(2140,6368991071057130144741433542836228),(2142,13422633001),(2143,106115489734752),(2144,100615448084504),(2145,125357748199527),(2146,74357940935341590908985527),(2147,4949472509238775234862699766775945),(2148,75869098178331381450965140),(2149,8560226105037402456160),(2150,31133566376635756515336233),(2151,108312969625746),(2152,8449599696438547390597),(2153,828762948495499414),(2154,7416419872882348507272),(2155,70125815077932806009831520),(2156,812120101569158100485777981445),(2159,68916889258320926084333709),(2160,99516876472364),(2161,1062960024790573152),(2162,15200513451097743081492),(2163,999920078052008032),(2164,12953460780),(2166,999917878827917408),(2167,89464348038143194538729480),(2168,9003015531098185310404),(2170,84628054391811776958373896),(2171,8449581680389965389993),(2173,1099004216314462310),(2174,118209782390937),(2176,98960409075741),(2177,7969952822025367494789),(2179,13422501973),(2182,94905362591999278646140963),(2184,9002839869818506862740),(2186,792729753094504550),(2187,9003056067341779763300),(2188,121509792972828),(2189,1103500119159267481),(2190,15237474508084322050083),(2191,12544200351321898524692),(2192,990910679035936864),(2193,783718705347731559),(2194,75566866754951270469378150),(2195,703177749821822151431014260755),(2196,68916704772859192939429984),(2200,8006828286427287388256),(2203,999917875270656096),(2205,106114550341728),(2212,32039338390617948640468996),(2213,999917878290677856),(2214,7969961828124573556832),(2216,477900472504164619534889803879),(2217,9076798001594171441248),(2218,75566940623002805772705955),(2219,31435797948633004120645677),(2224,8449626716386238996644),(2225,11363577185613537116185),(2230,8449577176790941769861),(2233,8449478073406595055712),(2235,106115490046121),(2236,869295894964674656),(2239,1947269793086627482792637315137564),(2240,70125888882923499357519968),(2241,990910678767501408),(2242,990909029500059744),(2243,67103500519891230627397728),(2244,131406270922854),(2246,6973324171806777974825),(2247,95668317397088),(2249,119307280056406),(2250,103065279977135281921474582),(2252,2089338282383681990406944527196185),(2253,64382421166437909448949856),(2254,60755643707594021924831328),(2255,604181237950558181843465830497),(2257,56494339996463878801160818438168526852),(2258,107598382910851808959569965),(2260,125905424130092),(2261,124804368728166),(2262,130307833176282),(2263,71637488919836350890975380),(2264,1058473469204021350),(2267,8154447287659231707232),(2270,128657692295196),(2273,869298093988102240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481076 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25e01e837d012d 0x12a42568cbd0851 0x90e3698242911f 0x138e28f84e30a4d) (w 0x331a28fc38f1d95 0x7ba0c7c535031e 0x97443641ef83e6 0x2c444ff4cc38972)) (q (w 0x278440f89a714fe 0x203c42349ff9ac6 0x14d2665cabd198f 0x52c6654cdd905a) (w 0x47c12e8e1699bf 0x293c51a8a45040a 0x3fc52d89d11432 0x11c424f866507da))) (q (q (w 0x360a332c37313de 0x287c53f8fb1177e 0x9744648a15139a 0x207c75c89a71366) (w 0xfa42108a5b13de 0x1a441b98c930cca 0x212c3ea8b450d12 0x3d540ea83bd108e)) (q (w 0x32ac874892905ba 0x1c74399873919be 0xb7655e880f0532 0x13c42b285530f65) (w 0x20bc41686910a6a 0x1b4c423884b0e22 0x2af440789291eaa 0x32ac0a588468ccb)))) (q (q (q (w 0x203c55e82dd0cca 0x321c23884ac85bb 0x11c435784ac8da7 0x1aba4e6cc870cc6) (w 0x287e3dd84ad10a2 0x14d436881d11719 0x15bc35784af07ae 0x1fdc50f84710cce)) (q (w 0x7463dd82dd139a 0x1dfa4e6c85105b9 0x11bc1ef83d72036 0x273435784ad095e) (w 0x1eec3da81d10c62 0x291485e8e8883a3 0x28f4257842113a2 0x11c44f786430caa))) (q (q (w 0x28844b68a4487af 0xf7e4e589d1146a 0x29144d38a7f1f05 0x207c4e88a191442) (w 0x108451c8ab31396 0xf5c64384af07ba 0xb744f7846308e2 0xf5e40a87fb0fbe)) (q (w 0x1f743f18fd30881 0x118c22043dd902e 0x29143968ae48ff7 0x14d24b6c9ef149e) (w 0x154c23183bb192a 0x3e0c5438f40939b 0x27bc5108a450e5a 0x1dc44038a4f13a2))))) (q (q (q (q (w 0x154c32b8a190a6a 0x3e0c7109092943f 0x28645108a4501ae 0x190c50f8c9593a2) (w 0x287e210841f0826 0x118c1dd8cc91399 0x2a4c50fca3d143e 0x15bc39c85289a0b)) (q (w 0x34a62388a1a9a17 0x321a699c81314b9 0x7d430b81c10c6a 0x11c454941c18d76) (w 0x24ec65a800a9a83 0x18cc318877f06f2 0x1b2c8924d559026 0x7d427e4d5b8fea))) (q (q (w 0x18d427e8131045a 0x35762a98d41190e 0x18bc0f98e97190d 0x21126b6c22d0d76) (w 0x1e5c4254d839026 0x12bc5e586a31b0b 0x50478f90829b0f 0xbd4279805d000a)) (q (w 0x1a8c1588b0d1dc6 0x12bc5e5822f0436 0x2cb61cf904d165a 0x365e39d82b505ed) (w 0x1eec17f857500b9 0x52c81285349b3b 0x1d142b78ad49b3f 0x321c07f898095ab)))) (q (q (q (w 0x185c643498188e2 0x306411684711302 0x3c248238e429303 0x12c260cc0ff0fee) (w 0x9ea258c22708e2 0x27ea6d2c2831f82 0x185c7da4dc9a066 0x375689d830a9b9b)) (q (w 0x41940268dcd1b91 0x37263fa82ff1dca 0x3dc0b391b7190d 0x58c0e0416781fe) (w 0x58e3d185530d76 0x58c34f81f305cd 0x14c043816707ce 0x1e842a98da515d2))) (q (q (w 0x58e8c787a30eaa 0x58c1628fa71579 0x4c50c41638a22 0x1d2c4f2416793de) (w 0x28520e0c9eb13d2 0x7040098a0d15c6 0x27b440f89a91606 0x28f46498fa7157a)) (q (w 0x177c30b86110c36 0x214c55e41c18f02 0x1aec3178534858b 0x154c3b481c105cf) (w 0x14447fa87a30eaa 0x1d2e6d282f68383 0x154c8c781630382 0x58e3d287550f42)))))) (q (q (q (q (q (w 0xdbc3ca874b02cd 0x1e843c0855302c6 0x1e520b1c7a50eaa 0x388a0e0c78102ce) (w 0x37544f4c5350caa 0x1d542a981c113d7 0xdbc4f541c182c6 0x154c0b181c10e96)) (q (w 0x58e3d287550f42 0x7063aa855313d1 0x28d2173c5df05cd 0x1d4c4d4874b9f76) (w 0x255c38f862f103e 0x463c3ff82e7149e 0x28f44298797157a 0x1e8c3aa85530ed2))) (q (q (w 0x27a65158ff50382 0x1fdc60083431fa1 0xee40e089e901fe 0x11bc50d434382c6) (w 0x58e0b1834313d3 0x1d543d08da51b91 0x59c55e43438f4a 0x27ae7d383f30f02)) (q (w 0x27ac7d38d551431 0x58c7e08343190e 0x46f42ca85530eaa 0xd0e3d291790eaa) (w 0x154c1a184851479 0x154c24243438eaa 0x4442506c75513d7 0x1fd4085800b04f2)))) (q (q (q (w 0x28563d28d868217 0xdbc7d98b0d02cd 0x3252574c7810f3e 0x1b2c6ad8591102a) (w 0x2854600c7f515d2 0x1fd432183ed016e 0x18cc51e81631f82 0x283429a86570c62)) (q (w 0x42bc2a987550686 0x59c40a40b7877e 0x3e346ad4d558276 0x35c6aa8c95148a) (w 0x1e0460089d113de 0x1e5c5e54c018eaa 0xa0c37385911802 0x3f043fa8643016e))) (q (q (w 0x18c43198a3d02c6 0xd0c50685350cae 0x42bc2a987550f4a 0x42f464c894e816f) (w 0x215c06b89ef0b4e 0x8c50c8a3513a2 0x356c87d87350966 0x190c89d879f05ce)) (q (w 0x18cc51e87f50f46 0x42c146800d0c62 0x1e9429a8657016e 0x58c7e08343141a) (w 0x1b9e50a87550aa6 0x28640a083b91f91 0x3ecc4f7801315d2 0x1b9c042836f0f2a))))) (q (q (q (q (w 0x3f043c080b7142a 0xd0c3aa855302c6 0x271401a8a2a816f 0x283405b8e2282c7) (w 0x59c16240b78686 0x70420b84231456 0x3fd20e0c0b70f02 0x2c406d8a4f1932)) (q (w 0x33444d989a914de 0x35c5578a35217a 0x432c51e8a1f05ce 0x195432b8803157a) (w 0x14d450c816713de 0x154c3b4864313a2 0x1e8c3aa87a10f02 0x704210841f0826))) (q (q (w 0x1eb45e540b7816e 0x13c42048b8d057a 0xfb400580211a16 0x16b42c585a9146e) (w 0x205c8928bb70b5e 0x1fdc05b84130772 0x864f587570eb2 0x28844d388271c8d)) (q (w 0x2bf440389cb103e 0x21480087ef1c16 0x272c40f41c18caa 0x270c53f89a7058b) (w 0x7043f883a50776 0x1fdc05b8a19100e 0x2143bc813f173e 0x9b4522413f8532)))) (q (q (q (w 0x201c16289a713a2 0x1de435d8a190cda 0xef41218bb70b52 0xb7409f913b057e) (w 0x1eac39c873b0532 0x2e3474c871d0f5a 0x1d5c3b987590fee 0x4fe01089eb0eb6)) (q (w 0x28d412e8cd714c5 0x7064e889ef149e 0x2c08385bf0966 0x3d9c50c83bd100e) (w 0x30dc3048a2f0b0e 0x1ce439d870b09e2 0x1dc43fb87690e3a 0x27ac3ab87730eb2))) (q (q (w 0x74215fc13f0042 0x107c5ad42dd9eaa 0x41c5c7904705ba 0x18242c382430016) (w 0x16a173c7f709e2 0x16b46858343979a 0xb746fd80070486 0x389c56a86150d76)) (q (w 0xafc38982e70ade 0x195405b8553027e 0x1d5c3ac87710fee 0x149a09fc02113d6) (w 0x18546fd86bb0686 0x27ba15fc6550ade 0x3143fd8a1907be 0x1f8c3fb8f0516e2))))))) (q (q (q (q (q (q (w 0x127c1f642e78fc2 0x1aac2d987bb07de 0xae489d82bf05ce 0x1fdc05b8007047a) (w 0x27ac3ad87590ee2 0x203c40a87e30042 0xf5c25642e78e1e 0x3d543dd86af0ade)) (q (w 0x8405b855305ce 0x17cc2e3896e85cf 0x291404486e50912 0x1da44e88a4f1442) (w 0x92c25989ef1432 0x16c1248f511a16 0x24a45e6800b03e2 0x1eec35d8dfb2206))) (q (q (w 0x13c42b78e270c2a 0x2dc173871509ca 0x1d6c3ab87710caa 0x1f843f1802113d6) (w 0x22609f880f102a 0x3a6c00581071e85 0xe4a1a1c7f7083e 0xcf412e8eb10912)) (q (w 0x27445278a21148a 0x1fec50c89ef0ed2 0x8b430b8b7087af 0x22438e873907ae) (w 0x1f8440a880f0686 0x1d643b8813f0fc6 0x844f5875b0ee6 0x1cec4fc83d68113)))) (q (q (q (w 0x1dcc3b8871d0e72 0x203c5db80210eb6 0x1d5c3fb858b0fe2 0x27ac3ac8089077e) (w 0x127c72984f08043 0xb9c1f683ef0e2a 0x1dcc3b880b70526 0x162c3f88bb701e6)) (q (w 0x2241df87570fee 0x4fe01089eb0eb2 0x2b5451486ab0f75 0x8409f841f073e) (w 0x2dc04483bf01e6 0x43ec0118d9c8043 0x3f046e482ff0fea 0x1abc299830b1b4a))) (q (q (w 0x2b5425887bb190e 0x2dc2a9841f073e 0x1abc25740898042 0x205430f413f8f5e) (w 0x18bc31985910d76 0x1b2c3fa8c870216 0x42e3b88553237a 0x2c1ed83e3031d)) (q (w 0xa3413c810b1526 0x1eec49490cb0042 0x154c05b8771027e 0x3d543f187128217) (w 0xac003906d07da 0x1b2c08590fb19fa 0x1eec04480210fea 0x28d2015c0b7027e))))) (q (q (q (q (w 0x42e4f78a4f154e 0x11c450d818f9432 0xac3bf8293990e 0x1da409f87bb21d2) (w 0x8451e80b70aa6 0x104c0c7402b8112 0x28f404490e90056 0x1c4a09fc7690042)) (q (w 0x11c4682881503a2 0x1d643ab8c871096 0x842a98fc10efe 0x1a8401584130112) (w 0x63e05b813f0f76 0x74651685fb138d 0x1abc0c7846f0959 0x4fe05b813f0f76))) (q (q (w 0x18cc318824305b9 0x287c40a87130a6a 0x1dc43fa86cb1b3e 0x154c0158413027e) (w 0xae0448021016e 0x18c432b8d5b1929 0x27346fc85350c66 0x1dc43658d9f19c6)) (q (w 0x8451e85530c86 0x3a02044c739016e 0x286c682880f0cca 0x3f043bf8c8708e2) (w 0x1eec874808911ae 0x154c2b78ad50e72 0x211a044c021016e 0x4fe40780b70eb2)))) (q (q (q (w 0x4fc29a86332049 0x29bc058413f8aa6 0x28d440f80d71352 0x195c0c7c9d1149e) (w 0x27a450c88070e3a 0x14440e8813f0ed2 0xac39985531f82 0x14d40108a3d0112)) (q (w 0xa4c3b9413f8aa6 0x1ccc39d813f0a66 0x8451e80890056 0x293a010c5530ed2) (w 0x1da440f89a90e96 0x16540e88021100a 0x28d2015c0212186 0x3672044c0210e4a))) (q (q (w 0x1d04141885715a6 0x4fe3fa841f073e 0x104c40c8ea91a71 0x35ac0aa8a19110a) (w 0x27bc01f87930bfa 0x2b942d08a450f96 0x29bc32b8f9101ae 0x29fc4bd88771192)) (q (w 0x26a44e88f5f146a 0x190c40f89a71366 0x22409f87f5100a 0x16540e8802b1fea) (w 0x3a32015c021016e 0x3d7c5278957067a 0x2cb2044c76913a2 0x35c209fc41f0496)))))) (q (q (q (q (q (w 0x452409f8a190912 0x2bf436f8827096e 0x42bc47c8b031442 0x107c12a89a71352) (w 0x10ec531801b0e92 0x255c19e90c30d82 0x293c51a853513de 0x154c3b489d11ebe)) (q (w 0x19548008089100a 0xae010802b147a 0x3694044c7411b91 0x121209fc5330efe) (w 0x4fc64389810ee2 0x10842a9839f0962 0x17bc522413f8a22 0x293c51a8a2f1d1a))) (q (q (w 0x154c3b48c871ebe 0x35044f785110042 0x90e0158421027e 0x288450c85fb1439) (w 0x19546ae8a3d146a 0x4fc4f782430c5e 0x840158421186a 0x3fc28d919a8057)) (q (w 0x321c63785870fee 0x35b431786951252 0x8b430d8d410d76 0x416a09fc56f0842) (w 0x2d3416142439eb2 0xee462a42939036 0x286424481bc85bb 0x28620deca4f1442)))) (q (q (q (w 0x29fc2c382dd19f2 0x42542f9896f148a 0x27445278a211d1a 0xdc4425829913de) (w 0x4252173d0af0fee 0x90e5108a190486 0x1d643ab875b05cd 0xb9e3d687691f82)) (q (w 0x44ec17387730a69 0x842a986a3045a 0x20c432a80b715aa 0xafa173c7ad095e) (w 0x44ec8a684f52006 0x15bc3dd838f1252 0x291215fc61515aa 0xc2e4e88a4f177a))) (q (q (w 0x1da4256846f13de 0xebc1c943438842 0x20c456a834287af 0x8415f82e70f5a) (w 0x16bc1f74343816e 0xb0c14983bd047a 0x1d643ab875b06e2 0x44ec250884b0a6a)) (q (w 0x2b542a983430d46 0x104c3d687f70caa 0x2dc01082bf05ce 0x175427281bc8527) (w 0xb0c004831f1f36 0x212c4f7875b06e2 0x1aec89d84a10a6a 0x18544188ad50ade))))) (q (q (q (q (w 0x118c1218a4e837b 0x5341fe424388de 0x25bc4bc8a7f1192 0x3a3412e90950546) (w 0x274452789571432 0x90c256414d8ed2 0x6f43518c8313de 0xb9c20984210526)) (q (w 0x195441882bf0f5a 0x2b5401085530ed2 0x38c6fb41bd816e 0x190c32a8657147a) (w 0x1a8c6c2913a8487 0xafe1dd89428527 0x454a173c813108d 0x2e621a1cc830c6e))) (q (q (w 0x22f442f82a90b06 0x1e2c1348951132a 0x10ec11b89a706be 0x1bfc7a784e716ee) (w 0x1ffc1a18a450bde 0x28d466384f30d82 0x1d543ac87490ed2 0x255c52785531f82)) (q (w 0x18dc42242378caa 0x13ec62342a99906 0x19b416b8d3b0dca 0xa644a888c91606) (w 0x269c4d989a9108a 0x3a3440f880f186e 0xaa452288010bde 0x293c3ac875504ba)))) (q (q (q (w 0x2acc51a853512ae 0x154c3b48655046e 0x20042bd8aea846f 0x1efc3e0897486bf) (w 0x12e46e089a9103e 0x293c51e872b0bf6 0x1e8c42543db946a 0xf6a1efc22d0d76)) (q (w 0x8de3b48643046e 0x281c32b845f0485 0x2af4121ca351ebe 0xff611b8ff5016e) (w 0x8dc7af86551479 0xfdc3a688a8893f 0x305c6308b7703c6 0x213425a895112f6))) (q (q (w 0x139c4d38017019e 0x1c94572857b06be 0x28645228bcf0bf6 0x360c15487ff146a) (w 0x18bc3198657204a 0x127c1fe86430c4a 0x8dc3b885530a6a 0xfde2a98f5c846f)) (q (w 0x154c0de82930da5 0x204c21443fd846e 0x71a24fc4af108e 0x41744de802700fa) (w 0x31945ef41c7810e 0x2b4430889301ce 0x269c4d983f5156e 0x207c1af89ff002e)))))))) (q (q (q (q (q (q (q (w 0x278451e85e515ca 0x8d470584792002 0xdc414c82c30012 0x106c22587e3038e) (w 0x1a2425784ad108e 0x51430d83df0cda 0x190c1fe8293093e 0x20041fb856f0aa6)) (q (w 0x46b43ad87730eb2 0x13d43a287ad0e3a 0x2862056c2370e72 0x28ac12e837b1866) (w 0x27bc073c2e7149e 0x1dcc3ac83f70ed2 0x8dc39c8745235a 0x1a2442540ad815a))) (q (q (w 0x15bc4f78c0d038f 0x97445542c3846e 0x33cc3b98769149e 0x21c04f8d0b0966) (w 0xa641b3869f0d12 0x1d644078713108a 0x15bc3dd83730eae 0x1da416180e7046e)) (q (w 0x24a2073c7730eb2 0x2b43dd80e7038e 0xfdc11b856f235a 0x18bc42540ad948a) (w 0x52c15440ad815a 0x31b4056c553015a 0x15ec2f38f9281cf 0x291450c8a0713a2)))) (q (q (q (w 0x1aec2ef8a3d0c86 0x28ac1498d33155e 0x195431980b70ade 0x8dc073862f0ea6) (w 0x1d4c32c80ad0f2e 0x1e5c073862f0caa 0x27ba056c237015a 0x2864530896d03ba)) (q (w 0x2b944a785e710ee 0x44ec5578a452126 0x15bc32a85330f3e 0x2dc503865701ae) (w 0x39e05686430bfe 0x379477e8ee91441 0x1c9c55b8a4f13de 0x424c572894f0e3e))) (q (q (w 0x71e06b84f5148a 0x44c22487e30bad 0x21dc6f281531442 0x117c6184237956e) (w 0x293c2948ff50062 0x207c3e784b30e3e 0x253c4d985a10b4e 0x183c55781f7046e)) (q (w 0x39c3ca836d038e 0x1ff43d080b7140e 0x18c431a86330c5e 0x17fc32b80d70ade) (w 0x380a05bc0ad0c86 0x7dc0ac85a10596 0x21dc5378d9304a2 0x26a421d8aaf12f6))))) (q (q (q (q (w 0x293c4b689a71366 0x1c7439c873f103e 0x27bc2b784f70ffa 0x8450340e78bfe) (w 0x2914572872703ba 0xe3c7e0913b155e 0x27bc07387bb21d2 0x190c06b80b715aa)) (q (w 0x14cc05685530ed2 0x27442b786570caa 0x195451e80ad02c6 0x39e0fa8086816f) (w 0x33545368301116d 0xbe4024800b046a 0x1da43f880c30dd6 0x2c7c23c90be8093))) (q (q (w 0x1243ed90fb050a 0x1eec3c0870d01ce 0x44c2ee85d70d56 0x12d42818ac302aa) (w 0x169c06d88150966 0x1f2c2bd894d148a 0x30f44748ab70f8e 0x298450c83a720aa)) (q (w 0x27bc44e9173073e 0x1b2c85e8f31160e 0x35c476845f0e66 0x4345038ff50486) (w 0xac51a83db13a2 0x2dc51e81d102c6 0x2b43fe87690c86 0x18d4319862f0c4a)))) (q (q (q (w 0x12632b86550c62 0xe7c05bc42522f1 0x3344073c9ef01b7 0x281c071845f11d6) (w 0x2b43fe86430056 0x28ac7fa8a350bf6 0x1da432183db10a6 0x12432b8655015a)) (q (w 0x43411690b6821b 0x214c3178a3d1456 0x12602480ad0caa 0x43643789731171) (w 0x4444f18b151431 0x106c7a2840c838f 0x16fc3ed844883bb 0x7d62ca81951916))) (q (q (w 0x26dc7898179115d 0x377c0fa80ab0792 0x5e625985870e92 0x5e451084890ec5) (w 0x19b42e881dd1432 0x3a043d586bb229a 0x1f2c16b82991d32 0x205428084b70f9a)) (q (w 0x42548d28d5f1a76 0x239c55b887114e6 0x23f44688d1d038e 0xa4422f8a77021a) (w 0x29141168a2f140e 0x177c2f789d11456 0x1ff440f8a6310a6 0xf6c3ad87590e92)))))) (q (q (q (q (q (w 0x97451a872b0ed2 0x255c7af8a4f13de 0x281c0158fa682f3 0x2c0c69d87cd213e) (w 0x5e44d989a9156e 0x154c29a80ad13de 0x293c51a872b12ae 0x1247af83db2002)) (q (w 0x27420bcc6430ed2 0x117c1338607016e 0x3e9c015839f140e 0x28d41ed900102f2) (w 0x255c05687690c86 0x5e60248f5f149e 0x1ce420d8e771431 0x293c3b48c6f22f2))) (q (q (w 0x281c22f856f1ebe 0x5e42a98c87037a 0x11220eec04912ae 0x7cc0f8867314b2) (w 0x1d640ee892912fe 0x8b435d85350eb6 0x154c64386150ade 0x1d8a0eec1790092)) (q (w 0x286424483fb0982 0x11e41d48fe514ea 0x29dc3a481dd1442 0x234468e80ad11fa) (w 0x293c12e872d021a 0x6f4503845f1ebe 0x27bc3b48957190e 0x14d43aa817915aa)))) (q (q (q (w 0x3cfa086c5530092 0x241452288e714e6 0x13e408689d10be6 0x321c0de8a0708be) (w 0x27bc12e872d0ed2 0x14d43aa817915aa 0x255c7af8a4f0aa6 0x2c64503410d8092)) (q (w 0x17fc7468eb10042 0x1cb405687fd0ed2 0x5e456a89ef04ba 0x293c2a985350eaa) (w 0x28f402489571ebe 0x2912010c10d2002 0x235c4d384e3126e 0x15bc746881f0e72))) (q (q (w 0x77651e8a4f0e5a 0x28640b3883b0b35 0x1794522865f11ae 0x281c35d866d03ba) (w 0x844e8813f0c36 0x4348008227147a 0x1ff43b48ad513de 0x3d7c5278957015a)) (q (w 0x154c02485350eaa 0x2b47d381790ade 0x13f2086c7b50043 0x281a09fc41b089a) (w 0x205c5b88a191466 0x28bc50341798fc2 0x5e474c84f1038e 0x42144e8822d0c2e))))) (q (q (q (q (w 0x28d436c82d50532 0x281a0eec25d0e5a 0x161c4e88b71038e 0x1b6427284f12142) (w 0x46473941f5946a 0x14347c08157097a 0x272c08f803f1aae 0x5e450c8a4513a2)) (q (w 0x28d436c8817102a 0x288211bc25d0e5a 0x28cc67c8a07186a 0xa4e20d91788487) (w 0x2b6a121c2431432 0x55a161c9ef0e76 0x47c43b8155034a 0x2864522803f1366))) (q (q (w 0x2edc4e889cb058a 0x20cc1dd8f571642 0x112c22f8afd140e 0x1c6a0d2ca350da2) (w 0x156435581f5046e 0xdcc14c8c9b0f72 0x24940ee824d1aae 0x254455b88771192)) (q (w 0x269c4d989b114fe 0x69412e86d114c6 0x214c5158a350e56 0x1ff4010878d194e) (w 0x400432d86550a6a 0x1c6c14c8242846f 0xdcc3dc855903ea 0x23dc464817903ba)))) (q (q (q (w 0x1cac0d286d1156e 0x1ff43c68ca7146a 0x5e630b822d0db2 0x1ee438586a122a5) (w 0xa6416a83730f6a 0xdc20eec8150042 0x2d8c0438a21063a 0x284408981331432)) (q (w 0x1ec435085751756 0x7d68d8822d0f1a 0x7d4121c9310f71 0x239c53f887103ba) (w 0x28bc50381c711c2 0x207c2f78a450b0e 0x274430b81791366 0x1b6412e81a5046e))) (q (q (w 0x214c51587fd2002 0x1e346538a350e56 0x8432d86550a6a 0x844298a2b0586) (w 0x196c32a85350f1a 0x203c416884682f3 0x195429a878d02f2 0x320c42541798cb6)) (q (w 0x17ec25c835f148a 0x190c6538a350e56 0x6960bc8a3d0042 0x15f42bf8da10b31) (w 0x29bc581859f0b4e 0x17ec25c881f1352 0x329c51a83db0e56 0x8432181a50ffa))))))) (q (q (q (q (q (q (w 0x6960bc8a3d0db2 0x1cac2fd88b311c9 0xb6c018919c838f 0x281c46489d10842) (w 0x3b0c4d980c501ae 0x1cb412e881f15ca 0x29144f783730bca 0x1ce446b86850f7a)) (q (w 0x46f40e38a350ade 0x1e343fe88531456 0x5e451e81a5157a 0x5e636c80210c86) (w 0x288442c88191489 0xdbc590829d1086 0x1e043cf81670e06 0x28ac360871f0ffe))) (q (q (w 0x38044bd89ef10a6 0x277c51041a594de 0x11345908a6d13a2 0x3ae450c8299053a) (w 0x1ee41b989291752 0x233c7008a07034a 0x26a455b88c914de 0x1db426189a71366)) (q (w 0x3a34742881f0ed6 0x214c515871f0ffe 0x32aa0d2c9ef04ba 0x14d40b389290f02) (w 0x8b4557865f229a 0x17fc2f289d1148a 0x28ac34281a50bbe 0x5e4010864310a6)))) (q (q (q (w 0x1d4a0d2d1bd0ade 0x27445228c831b0a 0x37ca0eec5ff0bca 0x27443c2861b09ca) (w 0x447c4c980d70f16 0xa741508a6d10b6 0x16946d78eb90eda 0xdcc4f7825d1d1a)) (q (w 0x1b043d987b90e8a 0x2c0c4d3897b0ade 0x207c4d48a6f1c02 0x46f40bc87ff0e3e) (w 0x190c01081a503ba 0x8de63484e283eb 0x183c4e88cad1489 0x104c6c342c38c36))) (q (q (w 0x9746f9837b1456 0x1d143d389ef02ce 0x1e1427282c3046e 0x233c50381f50f02) (w 0x26a44bd8ab714de 0x77440f89a71366 0x1b6432191bd034a 0x5e4360871f0ffe)) (q (w 0x28820d2c5950ade 0x34a45038bb52046 0x1e3c0b388531456 0x27bc3c0875f0ec2) (w 0x28842338c2083eb 0x281c4948bb503e2 0x89c69487b90d76 0x7746f9881e858b))))) (q (q (q (q (w 0x9742b7885306f6 0x3ae42f28a4483bb 0xdcc49482a3229a 0x7d416287b91432) (w 0x27bc12e871f0ffe 0xa8c32f8a1883eb 0x17944e882d7148a 0x288c40f8f410062)) (q (w 0x299c4388a731352 0x77451581f511ce 0x15bc360871f0ffe 0x7763a289ef04ba) (w 0x1ee4162c7810f09 0x4534470892912f6 0x320c35d41f583ea 0x28ac71188532042))) (q (q (w 0x139427a81f50597 0x16542b7874503ba 0xb2c34281f483bb 0x77411b84e509ea) (w 0x15bc0bc86d90042 0x6942988533190e 0x34a450c41dd8b2a 0x27bc7c981e5140e)) (q (w 0x26a4342857b14de 0x207c71189d1148a 0x7742ef861b0c1e 0x6942988533190e) (w 0x1ffc01086430b2a 0x12ba0d2c1790e3e 0x281c3c081670826 0xdcc48287b91936)))) (q (q (q (w 0x207c4d98df3156e 0x1c7c3ff80210be6 0x1854800856f0d82 0x28f432d86550a6a) (w 0x29144f7825d034a 0x1a3a0eec17909ea 0x3c2a0fac56f1ada 0x11e211bc78f0d12)) (q (w 0x3b464582991bbe 0x28f46a288c51526 0xf6e503845f045a 0x28640b3883b2199) (w 0xdcc1ed43df93de 0x7cc1ef841b22f2 0xa4422f82370d2a 0x8b435d81f5140e))) (q (q (w 0x1b6401081dd13a2 0x1854800856f02f2 0x28f432d86550a6a 0x27bc12e8a35034a) (w 0x4ec1e08f3283eb 0x13946da85d91442 0x1d7c3b087851be2 0x453449487b90f02)) (q (w 0xf7c0fa88190b0e 0x93440f89d30be6 0x25ec43988711352 0x238447488e714ce) (w 0x321c22f890501aa 0x1a7c29985310c86 0x8435082370ffa 0x1b044f7825d0e5a)))))) (q (q (q (q (q (w 0x28d211bc9d102f2 0x400451e8e4b034a 0x27444f786d9046e 0x77430a8242846f) (w 0x90e4e880210ade 0xcf46688b2919b1 0x59c3c08243146a 0x1ffc4f7825d1432)) (q (w 0x12ba1edc9d102f2 0x281c1b984131936 0x232429a890505b6 0x195480083db156e) (w 0xfc51e89b30cb6 0x28d419e8dad19a2 0x27bc12e872d0042 0xfd64e881790ffe))) (q (q (w 0x8dc5038ad705b9 0x1d7c3ae8c9b0d76 0xf6c12189290a6a 0x161c8a6865b0caa) (w 0x6940ee8a3d0c1e 0x844e883f50ade 0x24a45ed816683bb 0x186c0fa914d0cbe)) (q (w 0x77401084f70ade 0x4cc5d541f582f2 0x1ed42c386a11252 0x2d0c3c08a450f66) (w 0x27bc0108a1902ce 0x185c36c8747146a 0x90e80b84fc846f 0x28f430b82370836)))) (q (q (q (w 0x5e40fa8a351b5a 0x7760ee822d13de 0x7d60ad822d0485 0x3c4211bc39f1739) (w 0x11ac1f742438b6e 0xfd657f89ce87b7 0x37ca1fbd05103a5 0x273a1fec6c109ea)) (q (w 0x196c5bd440d98a2 0x127e30a87e71d92 0x41423a90011989 0x7c60f886948983) (w 0x138e3fb840d1b7d 0x31d227cc6090b71 0x437c0e9450387ee 0x146e8008609044e))) (q (q (w 0xe9c5108f891431 0x61c22145298752 0x1c4628800b0792 0x1fdc1fa453188e6) (w 0x166e3fb8f988b07 0xf041588b1b1e45 0x1cf47248ece8b3f 0x3d45338fe88b53)) (q (w 0xabc616800b11de 0x31408985a90532 0x8b48ce903f02ea 0x286430d84250376) (w 0x28822d4c059099e 0x27446f28e191ff6 0x28822d6c15b0832 0x3b4c22f8455080e))))) (q (q (q (q (w 0x106c23984aa880f 0x11bc87083e68b67 0x1fa411489328ba3 0x214455e8847095e) (w 0x175640b841b21d2 0x87c2d945dd845a 0x181e55e88468b67 0x12cc014871d222d)) (q (w 0x2bdc16890a516be 0x13c5228f530bca 0x26a46a38a3516f2 0xf444748a67129a) (w 0xe943f6815b13de 0xf0451087ef0fb6 0x101c1e183c50016 0xee45038a3d01c6))) (q (q (w 0x185a168cde30053 0x17741688c1b0baa 0x378c1e183c50016 0x28d42f7837e85a3) (w 0x106c7188e2f148a 0x1f6c1d2815b13de 0x2c1dc8a070fde 0xa42eec3c3078a)) (q (w 0xee4503840705a2 0x21448ce40299bc6 0x351c51a8607009e 0x114c54f8a671352) (w 0x1fa41d288170836 0xa407a83c11442 0x28f41e183c50016 0xee4503815b13de)))) (q (q (q (w 0x13e01485b31bc6 0x328c2ea84530bb9 0x281c5108029009e 0x1f6c3f783b90782) (w 0xe8c25740299bc6 0x106c0148229009f 0x12c2b380a881eb 0xa2c3be8d8e8097)) (q (w 0x40c73581d285a3 0x12c51a82d11c96 0x61c0c5800b0a6a 0x2cd45a28c59052e) (w 0xe5c253841b13a2 0x33fc1a7404b80d6 0x1a603485530a8e 0xfc5318b2919f5))) (q (q (w 0x1c4415484f0880f 0x20b4296871a894f 0x28aa296c80f0f32 0x151e7f08a2108fa) (w 0xe4a2a9c011140d 0x28d4522847d0e56 0x215452786091432 0xee41d28035147a)) (q (w 0x3e2c3f787db200e 0x2c4e7895d09a6 0xd451e83bd077e 0x154c1dd8a210aa6) (w 0x214c3c7884688fb 0x2882269c7e90fc6 0x134c34c455398fe 0x11f401a8a3d10aa))))))))) (q (q (q (q (q (q (q (q (w 0x134e6418a5c88fb 0x348c6bf8e5b1b65 0x9745df8365049a 0x232443b89a714fe) (w 0x20ac76345679366 0x193a2eeca6d2292 0x309c51a461f8ab6 0x13b65228fc509da)) (q (w 0x59c50e8781108d 0x1f8c3f4891f09da 0x2bcc6ac88671442 0x1fdc125825d04a2) (w 0x18c64f7872d07e6 0xa8c856891b09d9 0x13b608f811307f2 0x45c276863105ad))) (q (q (w 0x3de401c8113023e 0x269c53f872d028a 0x24944d988c910ee 0x13b64f78cf11362) (w 0x34f46098bbf1441 0x98412e8251140e 0x34ac5924631801a 0x29142c38113146a)) (q (w 0x43647394633823e 0x46c08f82d7101a 0x412327c03f022e 0x42446ac8c23040a) (w 0x1fdc16c8bbf1b16 0x18c45038d091826 0x98412e826304a2 0x18cc01f864f0496)))) (q (q (q (w 0x25ec43b88c9124a 0x269c4d989b114fe 0x200c1f9814519e2 0x134460e426393de) (w 0x1e1455e46318e7e 0xd0c42584e50f02 0x3b5c27146339906 0x368405844e3968a)) (q (w 0x2b9c4d4857f14de 0x1cac324886d103e 0x293c2fd81c70972 0x3147728089146a) (w 0x3c1c07f8a3d01ee 0x15ec8c9408981d6 0x1cac3218ae70d6e 0x2c62fd81c70972))) (q (q (w 0x226c819874119f9 0x28d40588657949e 0xe3434482190ea6 0x3141e58089170e) (w 0x3fc51e80f701f6 0x418a058c0eb1e0e 0x2c2332c6110d12 0x2c6429842310aa)) (q (w 0x2004401840f1431 0x108c1cf80888ce7 0x22633980b11456 0x193451a81c70cad) (w 0x28ac1cf80891dca 0x108c78386730162 0x3dc07580fb0796 0x211a044c0ff147a))))) (q (q (q (q (w 0x22d43c18637105e 0x1f2c5368a210612 0x38043b48f5f0f42 0x35dc6a485a1182a) (w 0x12cc25a84bb14de 0x1ffc5e78b011352 0x1fd413c8b9b0e66 0x3ec075800b046a)) (q (w 0x3143268ae5148a 0x17dc39888551456 0x2244f780ff147a 0x1cc466140b181ee) (w 0x9e40588cfc8caf 0x195c527889b2066 0x2c06283cb146a 0x2244f780fb01d6))) (q (q (w 0x2c607f8a3d0bee 0x1fd43f68d311b15 0x1a3e1cf877481f7 0x122c3c3837506c5) (w 0x29721b1c3030542 0x8b435d469f905a 0x349c0c284428d5f 0x1b9e3fb8fca8da7)) (q (w 0x1b4a375cb4519ed 0x1e3c60146ff968a 0x120e24184e28e17 0x1c2210ec21d1265) (w 0x105c7e78c73057a 0x1c3e4fb840889c7 0x211a39ec8130815 0xe1c89d474b8eaa)))) (q (q (q (w 0x21a3abc4a90956 0x2fac254475b8446 0x28a3aec4ab0426 0x3e1c66f475f9026) (w 0x100a3becabd0ee3 0x17cc08f881f150e 0x43b46f447939006 0x166a3d0c6091906)) (q (w 0x614043459b820a 0x39947ef47ab8886 0x1d40e947af8072 0x18dc84747bf923a) (w 0x1f065a2884b108e 0x2fac04382230959 0x11c41dd86eb0dfe 0x1b1c30a83f68ff7))) (q (q (w 0xfde08284c12002 0x3ea2363c3bb0dd5 0x2af2403c185044e 0x1ee2406c7810026) (w 0x1ce240dc4ad0d52 0xd863de87b906c2 0x20ce425868909f9 0x1084238821f0955)) (q (w 0x27e04f8a9890b3 0x1eba430c4f11b89 0x3a469947af8292 0x22163c787b490df) (w 0x1f0a449c5e71b6d 0x37444947c3873a 0x226e1528d209127 0x140a44ed0e90959)))))) (q (q (q (q (q (w 0x140e800861701f2 0x2f1403483150015 0x7240c581870cc6 0x12aa034c06b03a6) (w 0x42aa18ac22708ce 0x1df2331c22708ce 0x22ae1cf88a98e76 0xe4c27390451c65)) (q (w 0x320c65c48af823e 0x44c14c89d6916b 0x204c1e0873d0812 0x22e609a8cb0916f) (w 0x2ce445ec6890ea5 0x4c459d43898712 0x106c7f284fd08f2 0x34cc6418140918b))) (q (q (w 0x2c3c20489f1078a 0x204c10d913b0562 0x1dc2467c41902b6 0x2d1435248d18e72) (w 0x5bc6418cf48d4b 0x20bc812416f8d6e 0x23ae3c782e691cb 0x11d436386ff010d)) (q (w 0x23f65a282e691ef 0x409448dcc910a69 0xeec5a28ff311ee 0xe6c3dd491d957a) (w 0x247447b87470aea 0x22e46b1439b8776 0x6640e548f7940a 0x138434480e91a4e)))) (q (q (q (w 0x448435b850320a2 0x3e48009021230a 0x30da0ccc61718ea 0x2e8a498c80f105a) (w 0x12e42fd8d47205e 0x2d7a499c2610e5a 0x24de4d48a450bca 0x186c2b78a670596)) (q (w 0x28f44998a350422 0x28ac00e82610332 0x13045034211949e 0xaa452242cb8c2e) (w 0x190c8de835f105a 0x5dc20b816e8983 0x232c1a9843882df 0x2a8416a8d69112e))) (q (q (w 0xa64313898d1316 0x1b1438d86530ede 0x1afc3e687c50d86 0x25444648b030dc6) (w 0x26cc4d48a7f11f2 0x33447de8541134e 0x2914278880106be 0x1c402f816f0c22)) (q (w 0x13040e981cd00d6 0x203c55e891d1442 0x40840a28fa510da 0x12e423a80f70e5a) (w 0x14d202fca350bf6 0x203c8128299186e 0x238c1d783ff00ea 0x28842a981d314fe))))) (q (q (q (q (w 0x33441cd84c1134e 0x105c50c8803101a 0x17c125899f07ce 0x408451a84b90bf6) (w 0x11d407b8a4f0e5a 0x46f4344870a80bf 0x186c2b786bd0d76 0xb2c51e8a0700be)) (q (w 0x27bc8108a2b0422 0x8844998a3480bf 0x32720b7c72d003a 0x291427885351002) (w 0x1adc8908c8301d2 0x2d0438d4211901e 0x3ae44d482991606 0x2914278880119a2))) (q (q (w 0x203c55e82110c22 0x36b425c85fb02f2 0x84612e872d146a 0x186c2b781a50d79) (w 0x1a945c442118422 0x13840e58087000a 0x41442ba86890556 0x461435e86b72242)) (q (w 0x400407c861718ea 0x28ac1bd8211147a 0x27bc02f9021149e 0xaac352808680bf) (w 0x1af435b85750d12 0x165471142cba242 0x2f5c52b8dbc86a7 0x1ac410a82251bea)))) (q (q (q (w 0x343c59888630c2a 0x4143fb8cc507ee 0x274210ad00108ea 0x854112ca070022) (w 0x17c5158353147a 0x26cc29589a8842b 0x3a621cdc37306a7 0x1f843368e850a1e)) (q (w 0x16f435984b30996 0x15bc4a88af90b76 0x28d44d382990c2a 0x17cc203881f1d72) (w 0x41468d8a451002 0x28f48008a0715ae 0xdec4e88011006a 0x85412e872d1456))) (q (q (w 0x17e4f7805f149e 0x22f210ac61b2305 0x1b4429643e7810a 0x10e63f382a887ff) (w 0x1e3c34486a11805 0x143e3bd85348983 0x3a459c895708ed 0x300c48d44778d12)) (q (w 0x20b43c782a88a57 0x1adc87382308a5b 0x14d4417865503de 0x161c30490ed0a5a) (w 0x155a2a0cc831962 0x1e3c29a84cb0ef6 0x8c407480990a56 0x14ae8c2856f03da))))))) (q (q (q (q (q (q (w 0xf9c3a987971b79 0x1fdc6e145578ade 0x23f438784488c4f 0x2922329c813168a) (w 0x299c49b46d184c2 0x17c5038a3d0da2 0x3cfa385ca2b149e 0x5bc51a85570ed2)) (q (w 0x24cc36888e714e6 0x320c51e801d04c2 0x17c3858a070e5a 0x3f020b7ca4f1456) (w 0x342c7408ca70a9e 0x153e4078abd0e72 0x12e475081ab06bd 0x200440f89a914de))) (q (q (w 0x155429a41ab8bca 0x2ce407484c10152 0x1c243a98215010e 0x6ac51a856f07ce) (w 0x114451086c7231e 0x154a054c44b08ba 0x211c3ea8b451fa2 0xb3c2b0850c8357)) (q (w 0x24fc0d5849d0702 0x366c125825110be 0x33c070880f034e 0x2ffc1af8dab018a) (w 0x244425c8ea11012 0x26c44928b031366 0x207c4d48a6f2132 0x2a42f2857b1002)))) (q (q (q (w 0x3a435940a98e5a 0x2b605689570357 0x1e5c50c84170ae1 0x8562f28801101a) (w 0x153a167c0ad1b79 0xa641fec03107fa 0x9741bd8eb905b6 0x15bc1f38215059e)) (q (w 0x23240548a350c36 0x20042f2881f1366 0x2a6527872d148a 0x320c31b8b4514b9) (w 0x14d40998d50842b 0x1f9c41785d712ae 0x184464186370552 0x1d4c27941338a5a))) (q (q (w 0x1e5c55e81671972 0x11763088c830f02 0x4d45f3815f07d5 0xdec108819b0bae) (w 0x4cc3f487d50fce 0x184410a845d0552 0x293c05486371906 0x5bc51e8a2b00be)) (q (w 0x28ac51e803513a2 0x24c434c859c8153 0x13c440786170e36 0x66c0ca865282bf) (w 0x204c3738a09025a 0x3fc1dc84171402 0x3f44096862682df 0x1fdc4098a0902de))))) (q (q (q (q (w 0xf9c167416f81fe 0x29142f78a350ade 0x276c3d042118266 0x28d42f78a451906) (w 0xc40bc82990a9e 0xdec71d8ba905aa 0x3b1447388710422 0x1cb430b880d0222)) (q (w 0x11765278a0704c2 0x844260cf751441 0x1a648c2455791fa 0x1e5c5ff918f146a) (w 0x13d451145718f1e 0xc414c8a350a9e 0x2e8c41082d50bde 0x239c1d4887114e6))) (q (q (w 0x155c4f18a2106f6 0x22e4522857111fa 0x4404130845d1432 0x2a430b805f140e) (w 0x1176527872d1456 0x13c43a383ff0a69 0x1ee43da856f0ad2 0x2d0c4078b8c87ff)) (q (w 0x28d427885350f62 0x1a241f390ed0d76 0x29141ff8b390432 0x185c52789570266) (w 0xfcc3fb80ff18c6 0x1a9482e4219901a 0x28d472a856f07ce 0x2cbc27a8b430966)))) (q (q (q (w 0xb2a1ffca450c2e 0x5e4352918f230a 0x185c52783ff101e 0xffe39c87128597) (w 0xfbc867823d02be 0x16741068aad1c26 0xebc202880f02f2 0xb2c510819b0aa6)) (q (w 0xfcc07f87f70c2e 0xdec527825d101a 0x14b4876853482bf 0x185c10c815f1906) (w 0x11743fb80ff18c6 0x57e02f8a2b0152 0x318c30b816f1431 0x57c0b7c7f701fe))) (q (q (w 0x2a4515805f08ba 0xeec76b842a82bf 0xb2e3c088fc8433 0x16ea202c7510f15) (w 0x2be429a84cb0cb6 0x429c5ae445d8c2a 0x14aa2a7c03f0be2 0x1aca295c0e91b32)) (q (w 0x15bc29590ed090a 0x324411844858c2a 0x1a2423b865b2242 0x17c423884b0296) (w 0x2912118c15f0152 0x154c1d783930a82 0x86421590911432 0xd4a10cc9d108fa)))))) (q (q (q (q (q (w 0x203c65387390ed2 0x28d42f9881f1c1a 0x15044068407148a 0x9743968a191006) (w 0x86452789d106f6 0x28ac0af80a9044a 0x866527872d00be 0x86610c88130461)) (q (w 0x1e3c5ff84851469 0x17c2a08a450432 0x866527815f0152 0x15bc46483fd05b5) (w 0x28d44d982990c2a 0x17cc203881f1d72 0x27442a08a451002 0xdec527825d0e5a))) (q (q (w 0x28ac054815f0432 0x2c4a02fc9ef00be 0x17ec4a440a9957a 0xaa20afc39d0e56) (w 0x37441f687970fd2 0x212c5b98fb88433 0xe9c3c9811f0532 0x3a452e4225873a)) (q (w 0xaa615a8fb88463 0x2af416dc3e71819 0x458a1fec71f0ade 0x204c638442b84ce) (w 0x1bfc375808688ef 0x23944ab44859a4e 0x17945ff88091626 0x28d4395852b903e)))) (q (q (q (w 0x15bc05690e28b3b 0x1674056c3950c36 0x16766498a450bca 0x1cac2f288010a55) (w 0x167420780ad146a 0x44da295ce23147a 0x13cc332422b8456 0x8ac3cb8abd010e)) (q (w 0x184464180ad0266 0x293c02f8a2b0a56 0x28ac51e803513a2 0x2af439d87ba806b) (w 0xb6e2b782da8457 0x40348ab83fd1469 0xff650c8a07166e 0x1afc3eb87ed209d))) (q (q (w 0x2c0c5ff873b0e22 0x207c28289a9101e 0x13dc39584b909e2 0x3032295ca450bca) (w 0x3aac8c7856f0f2e 0x28d430d8059196e 0xff421180890a56 0x14ae52285e50ce6)) (q (w 0x3e945ff84f10551 0x13d456442a989ee 0x28d402c87c907ce 0x291450382670552) (w 0x1bec77942a9883a 0x13c428282b51f9e 0xad620e84f70972 0x410475690d50015))))) (q (q (q (q (w 0x28d430d80591092 0xee423b918f056a 0x14ac409841d0552 0x293c515805f148a) (w 0x2244ed82188553 0x17ec1fe84231e0e 0x18dc3088c8318f6 0x3b3210cc5c5081e)) (q (w 0x184410c8a35034a 0x17c52782a91906 0x388c01a8a3d1456 0x3142e390e4806b) (w 0x9bc2418dbf09ce 0x8662f8811f0fee 0xb3a0ccc1990069 0x1f8434485bd0d42))) (q (q (w 0x2d14423884b0fa6 0x1e2c2028d1884df 0x32cc36082a716ee 0x28842a98aa10532) (w 0x334433899b04de 0x23e455b83d1018a 0x26cc12b826b14fe 0x2ffc40f8ec5134e)) (q (w 0xfcc52284f10bde 0x1cac1d3801d1006 0x13cc55e426f946a 0x2b413783430266) (w 0x17c5278a070332 0x4ce01a86171456 0x15c40ccc2db1469 0xff43198a450bde)))) (q (q (q (w 0x281c12388e112f6 0xd402f8a4f0266 0x212a099ca2b07e6 0x1a648c786a30f36) (w 0x3c2486385bd02ee 0x17c3fb842301fe 0x11da123c0350c2e 0x3e48008a9d1c26)) (q (w 0xbb2137c41d0c2e 0x30bc4278b77019a 0x9ac4bd8ab71b2e 0x269c4d9824b04ae) (w 0x3e3c510881f0aae 0x13c410888fd0e56 0xe540568571146a 0x107420788b904de))) (q (q (w 0x185c52782c91432 0x281c00e803511ee 0x28ac02f82470266 0x26a44ea8198815b) (w 0x23f45108acd14ce 0x2b450c840f0ae2 0x91c47b8133140e 0x2b601a805f149e)) (q (w 0x1fdc80081050b79 0x1fdc1fa90808267 0x2b44e84199882a 0x8434486b2815b) (w 0x15bc55e8ca7181a 0xbcc7c38a4c8423 0x166c1f78f0705d6 0x269c53f854708d6)))))))) (q (q (q (w 0x29144018a6317fe 0x40043fb81051a36 0x51423e8011140e 0x293c5158035015a) (w 0x20dc3d9424780be 0x1d142b785bb0f1e 0x91c51a861508ba 0x1fdc02f9001020a)) (q (w 0x28ac0568011140e 0x2dcc4074247806a 0x151c5a288471096 0x2ffc4d38a7f12a2) (w 0x200c0a28a3514c6 0x9be522811f0be6 0x149c4d980311cf5 0x84438f84f5103e))) (q (w 0x9bc30a87450ade 0x150452285f3023e 0x17c40182470406 0x2b40a28a4f006a) (w 0x2119456 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,513166082437292778762465653930821398372387),(1,222653386473476),(8,4362510361),(9,60480052191273),(10,272377942209205329481682984984),(12,96716463916148332607905824),(13,257522057164194992526507319301),(14,4362575925),(16,15906611296),(18,71334740861516989435388037),(20,869295343665283174),(21,71637009173873398717079648),(26,1026937276158951520),(27,38085258972453684080091166),(32,54503702640835042062978554688285376516),(33,421999318527433381537781990646886460227588),(35,65289853400915678338359429),(36,130306960744544),(37,262729227914129169616362162711226535452700),(39,106115221422225),(42,1031449123533430937),(43,70125113921492577663877265),(47,1026926279432061024),(52,35228355444348530478410571729640718364),(53,79724055724060),(54,112709673787420),(55,507614962566603453970093580332),(56,77524495597596),(57,112709405286428),(58,112709404557340),(59,918813498284212253),(60,918813498284212269),(61,918813498283499549),(62,918811848412078109),(63,2361403943108284235792),(68,815244451555483693),(69,217903743264660562530653118484),(70,215427258723198010165697937433),(73,14610042008051426533401),(74,933438224939442465862746030097),(75,129660873150806793201623057),(77,941364485729394785),(78,756693258285949060),(79,900817243528798345),(81,1107991623823188149),(83,95668316930076),(84,1062942429248536620),(86,1026926276613242904),(88,7379512865139014246445),(90,292180448849430019954954149907),(91,869291496448401504),(92,9003002016999425663123),(93,59487334344218904820009654034025472098),(94,519992334797597210414073269576043617116183),(96,1062975419631140960),(100,1387141674135920659),(109,106114214731872),(111,14648101936199520034845),(115,106113140523048),(116,122610244370528),(119,99515802738716),(120,117107988783132),(122,106115154255974),(123,99516071190556),(124,117108257234972),(125,1044961021121700019),(128,8449568168489088360492),(129,117107988668444),(130,117110136283164),(132,6641512495602214141981),(133,68916151172327463509745709),(134,1071984269495500896),(136,11363649245956488470569),(138,17946403570428333224464582416668008473),(140,103374594954741094015049759),(146,16321753078515690612342788),(147,6288235307460345269194200354848786),(148,129755862343825),(149,33234614855291837218351555659726741636),(153,7969952822024024621084),(155,9113520335360544202899),(158,7969961829223414095968),(159,869295344537772128),(161,527426234952074045781106040964),(163,73751596286481078164856964),(165,16845996158),(166,4807495642616532492325297731387433),(167,148568824826174063128862687240),(173,106115154387097),(174,1031424931324518553),(175,30528771529025053746700308),(176,900820541056557159),(177,105563317854293),(178,109961968525449),(179,100066833317991),(183,4320628669262429995081185035206685),(185,534850550051423518200377278596),(186,7969822190145161552008),(188,995351599520677933),(193,87421577486364),(194,102815008776220),(195,102814740275228),(196,120406926319644),(197,120409073868828),(198,9224218816400736805008),(199,4624884611591830072173177302851613),(201,1072082068140118048554359242776),(202,981871590588432413),(203,981886983952621597),(204,959370087005331625),(205,864795044786577437),(210,8154366159636503633965),(213,8117553799511812325472),(215,386578382959300113187698798991781612724244),(216,25942869597533353661171181106715396557194116964356),(217,17614360282431007803802349858273337364),(218,8449509606301105332326),(219,1031445266718949448),(220,88521089064988),(221,8449514115398290841644),(222,71637009232424592725155936),(223,1031441426146467993),(224,4624884616428787774266902621749293),(225,88520686411804),(226,121508719665180),(227,35667038335312349844840477),(228,6936696432327499284508),(229,8117288053044910587932),(230,8117414157133414563868),(231,66497856775236931906011164),(232,954873082366599253),(233,8117414157133011845148),(235,8449509611799603126368),(236,70126147119328881762574380),(237,4381532849058733664330256722583684),(238,8154330167673459834925),(239,52174369200956177065852290730133962756),(242,3800412115392084123673),(243,8701393906630612214259998047576086),(244,13909092758696585568276),(247,9224362949183414722711),(248,1004422578033614975),(250,65289373826115354689216608),(252,84628054247696038992486420),(259,69218862355207165412843616),(262,8117526766917120106592),(263,29016581061176261829951504),(264,1026926276613242935),(265,106113677910044),(266,118210050375776),(268,289951650992575631570385191306430402265113),(269,106113677910112),(270,55617340012333174358851612),(271,106113677860892),(272,4077180324432435598404958967734317),(273,106113677795356),(274,3813751410663866225511835162164636597715640345),(275,106113677393948),(277,936845490858737766),(278,106113677860960),(279,106113677795424),(280,1126035161470713952),(281,5940563244048148340765),(283,106114214789273),(284,1324114368425951271),(285,130869835760325128897200163),(288,619044375517414482605505691751),(289,995407681258299541),(290,124806919282851),(294,89464347776934416151158801),(305,35394103090108855724064149988968685584),(310,124825428221363991295082521),(312,70124486732194070666453036),(314,99516876611628),(315,125905155678252),(317,99517145063468),(318,4706063786954326470568547907051564),(319,135805055344684),(323,65289853477492267045396524),(324,125906229436460),(325,125905155432492),(327,6641584561993418833965),(328,1026919682362613805),(329,869295345208860768),(330,4706083584322330994627046051708973),(331,1126003273486491802),(341,611611296406903128170872504416),(343,92919941062758),(345,96218610196582),(348,96218475946086),(349,100616522457190),(350,100617059360870),(351,1067482317256614069),(352,783718705347706983),(353,102766701459447777629741085),(354,1612420065151197254),(355,819750800901554279),(357,102816619151471),(358,31737512881189049751379993),(360,69218567207305833075482668),(366,75566866754954021060403381),(368,959367338091946117),(369,59485042114987792789856810694053347332),(370,7121235925710293500000),(371,137454926880894),(372,883922437347187605057835679766),(375,990910676015915104),(381,8449424030210529992807),(382,574459795531526292528778248295),(386,126941712551537639015440429),(387,27203635112165480195047428),(389,68916667609103934547140649),(390,3501383071578177811993991674164262495066538013),(391,96218744381484),(392,102816082649132),(393,129204361715756),(394,869297544768520220),(395,71939794157208304476209255),(397,71032730632417732812112035),(399,129205234262179),(400,1053937981793255469),(401,1053944579064422445),(403,98960140623917),(409,28683330100590361112347419116522316636333254246404),(412,257522056795314166893839196185),(413,106115422920873),(414,13422501913),(415,3800421132487614603289),(416,130304812867628),(417,968391031161602144),(418,130304812621868),(419,6936768498718703976492),(420,8707709976289287110700),(421,8707655929794820931628),(422,8707709976289286914092),(423,8707709976288884260908),(425,513186687905433511558021189206218937540644),(427,8449568162993476640921),(429,1031424932129874068),(430,1004359347591594057),(431,3837337146881655611460),(432,8707800062026131628073),(433,130870905910181530754719785),(434,124825317383255969222696995),(436,131403519107230),(437,6493974569610130817120),(443,118209849516179),(444,1031424932129742981),(447,26599061526401721494249513),(450,56826413392393993112879148),(451,106114751782956),(452,7416388338886380355628),(453,8560190076241860485289),(456,106114751733804),(457,3837314614587719827481),(458,11879653420),(459,106114751537196),(460,9003042552144851132460),(461,513186687905433532412139160518914444959780),(462,974901),(464,125908041408556),(475,477901980746452708171297759273),(491,3837314614587988303897),(493,73751374894025347125379100),(494,9113538351958077005926),(495,55012323470488178161844277),(499,905310946544566368),(504,69217792367483099657945190),(507,564565040150818895572272250908),(509,6368991071057130167259431679688708),(511,9076870065234717753446),(512,11437373174605322534943),(514,1648386740299612203),(515,35667038249723614080606233),(518,75565722885669270118899756),(519,100616656592982),(533,93091014735465544235196441),(534,869294244153565228),(535,11584834534455803985946),(538,11585001168741595570202),(540,1071974922975166560),(541,486445391383560228),(542,968384431072108646),(543,103366643761306),(546,1032472521720003615055436611609),(547,1044956624216236208),(550,869295344537821337),(551,102258943959085),(556,990910129817165977),(557,959382731657486380),(560,14610109570293113913372),(562,106115557187628),(563,106115557187612),(564,1044961022799683789),(565,103916399665180),(566,125907840344228),(567,106115557138476),(568,106115557138460),(569,106115556016156),(570,103915995889692),(571,6789226075725204103294),(572,851282596234371101),(573,1058471820808724524),(574,12013019161),(575,8117540287061851127940),(578,6899884003474337529884),(582,959372835649953836),(583,1031430430157873305),(584,221505006782052518720837757383968545600017609749938194),(586,11363464595622852796441),(589,1031441426146467884),(591,9261364520422752084064),(595,5071211539351892587326175722651744),(600,7121271974300937355292),(608,6862657218163738320932),(613,1053962173867958469),(615,8449433037409784758374),(617,1126035161202278496),(620,1387144423049437220),(621,1044961021389742124),(625,4989970469709138336548312931524710),(629,7646686324320866824156624250544153),(630,2375275755993952124310053484815235127613464580),(631,118210990497894),(633,13423403111),(634,14362927207),(636,604186376438783948670746820704),(638,869295893756715104),(641,564565040593572278542518714396),(642,31133566489232894897692717),(645,106115556130860),(647,130307833151532),(648,869294244153262124),(649,1071986467176767664),(651,604185167217784900915444359316),(653,4624921768232153031584759398793244),(655,1062977068361703526),(660,869287643660591155),(662,129207045701728),(664,9224241334396658221084),(669,12544182333624451440660),(671,8117540287063797440674),(673,126941195970631135958433804),(679,3300891446510956668107783666904643088515596313),(680,116561655931021),(681,102266795728959),(689,114912724066400),(691,282115671778511759314903027814173254717989385557712900),(692,14027432032),(693,217895582830901704302031716372),(694,138004078862523),(695,14027399264),(697,1062977068898721937),(698,14026940512),(699,941364485729419361),(705,7859159753297432486037),(706,27204004159657835187290116),(711,9076770979995400216723),(712,75566940623001157109194899),(713,402911604487639949898563575517626958413828),(716,107598235323379625314517013),(719,56826413432934087079043224),(722,7221379649562506696173298448048133),(724,4706086065340823882561690524188725),(725,69219120699707185345888404),(726,51180957521533120325988270806143508509),(729,869295343664463900),(732,604186376438783949220636958920),(733,990910679573102740),(737,10330559516384881221640),(739,124824837894019089818902553),(741,8707894644215914078341),(743,122610110759111),(744,7121271974299058716716),(746,7121267455303181148204),(749,125907236102188),(750,427412266665259512521213538155756335022084),(752,12544222867120810532893),(753,302088503152122026567689191444),(755,12581071318170431037465),(756,7261949420227588158694346490978342),(758,84628386433217747979804692),(762,3726679198787327926308),(766,84627943648301887720202260),(769,29319144589005041095122969),(771,137455463284838),(772,119311441764448),(775,119311441666144),(776,119311441272928),(778,119311307448416),(779,119311307055200),(781,119310501748832),(782,977398781111894113),(783,128452095013248739093880861),(784,977398780306587745),(785,977397680794959969),(788,1022569605905550898165438816306),(790,126941712488478997090025498),(792,1031441426146566188),(793,13208837147802368516192),(795,16577650814),(796,8449455562006669238405),(798,609140252142318295131740078227),(799,9076897086833958805682),(802,1099007517064077481),(805,1044961021390094432),(807,3657725124163469272825985438473251806911848464),(809,56524071293059637711978541),(810,121510733455456),(811,30528623955072463063556116),(812,14228324417),(813,121510330736736),(814,129207985897574),(815,7933005281335362920544),(816,7646725943238417530594296628322328),(817,869297543761887260),(819,995415378107310109),(820,325349159708378895057096490936897555447904),(821,1099004218328064201),(823,1062978718166024294),(824,824258248953741414),(828,1396176911071617071),(831,122610245099616),(832,12617996333166656675859),(833,122610244640864),(834,1062960025931423840),(835,122609976205408),(836,122606217838688),(837,122610245099646),(839,8449514115399096279193),(840,122609976205438),(841,1004422578033639521),(842,1004422578033639551),(843,130857253314761),(844,128657693253728),(847,135255702618238),(848,122610379268192),(849,122610378874976),(850,135252481007742),(851,122610110439520),(852,122609573568608),(853,121510599204960),(854,121510598811744),(855,8191327260608715497568),(856,119311038685280),(857,999920078052524128),(858,4706086069572359507212711395901536),(859,999920078052130912),(860,999920077515260000),(861,999917878492004448),(862,990910679237263456),(867,6936818044362657087532),(868,65289927228429318027944084),(869,15369789542),(873,9224214307852299632668),(874,5071186779642752109867098759782503),(875,125359560679527),(877,102762568938416952952135700),(885,6936818042713389645868),(889,8449509609049883983916),(892,1062977070777794724),(894,1031442519617773607),(902,131404995551334),(904,9076870068534930620518),(905,9076870068534930358374),(906,1071984267951915110),(907,9076843043636752203878),(908,1396149973036736534),(909,9076870065234516426854),(919,51509978307092269850572739081467461636),(921,15638241382),(922,9003042542797995417702),(923,128108473950310),(924,15638012006),(925,15637749862),(926,828762948696719486),(931,1049464070926041191),(933,1126035162679566462),(934,15237542090670196015154),(935,1031444725486919776),(939,869298094524334124),(941,869290396399943708),(942,869298094523908124),(943,869298094457921662),(945,52174673550995853722001449922404261904),(946,609140252474319156062939545763),(952,1071984266475192422),(953,15906725932),(954,8449514108801690968217),(956,869294245697232992),(957,15906480172),(958,127555161014374),(959,130307430506541),(962,1612349146651205702),(966,16040943718),(967,16040943742),(969,3837314610739093487641),(970,16040452198),(971,16040452222),(972,131407411134566),(974,131403384602726),(975,1076488965479981159),(981,75564800543957036741820444),(983,421969742210547953280762540967829635670020),(987,71939794175218854493814921),(991,64382863906313925277614108),(992,1071959526054281313),(993,3837305606288819126297),(996,905332388095271008),(1000,12581228962302216781874),(1020,3726625148993857298457),(1021,7121285485096463597596),(1027,7121289991996572434460),(1030,131400095686697),(1031,16576921702),(1032,3837305605739063255065),(1033,16577388670),(1034,16577650790),(1035,16577388646),(1037,71939794134682059196989536),(1038,10921269720586299711496),(1040,89464348029142593159110664),(1042,841837614647162787488694763540),(1044,124825649640847370432765997),(1046,16846250110),(1047,16846119038),(1048,125908377215072),(1049,8781519474979167518816),(1057,1107991623487627430),(1058,1126035162746568830),(1059,137455464202366),(1061,15973728382),(1062,463922444504809545),(1063,13208332681419566948390),(1067,8449437547608025669768),(1068,106115020038172),(1069,216056316706820),(1070,1031441426146468003),(1071,218255339962372),(1072,4990047234988744256248665376858214),(1074,126033025614159698469126149),(1075,224852409729028),(1076,224853215133712),(1077,135255903658110),(1078,31435797948646748888268820),(1079,1126020315647819872),(1080,3481897),(1081,3514653),(1082,3542139695506580029456),(1083,3547417),(1086,968375087236792473),(1087,963858841145106578),(1088,215507366297616),(1089,15237393441090730926099),(1090,1062978720246399102),(1091,990902431893364832),(1092,8117553798958835507296),(1093,9076798001594171465878),(1094,126034501605920164077404172),(1095,58337607591931672511496360),(1096,14499546213186808733714),(1097,3394592769463074332697),(1100,94019519832167),(1101,124825391170232264060862499),(1102,106115489857580),(1103,8449568162992671047782),(1105,3514649),(1106,84628386370166254490329113),(1108,96768365674598),(1109,106114214510694),(1110,3547421),(1111,4605602077819237059190709537260050524292923417),(1112,25692736069540179337207812),(1113,126034243351505880654127133),(1114,65289927250955012343316576),(1115,68625188548609412263343565637392457801),(1117,8449433042359063699500),(1121,75566940623001156840759443),(1122,609124836751522564137753616413),(1124,3547433),(1126,14610298713230186733602),(1127,7121267464103233831008),(1128,1071967224044961894),(1129,3481901),(1130,3547437),(1131,8412683682045311631456),(1132,32704556153697492603533131002793633204890478346265),(1133,869297544768987180),(1134,69218973125745250625986708),(1135,3350833),(1137,11437445232199628939305),(1141,137454725554302),(1142,292185284737243469905697939481),(1144,3449143),(1148,3383611),(1149,3416379),(1150,130854434562174),(1151,3547451),(1152,108203214755541699262930991),(1153,1022576859681883557470640087078),(1154,11363433064927097757721),(1155,29319144620534637137338409),(1156,950371684984594581),(1157,534854781291855219797137703048),(1158,968374537346687123),(1161,3187055),(1163,3219781),(1169,180877582467160),(1170,3514697),(1172,12953460894),(1173,1769974583719051309),(1174,117658147291287),(1175,89464347790447414392070149),(1177,3726625148993857298473),(1178,3481959),(1180,8215217717723365528774725096161300),(1181,9224480048271284674723),(1184,29017208385583305726230532),(1186,8449568162991462678572),(1190,3514709),(1192,3383639),(1193,31434764804860238193000473),(1195,15906586668),(1196,314467297569306890674326806566),(1197,8560320691627378516121),(1199,1130522268021661844),(1200,9002880406064719110292),(1203,9076897086833690108051),(1204,65289853472986468395065491),(1205,3514721),(1208,1099008066819752038),(1209,3449189),(1210,2190757759251544686370865824809028),(1213,3383655),(1217,8707894651364685938852),(1218,11363442076524398977029),(1219,135802304028826),(1220,6652887872659338177943479205044241),(1223,8117540282665146777696),(1224,869298094457823392),(1227,7859155248047396642860),(1230,120409141239955),(1231,1130506872711053460),(1232,9003078578194030895252),(1233,7121235930105386532904),(1234,218256615301124),(1237,3449209),(1238,8449478081654275063852),(1242,959372835784400924),(1244,8449599694789079015520),(1245,3383679),(1250,105563317854232),(1253,117661167190105),(1255,117110136389781),(1257,206715098832921),(1260,130870020457456594485321764),(1262,1071984266475348105),(1263,1022641234502095135462077472793),(1265,11364032074464669016093),(1268,869295345543938092),(1270,109962437927015),(1272,138001058816166),(1273,8781713139110066520108),(1274,562203297226368351743966718439428549238806),(1277,574473397570472579474476269700),(1278,31132976130364993710759965),(1280,824258248282677313),(1285,102266795630643),(1289,905316444572622988),(1291,8560320691627378516131),(1293,869298094457921632),(1294,4685936913866316767273),(1298,103370500061300551664197717),(1299,1265576372383326249),(1304,12618036868861838114889),(1305,11363464595622852927529),(1308,8560320698775345209508),(1309,8781713156154846675041),(1311,130857723297937),(1312,7379152539778986352665),(1313,14362271847),(1315,7416419872882415575084),(1317,10330505466592283009044),(1320,70125372252478500045627436),(1321,115460643593078191449555006),(1322,842273747377504358),(1325,117657945514073),(1326,137455464071294),(1327,8707705475438841454636),(1329,1693418337855938585),(1330,65289927250954464466985112),(1331,3416373),(1332,73752924555641026247819410),(1333,1693418338057461785),(1334,3911115109376611991556),(1335,3416405),(1336,1387141674270367764),(1337,3481957),(1338,267426484283500700389649825833),(1340,1697253593662491852804),(1341,47189459978138878384724701075998933008),(1342,8707894628271988703377),(1343,3383607),(1344,2941285),(1345,869298094457692256),(1346,106115020169260),(1348,84628386433234242399084569),(1349,71334777741484991117131820),(1350,108202919603130170765549609),(1351,1099004214502015020),(1352,1044961022799421484),(1353,106115490054240),(1354,3726638649896664899604),(1355,1099009166331715686),(1357,100067035111527),(1358,65288746551240207293907040),(1361,70125409069397757016703121),(1362,4828678943751653043220439213687511945685704724),(1364,60755311598652749063069798),(1365,15237560108916392214578),(1366,9003002018649833939091),(1368,8191322759758202986592),(1370,4624931672357409889326385618821216),(1371,3547445),(1372,8191345281055680061594),(1373,84628054382817221684649992),(1374,16040050790),(1375,41542837540674451530038806990527070304),(1376,8671001156069300281388),(1377,1108011414159958118),(1378,959370087072440467),(1379,9076770979996407218326),(1381,3911115109377417396240),(1382,1387164214527172653),(1383,1103488024128643116),(1384,255037713276658311368978759705),(1386,1071967225186164832),(1387,16443154516),(1388,69218419556781605782618156),(1389,1071986469257093289),(1390,12544222866020157857812),(1391,4706086072897311371058759033307300),(1392,1603338098971279396),(1393,13134568225872584286281),(1394,468424944620576788),(1398,1031425481080111148),(1399,9224218816401341014060),(1400,534855083523274103454310801556),(1401,9002853380617388851244),(1402,12544177830023884120084),(1403,1531271707766587412),(1404,9002997515050206527584),(1405,1031427681110368419),(1406,102258675392541),(1408,35667149038294789903327252),(1409,3416421),(1410,106114751733918),(1412,8560158545546373832840),(1413,5071211541165059937815837818896562),(1414,101167352037526),(1415,869295345141883030),(1416,1396149973036736550),(1417,1071986465028489260),(1418,968380035307593881),(1419,1387138925356941332),(1420,35667148984234000980934681),(1422,8560320698775009566884),(1423,12550824068),(1424,106115422937269),(1425,85837312243827926678839308),(1427,9076757451603191341205),(1429,1031423831812808851),(1432,9002857884216949112876),(1433,38386530984999625062400029),(1434,1058449279075934252),(1435,98960409075757),(1438,6789226070776260771984),(1439,8560118009301034098824),(1441,3800484190580187258921),(1442,16845856894),(1443,567041827846159142921621119124),(1444,35666890729827963559452697),(1445,131403116462125),(1447,1531341526754951188),(1448,1130529414847176891),(1449,1062977070777671843),(1450,31133566426172603503026196),(1451,968375087236792470),(1452,8707908163813708046537),(1454,89464311009550906924777497),(1455,1693408991134523433),(1456,75566940582470409327886514),(1457,1396185707433091094),(1458,73753145997634154232348774),(1459,94905362591999278646181930),(1460,126033763704625419623104532),(1461,484580203336479633740105084101842656444420),(1462,11363649242107526488089),(1463,103367511432038939215175702),(1466,1603340847884836900),(1467,495452590436966473),(1470,8781681621609257156710),(1471,8560248627436069265541),(1472,8449581680390569140357),(1473,8707921674611717644457),(1474,1099007517265797316),(1475,11879653534),(1476,122608030015634),(1477,3984951630217771130905),(1480,8560320698775009304709),(1481,1031441426146426982),(1482,8449581680390569566304),(1483,446491011316805195399534578862154670743560),(1486,869291496448458905),(1488,8117553798962057125984),(1489,3837319117087701352484),(1490,7261835529744121383076156460572708),(1491,869297544097431596),(1492,89464311135655545251635236),(1494,1693410641006108727),(1495,11437445230550093021225),(1496,1031442525658071142),(1497,7971828866552503242797710313955362),(1498,1387141124380270633),(1500,119859250946199),(1501,7859263336088996159640),(1503,11437512782895236112425),(1504,4706086072897495897044092261384356),(1505,56826413396897592673140780),(1507,1107986675685204131),(1508,1062963874758991916),(1509,869295894964846688),(1511,206715098931273),(1512,26296424243129542303260697),(1513,732891635790272556924393431063),(1514,9261328500421825994916),(1516,14899200111),(1518,89464348038156389416509448),(1519,11364032118995359801380),(1520,106393699810843989130215456),(1521,3837319117087701278755),(1522,102762421346442267177754644),(1524,10957762314144546209800),(1525,106114751643692),(1526,968375087236694163),(1527,8449455562006669197356),(1528,8449478083853298319529),(1529,828762948696875110),(1530,226507315019864),(1531,170981977817176),(1532,109961364119641),(1533,9261296970277437530260),(1534,777464730353653584870536093709),(1535,1076429586952806473),(1538,1112510068736827588),(1539,7121289982101303795756),(1540,1387210943368503321),(1541,11437373172956055093273),(1542,1071971074013733022),(1543,126033911292098154030465044),(1544,11363649243207575085076),(1545,16624427273292065200537604),(1546,12544339963460102823956),(1548,4624924244112231615853911271088281),(1551,8191345279403995955228),(1552,1058449279075934362),(1554,7932901677101242024083),(1556,1004398384079945824),(1557,7822153657564995403805),(1560,217895582757101217208311382024),(1562,106115422920857),(1564,128654337433645),(1565,869294245227429932),(1566,227807566732857313112256561172),(1567,534850550051423522048869318800),(1568,604184865318429938479321849900),(1569,905329639316308121),(1570,84628017435285878737109000),(1572,213857293451268),(1573,9002880403315805683756),(1574,134701919838310),(1575,65289410679057909309022236),(1577,7221003337553774560498457678463020),(1579,106115221495968),(1581,31435465907253421579608084),(1582,986391685037965340),(1583,10921215660898096848934),(1584,103367511405016791560798230),(1585,9002997513396912554080),(1587,1031427131152957484),(1588,8560284664479895593158),(1589,9076793500193768792262),(1593,6752323570481449033864),(1594,7969952814325564178460),(1595,1044961019644944517),(1596,8560320691627646812204),(1598,15237582595026074394666),(1600,3726638652645578285097),(1601,122609975935072),(1602,9002997515050206527516),(1603,995415378645057565),(1604,106115489988641),(1605,729667262273962068),(1606,9003002018100078125084),(1607,106115422748716),(1611,11437445230550093045801),(1612,589386341256043423616385643722413902561284),(1613,71335294322379397130362976),(1615,105557210341421),(1616,38387305910397901178519568),(1617,9002970490149880463388),(1618,13134550210373220933668),(1619,1071986467175972960),(1620,1044961020786016300),(1621,130856716443824),(1623,8449455549359735218220),(1626,1107986125795041427),(1629,7121289985950198472732),(1630,106114550341785),(1631,869298093518168092),(1632,7932928714643804110992),(1635,137454926413926),(1636,1067482316921069746),(1637,16778248294),(1638,1031427680908894356),(1639,574473397053909695618212077732),(1640,1693418336983523369),(1641,8707894651364685422636),(1644,89464311009554755215458329),(1645,71937986142083756294193196),(1646,138003340689534),(1647,13691240550),(1648,9002880402215488741524),(1649,8781695138458540515430),(1650,886420382720331309042683936869),(1651,58337607591931671437574188),(1652,84628054184644544429211665),(1653,125906228920364),(1654,51511966255614090670908775577913057330),(1655,124824727087445609443172371),(1656,13872483023717459632153),(1660,1396185707433091110),(1662,604184865318429938479321612420),(1664,9002857885867424636972),(1665,1062975421309165769),(1667,314463369556517323107945578504),(1670,126033652970105136648265733),(1671,7859263338287885090860),(1672,954878033189175392),(1673,99517815996548),(1674,810740302977589293),(1675,11363577188362316300313),(1677,9003002018100078084192),(1678,742796666782169733297973993489),(1679,89464348029135995418124293),(1682,84628386437713650757304337),(1684,869295345543938076),(1685,487335863019468834027238653766407148609561),(1686,812120101421584147895967686673),(1687,1031423831812890668),(1689,137453853139070),(1690,963857191877664917),(1691,1387190602403561508),(1693,107598382910851810972770345),(1694,959369537114906668),(1695,13134568225872584024105),(1696,869295895299751964),(1697,7221379648655221950059385349939220),(1698,64382421166437909583265888),(1699,1693400194034868265),(1700,12544222869320035377172),(1701,7822230224806176006290),(1702,7859182270745813352492),(1703,7971828803990444490275611287429138),(1705,1022641234502095135462077472788),(1707,10920801276951391404057),(1708,4949358608175768597010310904315948),(1712,51510160994855627351303945042962546692),(1713,12215287927),(1714,11363577188362718978073),(1715,9003083092240293970125),(1716,1540282755446382614),(1717,84628054184644544429195281),(1719,11437512782895235981337),(1721,10920940892388331905032),(1722,8449568162991865798759),(1723,9003074083389556687011),(1724,1126003273486491818),(1725,619026846056127573486665531544),(1726,1783461189653897241),(1728,89464347821974261319671843),(1729,1126030763625996414),(1730,14899601534),(1731,8154330176474586267744),(1732,767592042776271838820677640217),(1733,12148170884),(1734,12913288357932669026327),(1736,869298094457749657),(1737,1032473428561955796012945842181),(1738,1071984266945257574),(1741,7220795340956863731536012347850756),(1744,4021845121112090124306),(1745,106115489857585),(1747,49183403438341793131292977990675447833),(1748,126035018231857714397929491),(1749,12544195846072802246685),(1751,13134563722822712401961),(1752,869297544769175596),(1753,1783460091014864912),(1755,12544200349122673451028),(1756,7969961824275611672678),(1757,28412966877252667945926681),(1763,584362711161498060632718368812),(1765,51513588684945883987831368965108867097),(1767,1022435876964696212),(1769,122608030015637),(1772,7896107283539995852903),(1773,119997251173940307905888301),(1774,12282388612),(1776,534855083855360537176006926472),(1777,7121267469050499432550),(1778,1387141124380139545),(1779,84628054184646193965113349),(1780,604183656060523896177241456840),(1782,73752592536779442850381972),(1783,11363649242107861999621),(1788,574473396648049796948838629472),(1789,8560284665579138719889),(1791,8707854107422362206348),(1792,12544200349672429297683),(1793,7261360160768445546277880891457540),(1794,3837359664329901973529),(1795,1004423125104984160),(1796,1099007517063979172),(1798,292184982358124542765692166180),(1800,8449478083853298245780),(1802,9076829517442761146470),(1804,84628386437720248095547414),(1805,1107986125795172515),(1807,25691961333322227715874838),(1809,14228652184),(1810,11437445226701668032534),(1811,905329638778912864),(1812,2393542227302386202213211216969736),(1813,604186074354943536047022768328),(1816,604179726793211598816805068946),(1818,74355727132373219955335271),(1819,9003002018649968648388),(1820,103367511432038939215175750),(1821,89467152236011009591320584),(1822,609131789255712101706524459157),(1823,9002984002601856040981),(1826,9003002018649834405909),(1832,31133566489239492302782484),(1834,1112507869512106132),(1835,1031449121452834983),(1836,1115663763749165848855449471942660),(1838,4787228078621724427730910991917100),(1839,31133086752279891898900521),(1840,905332389907341457),(1841,1062975420101042345),(1843,31435871731112846156939289),(1844,562187348295793579882683085095202246246438),(1845,128657693253660),(1846,106115490054297),(1847,609131789255712101706524459154),(1852,2924825),(1856,1108014716520022118),(1858,4353895527688316682276),(1859,12214247475),(1861,936845491261218917),(1862,3984960646214125461545),(1863,30528771542542449228791813),(1865,69218936178212807294337126),(1866,8117553799512282366048),(1869,869294245227552870),(1871,107598382910851808959569961),(1873,31435797948630255207292957),(1874,9003002018100078477408),(1875,71335036009419418331635880),(1879,101167352012902),(1880,3984965149813752881188),(1881,25390246441303525124358148),(1882,3837377677628094578708),(1883,933438225419107352476956139556),(1884,35667148997742050480013348),(1885,968391031162069145),(1886,7221379650771543236786418746949652),(1887,11363649242107258019859),(1888,71333560175304735185993772),(1889,3837337146331765317661),(1890,3837319117087835594788),(1891,777463219196379063835288641562),(1892,16845996219),(1896,125905424130194),(1898,954846687443263509),(1899,103916399665196),(1901,8449568162992670687328),(1903,959382731389051049),(1904,100617462030438),(1905,7416419880579332604062),(1906,7416419876731041906841),(1907,9076626847213527654544),(1908,1126002722589589636),(1909,1067478471247413351),(1910,1031445275377049801),(1914,8449514110450958409861),(1918,8449545644995675234437),(1919,9003002016999425630355),(1921,869297544702009388),(1922,604183655912936430039030988932),(1923,99517145063570),(1924,7859263336088862007444),(1926,22065110055974098377670681),(1929,32040260867454665727688722),(1930,812120101421584147895967424520),(1931,2693490376279687766041),(1932,102762421346442267177754649),(1933,604184865318240770800217137285),(1934,8191345275007225151584),(1936,8707894644217054699668),(1937,9076640358562769789097),(1938,574464631308560197744541761668),(1939,6789226075724600008856),(1940,75566940623002805772673187),(1941,102762421305909871135760404),(1942,70125113998062017867710609),(1943,11363433064927097757716),(1946,107598235323386771469148165),(1947,84628054144112147782877203),(1948,8449581680390569533588),(1949,125906229436562),(1950,84628054391811776824156179),(1951,881478295150072605618696093732),(1952,1693418338057363481),(1954,65289927228437015951573145),(1955,99135939067030405934293000),(1956,8449568155845845475372),(1957,9002839869819446394901),(1959,206715098947657),(1962,819752450236145826),(1965,9076667379610442473622),(1967,15906676954),(1971,75566866754954021261688934),(1972,8781713130314444120229),(1973,1099007517265797284),(1974,113944653095951862283403284),(1975,824256599484973158),(1976,8707921676259642646630),(1977,1058449279075893423),(1981,12544222869319833788445),(1982,7969898771131109802080),(1983,107606942218116409842016276),(1985,11437553330685313736729),(1987,130857454641328),(1988,869297544702009446),(1989,8449599694786998206597),(1994,762603709034301523601597472788),(1995,71335072952453208495915140),(1999,74357498213481072429416550),(2000,544759813796547567840174211168),(2001,1387141124380196893),(2003,1572991),(2005,32644797613770723155132457),(2006,28412966877251568434323481),(2008,11437512780695071825939),(2009,1031430429688012966),(2014,4353918045686252249124),(2015,124826092412243085021896759),(2016,1067481769849749549),(2017,9076798001594171441305),(2021,9002857885317668741268),(2024,9002835366218879410324),(2026,124825317342716425280978979),(2027,117112149655684),(2029,11585127268431583174698),(2033,103366958029716727928602697),(2034,106115490046105),(2035,1842001386934575125),(2036,11363442076524667445268),(2038,8117526769666704064608),(2039,128657692196892),(2040,8449599696438547783828),(2042,15906676780),(2043,121510733455388),(2046,16322195845417702990692356),(2048,121510329843740),(2050,4827787950300406179649483396931681),(2051,9003002018649834406021),(2052,103367511405016790553763859),(2053,1026932878649893001),(2054,30528623901022121380716589),(2056,73752592536779440232890396),(2058,12214788199),(2060,819750800968704165),(2063,1765480330611736622),(2064,88520954478620),(2067,1387210944174006292),(2068,1572961),(2072,11363487112520941248532),(2073,125909316288644),(2074,1053968221517553861),(2075,8449437547608159715474),(2076,117661972979867),(2078,8560284664479895593096),(2081,113945095817803035383988232),(2082,1648386740300103743),(2083,604183655912936430039031128212),(2084,13134545706773861965860),(2085,1031442526463664276),(2086,106115154387046),(2088,125357748953229),(2091,14462634679850527547410),(2093,11437553339481406758953),(2095,819747502366695583),(2096,1031448573777617060),(2098,9002839869818506780819),(2099,3914970575483541187373877135409196),(2100,215511124738119),(2101,22064925534484117701410825),(2102,9002880403315805683860),(2103,1053962173599522912),(2104,70730351792736313047326816),(2105,9002835366219215044756),(2107,1062975420436652134),(2108,4848070355068280757613172922318951),(2109,126038670552069171094781972),(2110,74357719601438150637248614),(2111,1126003273486475434),(2113,7932969247040450404496),(2114,10920801280799883427865),(2115,1004420926081728608),(2117,101716972716072),(2118,99516675170332),(2121,1531274456680013844),(2122,13134568225872583958569),(2123,12618036868861838139465),(2126,7416415375880193605790),(2127,11363649242107862163485),(2128,4353791929502516191257),(2129,11363577188362450542617),(2130,206715166064693),(2131,5679683810836719810398215905419272),(2132,75566940623001156505231507),(2133,106115489931424),(2135,869297544769216608),(2136,767553956484434837747664027652),(2137,1387155418501259283),(2140,6368991071057130144741433542836228),(2142,13422633001),(2143,106115489734752),(2144,100615448084504),(2146,74357940935341590908985527),(2147,4949472509238775234862699766775945),(2148,75869098178331381450965140),(2150,31133566376635756515336233),(2151,108312969625746),(2152,8449599696438547390597),(2153,828762948495499414),(2155,70125815077932806009831520),(2160,99516876472364),(2164,12953460780),(2167,89464348038143194538729480),(2168,9003015531098185310404),(2170,84628054391811776958373896),(2171,8449581680389965389993),(2174,118209782390937),(2176,98960409075741),(2179,13422501973),(2182,94905362591999278646140963),(2186,792729753094504550),(2188,121509792972828),(2189,1103500119159267481),(2190,15237474508084322050083),(2192,990910679035936864),(2193,783718705347731559),(2195,703177749821822151431014260755),(2196,68916704772859192939429984),(2200,8006828286427287388256),(2205,106114550341728),(2212,32039338390617948640468996),(2213,999917878290677856),(2214,7969961828124573556832),(2216,477900472504164619534889803879),(2217,9076798001594171441248),(2218,75566940623002805772705955),(2219,31435797948633004120645677),(2224,8449626716386238996644),(2230,8449577176790941769861),(2233,8449478073406595055712),(2235,106115490046121),(2239,1947269793086627482792637315137564),(2240,70125888882923499357519968),(2242,990909029500059744),(2243,67103500519891230627397728),(2244,131406270922854),(2246,6973324171806777974825),(2247,95668317397088),(2250,103065279977135281921474582),(2252,2089338282383681990406944527196185),(2253,64382421166437909448949856),(2255,604181237950558181843465830497),(2257,56494339996463878801160818438168526852),(2260,125905424130092),(2261,124804368728166),(2263,71637488919836350890975380),(2264,1058473469204021350),(2270,128657692295196),(2273,869298093988102240)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481076 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fdc4098b2720e5 0x14bc5dc8670848f 0x138451a85050396 0x185452284b320a2) (w 0x11ac0538d1b0b82 0x400408284750266 0x3b7c17087f7149e 0x9ec12340a78332)) (q (w 0x2c05f844884df 0x1fc47708bc70dae 0x9bc0cd8b450e7a 0x3b7c0cc8477014e) (w 0x1fdc845881305c2 0x11f41088a071432 0x17c16480ad0022 0x12aa01ac0351456))) (q (q (w 0x17e23882270842 0x1d7a047c08f00fd 0x2d1483f40a788de 0x121c04740ad88c6) (w 0x23e58882d505ae 0x74a05fc65b2241 0x1ae429a81690a96 0x29748de882f0d6e)) (q (w 0x1e04009880f0f32 0x1d5c5f586891096 0xd41168473095a 0x158c0a5416993de) (w 0x18dc64186bb14ba 0x177c2f28a35148a 0x1cb40718a951d6a 0x1e64423419984c2)))) (q (q (q (w 0x263a108c80f105a 0x17bc51a85350cb6 0x9be64180e9148a 0x9be13786990d6d) (w 0x9bc10882a3011d 0x239c53f8871177e 0x142c640811111c2 0x1cb440184930896)) (q (w 0x84429a408f84c2 0x1e0432d86550026 0x2fac344884b0d6e 0x28f430b808f095a) (w 0x144450381690332 0x293c4f789d1045a 0x1f54303408f806a 0x12b42f7918c82d3))) (q (q (w 0x1a246418929148a 0x2034443884b146a 0x293c02f8a0703ba 0x17e01a822d13de) (w 0x281c52285ef1d45 0x212c51a84211906 0x77440688871066 0x27bc4e8872d00be)) (q (w 0x17e01a8a4f011e 0x23e11384730959 0x113416083c31eb5 0xe1c01481318262) (w 0x106c257839717d6 0x274450c822d1026 0x1ae20ccc05f006a 0x13f441986890f52))))) (q (q (q (q (w 0x8b420d84af03ba 0x17c0cc89d11432 0x470a02fc035149e 0x11bc214419995de) (w 0x35ea13dc4af095a 0x11943638db120ce 0xaa613d913b168a 0xad638e871f0ef9)) (q (w 0x7dc5108de70e5d 0x23c13d82a919d2 0x29fc4a888770d02 0x47c40f89a71366) (w 0x320c5f58a450be6 0x27bc0a2866d0d12 0x28f213dca191006 0x9be2ef85ff04de))) (q (q (w 0x9ec154c80d1095 0x293c39680351432 0x66213dc05f13de 0x3794604850b168a) (w 0x17cc40f89b3156e 0x320c5f58a45011e 0x27bc527872d0d12 0x29c503839d00be)) (q (w 0xcf20ccc03504f6 0x1efa167c5df20e2 0x115455b82271a6e 0x207c5d189b30896) (w 0x2c6451e865b059e 0x20b451085350752 0x6646998b45105e 0x29c503839d04c2)))) (q (q (q (w 0x293c396803504f6 0x41a20ccc05f13de 0x34ec371892b1e26 0xa6c15187cb0b02) (w 0x1a0413685cd0b92 0x269c4a8825d023e 0x207c4d48b031b5e 0x9b639688010be6)) (q (w 0x1b43b484b31bfd 0x3a1429a8a35120a 0x2ffc50380870616 0x2c8435286070f1e) (w 0x9740a28b4511fa 0x26cc55b80e90d12 0x200439685f3103e 0x7741368a191026))) (q (q (w 0x27bc3368c83148a 0xd4527819900be 0x1423f8a3c80db 0x44c0a086a716de) (w 0x102c5e584af056e 0x281c1dc84131086 0x24a40368a21176a 0x9b450c881303ba)) (q (w 0x269c4d98951156e 0x29142f98801103e 0xd433686891906 0x27bc527872d028a) (w 0x286202fc19900be 0x3c72036c9ef0552 0x14d40ee87970ad2 0x34cc425882f105a)))))) (q (q (q (q (q (w 0x293c0cc805f00da 0xf240ca405f806a 0x11948338441087e 0x1e5c56a406d968a) (w 0x66623384ac832b 0x374c0e9427b844e 0x1b20e7c06b039e 0x110410d87e30462)) (q (w 0x2d14232906719ce 0x10644678c5680db 0xaa61c8808e8463 0x12b422582b522ad) (w 0x2882167c2a9044e 0xe7c16742d5864e 0x18dc26942cf940e 0x9bc2968a4485b7))) (q (q (w 0x9be11382cf0be6 0x139427782c51095 0xb1652283431906 0x207c7a085f3147a) (w 0x26a45318a35056a 0x30244708a6712f6 0x281c401839100da 0x107c21289d104de)) (q (w 0x293c01a805f1432 0x3a8c38f88aa80db 0x28f43198a44859f 0x25ec16785ff0be6) (w 0x1b47f482cf91c2 0x281c4e8826f01aa 0xd402f841f084a 0x3ad2036ca19149e)))) (q (q (q (w 0x293c51a818f1b42 0x9be4e88a3d01ae 0x207c51a85f30589 0x28f44bd89a914c6) (w 0x302440888e114ce 0x281c510822d13a2 0x23c6d884af056a 0x28644018391150a)) (q (w 0x1b4527803500be 0xbae1138c56858b 0x427a176c22d18ad 0x3912167c3a7059e) (w 0x54c51e8ad70af2 0x254443b8b6f0b92 0x1a9c40f89a71366 0x12bc15a81f70d46))) (q (q (w 0x17cc3368689160a 0x315c3cb913a856b 0x47c15a82f39096 0xad61678a071006) (w 0xad45228c8305e5 0xb1417582ed13a2 0xd402f8a1900da 0xd402f8231149e)) (q (w 0x17e3ce8cc6806b 0x1fc2036d0290069 0xad635f86c1101e 0x338c21e8b7f2355) (w 0x193c0ab42c589de 0x355a167c72d007e 0x4292176c03f214e 0x17dc071864d1eda))))) (q (q (q (q (w 0xc2e31b884685e7 0x3f2a1c3c6470c59 0x134005439781ee 0x19f4048869c8793) (w 0x11643d8963008a 0x10da048c1131115 0x150a19bc337033e 0xcca1fac0670ab6)) (q (w 0x240412a83351a5a 0x10c419b819f02f6 0x3841fa8307086e 0x23e446a894d17ca) (w 0x25cc3e3857d0afe 0x25d44b7897912ee 0x12e432686c115c6 0x36ac41587d0833f))) (q (q (w 0xcbc59143358afa 0x29cc82486df0662 0x12e44a7894b115a 0x315a197c6c11e32) (w 0x230a19bc425043e 0x3a8c50743f58c6e 0x177c34e864d1406 0xa540168b7f0a4a)) (q (w 0x2a016c059149e 0x3f04349882d07ea 0xb414083e50efe 0x25ec4b5870509ca) (w 0x1ffc5ba896f12ee 0x1da4775866d0e3e 0x1ed47c3884b0ab2 0x92c2548797181a)))) (q (q (q (w 0x2cfc14c81f7042e 0x310c62b8ee505fa 0x56c360839f0e8a 0x1b419b8059084a) (w 0x4c2016ca4f006a 0x85e2578929071e 0xcb44f789d91431 0x10ec40f8ba31366)) (q (w 0xa0613387ff0e3e 0x2ea4088832d1a75 0x39a446088e112de 0x291415186370b0e) (w 0x17ac50c89ef147a 0x3a1c14085df0bee 0xa0638f86c104ce 0xa5601a8a4f140e))) (q (q (w 0xa54409841b042d 0x85e036802d043e 0x38945d481e1006d 0x3eac53f88710ed6) (w 0x5486688e111ce 0x5613383a70222 0x32f40278131010d 0x11e2027c41b1026)) (q (w 0x204c7f2804f0d4a 0x4c601689ee8223 0x117c50c8015149d 0x13a00ac4f7140e) (w 0x44400a42958f2e 0xb410b81450262 0x2164036401580da 0xcb62c38e68842f))))))) (q (q (q (q (q (q (w 0x28f452283af0c6e 0x177c2fb85eb1442 0x1b0484a843b12de 0xf96151825d0e3e) (w 0x7ec243812303cd 0x207c75c89b1006e 0x159429a41238bd6 0x24a441687b903cf)) (q (w 0x18dc3458691108e 0x28844258123148a 0x20341f287690ed6 0x1ffc38f80130546) (w 0x20bc349412384ba 0xa54423884b010a 0x7ee40990fd009e 0x4c461a81231432))) (q (q (w 0x1b401a8a4f042e 0x12ba00ac015005a 0x8ec4bc402d871e 0x29b41839049054a) (w 0x6cc06780e11b42 0x24840cf876d0ed6 0x12e4459833512fa 0x1ffc38f86c10c9a)) (q (w 0x48e1d784570c02 0x32fc225900d1431 0x2862098c60102b6 0x28d430081311d46) (w 0x27bc503815b0e3e 0x4442338fe48263 0x2e945da8a191442 0x26cc4bd8ab71192)))) (q (q (q (w 0x18045af8e85134e 0x97416487ff146a 0xd45278a070262 0x199a098c01500da) (w 0x3f0c3458c190a9a 0xd431b860d08b2 0xf220cfc06d0842 0xa6412582f520ca)) (q (w 0x1b044bd884f0876 0x20c03d41b38c02 0xbc17a8555058e 0x41942e0800b009a) (w 0x2dd436f824b0966 0x2b5c36081b312de 0x293c38f8a190246 0x407a017c0ff1e12))) (q (q (w 0x213c3c2892b054e 0x139c360897b0c52 0xbc5fa807b8ed6 0x3fc670819f148a) (w 0x48c1d78a3d15ae 0x28d43008a191442 0xd442c8c35073e 0x4c4210801509e6)) (q (w 0x56c3ff8a4f0e3e 0xcb2017c9ef00da 0x67e4d386370c1a 0xebc6688a45147a) (w 0x28641518b430246 0x216461a8a2103f6 0x1c8c3ff8a350c02 0x54098802f0592))))) (q (q (q (q (w 0x293c360806d006a 0xbe0048d4a802b 0x1d6a091c0d51fd1 0x1a942568a5d03da) (w 0xda2098cb4508ce 0x297425584a903da 0x6ce5a28467108e 0x305403183050665)) (q (w 0x35c25f89df035e 0x26ac102864d1646 0x26cc45689a711f2 0x18e22b89a914de) (w 0x564261892b0089 0x2a2406b8add13be 0x6be102864d1e32 0x193406b8e012345))) (q (q (w 0x1eac18c8b4a842f 0x261c11184410f82 0x119c09884ad0fc6 0x61414b423b968a) (w 0x8ec1cf89290502 0x28845a28b6d08ce 0x29ac4d98ab7159a 0xa063ff871f13a2)) (q (w 0x281a182c39f0475 0x1b401a8a4f0502 0x11c42544281802a 0x145471f8158860f) (w 0x1e5c17e80310a3a 0xc663a287b50f7a 0x177427d83f902ad 0x1b0441487030e02)))) (q (q (q (w 0x25ec47c83af1016 0x36cc858432d8e42 0x2f844254335875e 0x1d143dd855906d3) (w 0x217c19a43e5873e 0x2c1410984aa87eb 0x27bc238841f060e 0x10ec12a8062860f)) (q (w 0x2c8c0d785a700ca 0x21dc22b864d01ae 0x26a453789b3115a 0x29fc6b789b112d6) (w 0x181438f881f134e 0x362c7a540638ffe 0xbfc018805102b2 0x157c1b441af8e8a))) (q (q (w 0xcb442f8781066a 0x29fc22b8205224e 0x3142f68a4485ff 0xfd2196c5bb1c6e) (w 0x54c0ac81170076 0x18842c385c1018a 0x187c17f8643065a 0x9a425981af146a)) (q (w 0x10ec36f824b04aa 0xe7c20f82050d82 0x21dc4d38a7f135e 0x26a458189b3115a) (w 0x1c7c40f89b112d6 0x3c1a134c6050ffe 0x6be0d783190b16 0x269c742889b05fd)))))) (q (q (q (q (q (w 0x25ac4d988ad10ee 0x18143ff881f1362 0x6c438f86c10036 0x26cc4568457040a) (w 0x1db430287ff103e 0x1c7c360801b0ed6 0x45c11a8f128363 0x3cc08381530016)) (q (w 0xbfe25985c1018a 0x36848a480c70359 0xbfc57082550662 0x161c0d886430c8e) (w 0x28d403d801b148a 0x1da43b6876b035e 0x18c56b8a3d04d2 0x26a443b88ad1606))) (q (q (w 0xebc40f89a71366 0x107c10286c107e6 0x274430289ef073e 0xc1c22b87ff0e3e) (w 0x2dd45408ce480c7 0x3b8c606824b0f02 0x188203dc7ff0e3e 0xb840058969121a)) (q (w 0x6b651a832f147a 0x6b4094876900f5 0x12bc0f58087014a 0x2f1c421840b08ee) (w 0x107c38f88130772 0xcec510407b873e 0x27bc03d8a1900c6 0x1b401a830713a2)))) (q (q (q (w 0x18e5278281002a 0xdc11d8d6f1441 0x269c3b5837314fe 0x18146788e8d1d72) (w 0x9743ff871f13a2 0x1d7c50c82a30026 0xebc2b3403788e2 0x44c79b8eb280f7)) (q (w 0xee4209840b05da 0x85c03d8a191026 0x974742871f223a 0x3a343b5876d134e) (w 0x379c4d48a6f1192 0x1ffc67889b310ee 0x1f02052c2050c0a 0xeec2218a19101a))) (q (q (w 0x28845a28b2108c6 0x18c01b89d1014a 0xd452780150502 0x315c036401580da) (w 0x18e7d68a44806f 0x1fa4417887d0d25 0x4a61cf89ee814b 0x1c74665814b1f0e)) (q (w 0x2d1451041ad957a 0x2adc56681af9996 0x6b440f81b19366 0xda0f5c39d0bee) (w 0x1b410f89e5084a 0x85e4af8cca806f 0x279c66f80f90c32 0x1cac01b88d1073e))))) (q (q (q (q (w 0x5455e806d149e 0x112c65f89ee84ab 0xa0600a8cca84d3 0x4a655e812911a1) (w 0x4a401b86010981 0x9541348281168a 0x99c00a803503d6 0x1dc201bc06d149e)) (q (w 0x4a655e82131252 0xc1430282d51745 0x6b44f789d10a52 0x54036803504ce) (w 0x2d7a01bc037149e 0x337a0d8c5f70362 0x28820f5c619042e 0x26cc55b8acd10d6))) (q (q (w 0x7ac51a860119a2 0x2af40d88a3d01f2 0x181a0d8c39d101e 0x2b3410bca21168a) (w 0x274467889b3156e 0x203c01a80370362 0xde1ce8a4f002a 0x27bc51a839f11a1)) (q (w 0x18045d141b1957a 0x27bc0d885290e56 0x293c22f826704ab 0xdc00a806d006a) (w 0x27441628a4484d3 0x28d430285eb0e72 0x28841d489071746 0xbcc51e8abd10d6)))) (q (q (q (w 0xdc22f82690e5a 0x54407803504ce 0x1d6a01bca07149e 0x5445542698426) (w 0x2342140c9ef00da 0x42c40f87390736 0xb2440780350bee 0x2af4527872d04ba)) (q (w 0xb161408803002a 0x212c565866d070d 0x1f2c8a48763090e 0x36bc69d84bd0f8a) (w 0x187c5df8d1d0dca 0x23e41b288d51606 0x26a44d789ab14fe 0x180466889a71366))) (q (q (w 0x28f407f81eb146a 0x293c396825d058a 0xa04401885915fa 0xdc07a8a19075e) (w 0x2af44358a21006a 0x7ae00a806d101e 0x1ce43d9856519bd 0x19340e342c5957a)) (q (w 0x1a4c82f871a85ab 0xfb4823860d0b9e 0x1f943f487e7105e 0x2b5c51e86071096) (w 0xb1451a80b105aa 0x286440181eb0ed2 0x293c210885901ea 0xb2401b880f006a)))))))) (q (q (q (q (q (q (q (w 0x540368abd0502 0x20043488a4483d7 0x24a41a98cf11096 0x203c39c88d106e6) (w 0xb3a16acabd0e5a 0x21dc46489251912 0x26cc4d8837306fa 0x28644018a63080e)) (q (w 0x181401b82ff8ebe 0x7ac4e882d5146a 0x293c01a828104ba 0x1ea183c01500da) (w 0x200c53181c1097a 0x2744527872d0592 0x2fa46ab41c1946a 0x210c20582990226))) (q (q (w 0xc6650c83b90826 0xc1c23882050382 0xdc16a8a35007e 0x21ac5108a4f04ba) (w 0xd4302880f157a 0x5403681eb13a2 0x97417f41c18502 0x21dc6f342d58c0a)) (q (w 0x200c53189b300f6 0x11c410283190e5a 0xb1451a803f05aa 0x274430281c10ed2) (w 0x2af44358a2103d6 0x54407806d006a 0x293c140825d006e 0x11cc1c88cba802b)))) (q (q (q (w 0x2af487488d0806f 0x286451a866100f7 0x16cc39690a50bea 0x51401b89ef04c2) (w 0x84c04340378bee 0x1d429a8ce70626 0x255c1a7834900d6 0xc2c52241c188e6)) (q (w 0x54c043811f0f2e 0x339c0fb82130446 0x92c43b81c1105e 0x1c7c40f8b191366) (w 0x274406e839d08e6 0x281c50c83a7147a 0x2a43b48b8a83d7 0x12a420c81eb0362))) (q (q (w 0x17dc23989ef0722 0x7ae50389d1147a 0x130c1d489a508c1 0x98419c87c31632) (w 0xdc4e881eb0e5a 0x17dc503839d0926 0x1b401a8a4f147a 0x16940214037802a)) (q (w 0x29fc4a6887114e6 0x2d5447088e911ce 0x10e07187231822 0x22943e683ab16d5) (w 0x3afc7ca83d31bce 0x26a455b88771606 0x92c77241eb9366 0x26a425c8c0f146a))))) (q (q (q (q (w 0xe7438f881f1602 0x27bc2fb864d01c6 0x57e0af81b08503 0x301c65e879d19b5) (w 0x57c22584551442 0x27bc1c884250502 0x57e503864d01c6 0xa06396826105e5)) (q (w 0x1120afca0702be 0x2ecc0ac81f91ef6 0x2adc43b8a6f12d6 0x26a44d884b904ae) (w 0x207c5808b191366 0x224c10280e3073a 0x17e432683a71d1e 0xb1438f81ac858b))) (q (q (w 0x2adc43b85ac835b 0xb5638f904c858b 0x204c16289b314d6 0x293c4f781ad1432) (w 0xd42fc839d00da 0x28f40af89d10502 0xd45278037140e 0x12a201bc01500da)) (q (w 0x22720afc08b0896 0x540d6c21f08e6 0xc3c629428180da 0x40c07881c30016) (w 0x211c3e985c08387 0x1b7c41785890966 0xf943b489570c86 0x3da217fc49313e6)))) (q (q (q (w 0x291434581c112ae 0xbfc51a84f3044a 0x254430287971096 0x70c0fb89b112d6) (w 0x339c1118213010e 0x12a420c8a19134e 0xe7453589a91606 0xe44360871f13a2)) (q (w 0x21120e0ca0708e6 0x52c2bb8ff7039e 0x13dc2a489570252 0x8ac054873b0262) (w 0xe4423981b1157a 0x293c0e0880f13de 0xdc4f78281006a 0x2a054c06d002a))) (q (q (w 0x1c40c4885b046a 0x74c0e688810a6a 0x7dc10581ff0f7e 0x336446c40719cd6) (w 0x4a61f982c902ce 0x20840ea8bbf0f5d 0x6cc1b98beb1442 0x203c239839d0952)) (q (w 0x2a544c284290252 0xb24302849307e6 0x25ec53f82610e5a 0x2adc75f88c9134e) (w 0x27441ce8cf11366 0x2d146bd41c1940e 0xea42088a211132 0x70e4098a07074a)))))) (q (q (q (q (q (w 0xf4c759814921dd 0xb2408981c31bde 0x281c4e88ebf04c2 0xeac0198eb28293) (w 0x10120e1c3d302aa 0x3ae43818fd506b2 0x3acc48a829d1226 0x70c06c83cd098a)) (q (w 0x25ec3968eb70292 0x3afc4648877134e 0x14f436089b3156e 0x274421d839d1d0a) (w 0x39aa0a4ca0704c2 0x1fbc06285c111d6 0xbb452587db0fd2 0x42141b984ad03ee))) (q (q (w 0x11cc2ca875d0292 0x204c4d988c910ee 0x9841ce8e850966 0x12a0a4ca0713a2) (w 0xea451084850446 0x522025c473074a 0x33c40e08a190c0a 0x52650389d1073a)) (q (w 0x17a0e1c07b1469 0x88c17680870fd2 0xd5425680710426 0x70c6ab908506e6) (w 0x21dc30284730422 0x204c67889b31192 0xf4c0a480c51432 0x70450c804b1bde)))) (q (q (q (w 0x33c44d98ab71d7e 0xa044e880a904c2 0xe7400a806d006a 0x12e5278037140e) (w 0x310c4f9874520f1 0x2eb43b48a3500b2 0x26a412a871f16ea 0x3e8c4738a6714e6)) (q (w 0x124c46d8a2108aa 0x56c50c84250722 0x293c00a803513de 0x17e503806d0096) (w 0x15dc2a28cab0b75 0x1e5c1b883410f72 0x14c2578cbd02d6 0x1094736839105ea))) (q (q (w 0xa64171812680a7 0x33442d889500a6 0x25ec55b8a71018a 0x2eb44d389b314fe) (w 0xe7438f8a47146a 0x92c0ad8a19074e 0x288422a825704d6 0x27bc4e8842511b6)) (q (w 0x27bc1c888a9140e 0x293c01a89d100be 0x1b400a80370096 0x286440982c480a7) (w 0x6c202fcab7162e 0xd45358a630e3e 0x293c503839d00da 0x2641a7407180a6))))) (q (q (q (q (w 0x7b4345823312ae 0x17b4522863714ba 0x12a425684191432 0x3540a289ef0722) (w 0x30241258b4508ca 0x26cc55b887700be 0x14c30280d500e2 0x281c00a806d006a)) (q (w 0x278a029c9ef0096 0x161c4358e6911c2 0x2d7c2f58a450c6e 0x1cb451a86610c32) (w 0xa8c36083a713a2 0xfcc16481670f02 0x2eb40cf8a4480bf 0x1b04151805f1686))) (q (q (w 0x17e1d389d10e5a 0x18045d18455035d 0x1cb41d3805f0386 0x3aea02fca0704c2) (w 0x28d414a87690a26 0x43a42ea8d3f148a 0x2e8c53985eb0c02 0x278c1d4845511ce)) (q (w 0x286420d88db1442 0x98439682c900be 0x33c202fc9d1140e 0x181410280d503d6) (w 0x14c396826100be 0x1654503839d0096 0x1b401a8a4f006e 0x2a144f74037802a)))) (q (q (q (w 0x5401b806d0097 0x17e2378e6c80a7 0x51a038c9d10842 0x10b4210846f1a02) (w 0x5403880368133 0x304c397407180da 0xfc1288abb1e2a 0x364c5df84b9088a)) (q (w 0x13ac695807a8153 0x181439680a9146a 0x269c4bd8a7f1352 0x24944d988c910ee) (w 0xebc4018cf11362 0x3364cf88468153 0x12f42764147a1c2 0x42146d3807f0a1a))) (q (q (w 0x51c1df8d590496 0x203c03d8a35007e 0x51439682c90926 0x24944d988c90c0a) (w 0x29fc6b78bbf1362 0x20344018cf1134e 0x2b5c2378a3d020a 0x28643fd8a210152)) (q (w 0x94427683f480ff 0xa8c0948fb11a3e 0x2a451e810500fe 0x181439682c90926) (w 0x23244d3897b14fe 0x28644018cf11366 0x1cba03fc7fb1442 0x1cb416484ed04c6))))))) (q (q (q (q (q (q (w 0x33c44d38a7f0c0a 0x104c03f40a99006 0x28d48cc807a8253 0x200c3968b491c0a) (w 0x3494131815280f7 0x21dc302872d0592 0x51e4018cf11366 0x3acc14d83b11fa9)) (q (w 0x92c37186e10a7a 0x2bcc01f82b50602 0x55c5a280ad0776 0x13b405482631442) (w 0x51c06280c71a1e 0x379c03d8ad7147a 0x21dc5818129040a 0x33c44d389b31352))) (q (q (w 0x11bc2098a191006 0x2a6302872d0592 0x174203fc3f300fd 0x28f45628147018a) (w 0x11bc03f820500f6 0x29c50c407b8152 0xdc029807100f6 0x540368035149e)) (q (w 0xd63f1886a802b 0x21417380a51095 0x1baa01bc04f052a 0x203444788470fc6) (w 0x11945a282c921d2 0x11cc87484a880a7 0x1c60dc843e80db 0x297203dc41f13dd)))) (q (q (q (w 0x1fe31b882f0d16 0x2967fb863b0399 0x12b422181851251 0x2a61b9827a814f) (w 0x52056cfa70029 0x2b4073812990a2 0x52622590aa828f 0x461451a816b92a6)) (q (w 0xe9c58c8a3d2002 0x616113871f04ce 0x61450c8419095d 0x28ac4f78227073e) (w 0x1ff4527812913a2 0x6160a3801510a6 0x235c555857b1489 0x253451a88250db6))) (q (q (w 0x2c6447088e90e56 0x1ff42ff80dd0856 0x214c5158a4f04ce 0x1cac0b5419f802a) (w 0x67c51e8fed146a 0x28ac294822704ce 0x293c0bc801510a6 0x5ac8268a1882d7)) (q (w 0x4a44e88a2b13de 0x544298147030a 0x5ae40381cc828f 0x112c19380c51442) (w 0x7742fd89330cae 0x145c441858592 0x119c82884e10396 0x140c63a86b72242))))) (q (q (q (q (w 0x61451e861701f2 0x293c0ee8887146a 0x4a451590210592 0x61600a8853028e) (w 0x73421f802f0641 0x9ec403838f1842 0xea4743844b1442 0x89c2ca8b190f86)) (q (w 0xdcc0cc402f93a2 0x28d478b84071442 0x7740178a3d230a 0x89c39682c904ce) (w 0x4a4515818513a2 0x1ff45278853028e 0x2a0a3ca07002a 0x3b407e82990636))) (q (q (w 0x12cc28085bb05ae 0xc7423c881a830b 0x61453a87690ece 0x24a404383df0f1a) (w 0x14d43eb87db0faa 0x21c44448de90d0e 0x28cc2f788e7148a 0x5450c83a71902)) (q (w 0x2fc396829104ce 0x185c35e85750d6e 0x221c51a8933147a 0x77411689ef08be) (w 0x1adc15588c5149e 0x28f430b80bf0d7a 0x27bc4438a351266 0x8b422f8a4f03ba)))) (q (q (q (w 0x214c515814701b6 0x28620c2c129002a 0x28f43368a451f5a 0x3fb48c088d7209a) (w 0x1d143b4802116ea 0x6662b78a4f0d0a 0x2ec08480250a69 0x12cc3dc85bb0f22)) (q (w 0x2b841ef89290ed2 0x44ec33f8f3f0d82 0x1acc5228fed0436 0x177c2f98a3d0d7a) (w 0x7743968b5f1e82 0x28d42b7819913de 0x23844bd845f04ce 0x26a453188e714e6))) (q (q (w 0x543fe8b6d14ce 0x214c51589d1149e 0x6140a38129002a 0x209c7df4025940e) (w 0xb241cf89a28177 0xbbc61f41478796 0x274452290c10c22 0x425c41c8a8c830b)) (q (w 0x25bc4a8897b030a 0x1b0450e90491432 0x17ec52789ef002a 0x2c0c6cd4185946a) (w 0x26a407080cf0c92 0x207c43681c70eda 0x97400a87fd0216 0x12e42fd89ef0e5a)))))) (q (q (q (q (q (w 0x2f2a070ca4f146a 0xee46f180830746 0x9740c280e11432 0x7744f78d41110e) (w 0x10841168a4f028e 0x944e88c351442 0x5409488531456 0x3fc78490c681c3)) (q (w 0x221c805820c8217 0x2fc0bb810b03ba 0x2b5c51e861701fe 0x2744116842101c2) (w 0x214c5158025149e 0x1aca070c129002a 0x694307878114a6 0x15f4137856f15aa))) (q (q (w 0x29144dd8cef1556 0x12247a08393134e 0x209c0a287fd075e 0x1b042ff8595002a) (w 0x2dd2085ca4f0e3e 0xc412581511cf2 0x2c240fb909d0226 0x2f2c2578085161e)) (q (w 0x17fc34287450ed2 0x107c1cf84b101ae 0x5460418bca828f 0xd4405a83b51ff9) (w 0x2f2c27385e31ca2 0x6c0a89083148a 0x28641dc8147146a 0x293c360871f0216)))) (q (q (q (w 0x288441382c90ffa 0x38406b85ff215e 0x9420f839f0962 0x4a400a88531456) (w 0xe7c71384ae816b 0xcac63e410b883e 0x3d04436818f134e 0x17fc0a280150ffa)) (q (w 0x28d425c872b01ae 0xee45f94147949e 0x42c0a381519432 0x2bf451080e1016a) (w 0x107c857839f0962 0x9400a88531456 0x3a9434a40b58252 0x461435984cb0436))) (q (q (w 0x6f430a877f0eaa 0x542b78ad50d0a 0x16120a3c129004a 0x4434763862b022e) (w 0x29fc47c80bb16c6 0x122440f8393134e 0x2ee41387fd075e 0x2fc15687650a69)) (q (w 0x19fc1178f070016 0x20648a9908312d2 0xb841dc841f0c12 0x107c62b41179dbe) (w 0x1e041744177804a 0x2684259831715c2 0x1ab435885171dfe 0x34d417a89690496))))) (q (q (q (q (w 0xe2c02e81130282 0x44ec11782b1161e 0x291427381770436 0x28641708edf022e) (w 0x1c7c279801b0176 0x28840a28a4f0d82 0x42bc1cf84b115fa 0x28d4070833d083e)) (q (w 0x2d456b8a3d028e 0x544298a2b004a 0x161c29f401b8252 0x5e41c98a450c12) (w 0x288407083af0912 0x28d4395841f215e 0x2d456b8a3d028e 0x28ac00d8e9b149e))) (q (q (w 0x94094801510a6 0x9420f801b02a2 0x6e00a88531456 0x44ef8da914d9) (w 0x2c846948a21104e 0x79421d8a190eda 0x214c51580250d82 0x364c53789a704ba)) (q (w 0x26a45818daf0bfe 0x38400a87fd1e82 0x6c4f78a4f0e5a 0x205c20540018252) (w 0x286408983b90826 0x2914336826d1ad2 0x15bc46b87392302 0x214c51581dd004a)))) (q (q (q (w 0x1ff47a089a712a2 0x6c4f7872d002a 0x40708a4f0252 0x1b146a7893c8003) (w 0x32c2cc876d0ac2 0x195c7de850d0dc6 0x451a803f0972 0x29bc5818925049a)) (q (w 0x26cc4d489b11192 0x543fe85ff1e82 0x27bc396825d01c2 0x652781290036) (w 0x1ee433f883b0299 0x4c1368781148a 0x1cb40a2801507e6 0xb7205ac66d149e))) (q (q (w 0x91415b814113e2 0x2eec29f800921a6 0x24a405a8a190826 0x4614359821b2276) (w 0x293c0ee856f0c2a 0x3840a2801b13de 0x28ac0008a3d15ae 0x94094801510a6)) (q (w 0x1e045bb8a448013 0x12cc1b987b51d4a 0x10ec74284070ed2 0x2419e8a350e8e) (w 0x3840ee87fd0d82 0x293c00d89ef04ba 0x28ac0008a3d15ae 0x94094801510a6))))))))) (q (q (q (q (q (q (q (q (w 0x12dc652888c8013 0x32840d181a71256 0x9b4440820f0cea 0x5545cb8a450232) (w 0x214c167864f03ee 0xdf41ba803f04ba 0x269c4a88a7f080e 0x24944d988c910ee)) (q (w 0x26a45818daf1362 0x1cb400a87fd103e 0x205c20440b5949e 0x2d450c83b90826) (w 0x26cc46482d70532 0xcf451a881f007e 0x2b5c51e80091fda 0x27bc12e872d0002))) (q (q (w 0x94070801b03ba 0x293c09488531456 0x4612000c0150ffa 0x3a9a004c2272002) (w 0x15a410d913b1252 0x18242dc8de92242 0x2c642ff8eb08037 0x2d60288524804b)) (q (w 0x11bc61d841f0b05 0x3b8c34186b28177 0x1a14528802112ae 0x28d42b786150e8a) (w 0x302453389a914c6 0x45dc20c8f0308e6 0x281c00a87fd149e 0xd1a065c0010176)))) (q (q (q (w 0x149c03b84a105e2 0x13d413e85f302be 0x19fc1b7836d148a 0x1acc3cf81f7045e) (w 0x1dec3b98fed0d7a 0x2b5406a802112ae 0x2430a87450d0a 0x281c87480150ade)) (q (w 0x32c50c80010176 0xd2401084f881c3 0x92c5d39067159e 0x43a406a8c09162e) (w 0xaac71e41178002 0x146c05f86b70d7a 0x13cc08b9001044e 0x11ca08bc5870c12))) (q (q (w 0x173208cc44b092a 0x139c5bb8393107e 0x1b0408b8a45023e 0x2544395833d074e) (w 0x26cc55b8119134e 0x543fe8a3514c6 0x293c50389d11432 0x2ad429a41178002)) (q (w 0x196c2b490d68283 0x5044ab8f70828f 0x43048147156a 0x419c88a41418e76) (w 0x3e0c14c8a21174e 0x45c0a08a450f26 0x26cc53f8ab70232 0x28d43958a63134e))))) (q (q (q (q (w 0x32c50c83a701c2 0x543fe8a4f13a2 0x405d8a0721d2 0x28ac4f790e9016e) (w 0x2de000801510a6 0x2ee3b9878d1625 0x5fc0bd889120ad 0x2aac38c84330166)) (q (w 0x2ce1d78a7f11f2 0x423990210a05 0xd243bd80768197 0x8bc13a830f068e) (w 0x43a48c2847f2276 0x11bc30a82870012 0x3c4081800a81c3 0x4667648530822f))) (q (q (w 0x35120a0c63b03e1 0x2a4a0a3c0ed025a 0x9840008fa30a16 0x1cb485289b3156e) (w 0x2694049414d949e 0x355c5258f3506aa 0x232443b8001210a 0x2c0c13087cd1366)) (q (w 0xf4c527872d1352 0x293c13089b3156e 0x54406a808e82a3 0x232451a908506e6) (w 0x419e90a51366 0x293c05b82610e5a 0x1194549415193a2 0x29141ef88d682bf)))) (q (q (q (w 0x288422a8015149e 0x10a40a6815f0be6 0x54405b82c90796 0x2bba0a6c9d10002) (w 0x11945d38acf093e 0x2084100838282bf 0x44c01888df029e 0x13a45638521123e)) (q (w 0x1c0c3c282a109ca 0x1da425987b90f02 0x206479f86c115c2 0x2e8c2f98a4511ae) (w 0x11544bd887114e6 0x288447088e70752 0x3540a6815f13c6 0x1cb400a87fd0926))) (q (q (w 0x274452780b704c2 0x15bc874861509ee 0x54400481510002 0x312c07990e08013) (w 0xfda0a6c7f71a9a 0x53e000846f044e 0x265c0158a5f0015 0x193c522824b0036)) (q (w 0xb246b58155188a 0xfc0a787f70e5a 0x24944d988c910ee 0x293c05b8cd11362) (w 0x34f400a87fd067a 0x4874814d1432 0x217c049815682a3 0x29141aa829b023e)))))) (q (q (q (q (q (w 0x92c30490851aae 0x31c06983ef1e0a 0x34f450c8151018a 0x11bc3fb845b0776) (w 0xfc0a78001029a 0x33444d988c910ee 0x1ff419e80b7146a 0x1e0440d4093802a)) (q (w 0x6c05e85d70056 0x205408986090b0e 0x416c5b18cf9148a 0x288487488271f06) (w 0x11bc3fb82c91432 0x269c4dd8a7f029a 0xcf405b8a3519a2 0x281c04980150ffa))) (q (q (w 0x6e4e880010012 0x3842b7802106c1 0x53450c801b21d2 0x2405b8001140e) (w 0x10cc0ce81568013 0x23bc47a88fb1146 0x17c408f8d071816 0x6e24483af007e)) (q (w 0x323a049c48d140d 0x2f60008009045a 0x139474f85390a0d 0x2b1c789906b061a) (w 0x5fc0bd88150d86 0x2914059811302fa 0xa6c14f87190866 0x23e44928a730bde)))) (q (q (q (w 0x3b141ef895914fe 0x122447088e911ce 0x28844f1882708aa 0x165450c83a7017a) (w 0x1ff430b81450592 0x293c130872d002a 0x405b80090126 0x43a40048293146a)) (q (w 0xa4c0b340938002 0x14d43dc866f0f02 0x221c2b786550042 0x487480bf0126) (w 0x8b430b80b70592 0x221c06540938012 0x2b400480932002 0x11fc0838dec8013))) (q (q (w 0x61c00540938fee 0x58c51e40b38886 0x2f64438a34816f 0x2f205fc0e70159) (w 0x2b407182611d6a 0x291205eca4f0e5a 0x2452780432252 0x2912021c643028a)) (q (w 0x3b0c0218a190cbe 0x2f475a8643146a 0x2b450380e304c2 0x144452780bf0e5a) (w 0x2882021c0ad0002 0x1da4125834920ce 0x3ad4225845522ee 0x1fe439589ef031e))))) (q (q (q (q (w 0x45038a3521d2 0x2b400a87fd149e 0x10c4e880d70bfe 0x2aac4118a6c817b) (w 0x6842cb86dd1106 0x29bc58190a31d7a 0x26a41358257156e 0x3d0401289a71366)) (q (w 0x17fc00a87fd149e 0xe9c328864901ae 0x1c7c7138ce6804b 0x293c8bb8a19004a) (w 0x2f243b4804313a2 0x9605680010ade 0x389c8c08a131c0d 0xd14408871f1d16))) (q (q (w 0x1d144ab80250a16 0x43a42b789ef1792 0x27445278643140e 0x40568043017a) (w 0x2b9416a8a18804b 0x255c5d08a451126 0x15bc4f78bc90042 0x293c05e8025140e)) (q (w 0x274406b80ad0002 0x290450340258086 0x9402189d1149e 0xdbc3ee8410817b) (w 0x15bc3dc8ba715de 0x54c50c811321d2 0x1da428583a50352 0x20446048b190f86)))) (q (q (q (w 0x281c1308f95152a 0x17fc0568001017a 0x26cc43b8ab701ae 0x94527872d1e82) (w 0x10c4e880150ffa 0x281c1308c0e817b 0x1cb47a089a9017a 0x27442ff80d7004a)) (q (w 0x10c00a87fd149e 0x2b4000804b004b 0x9442bf89408097 0x3dfc795850d1e8e) (w 0x28d425c803f1a86 0x26c44928d931606 0x29bc4d988771ad6 0x543fe881f1352))) (q (q (w 0x17fc527804b0e5a 0x2f602189d101ae 0x1ee439c878102cd 0xecc6b040bf8f7a) (w 0x269c53f84eb023e 0x845d08a44818f 0x7e405f8957018e 0x43a44f4856f1432)) (q (w 0x364c6b580bd09ee 0x207c4d989a910ee 0x44e885ff01ae 0x10c05680150ffa) (w 0x12c39682c9004a 0x2451e4025949e 0x89c2564009804a 0x4004847321d2))))))) (q (q (q (q (q (q (w 0x600a88531456 0xffa004c0750231 0x5640b82bd0f2a 0x210a000c1290001) (w 0x20641dc8cc1056e 0xeb406883d2804b 0xc44038834c8087 0x84c1118beb010e)) (q (w 0x152c04d404b88e6 0x26e36c800080e3 0x1b2c399846919bd 0x19a43da40ad8002) (w 0x20c43998ff521d2 0x33ac00040bd8002 0x11ec7f78f8a817f 0x4145988bef0016))) (q (q (w 0x47a487f30b2a 0x46758a06818f 0x47c58d8a8197 0x21c376851e81a3) (w 0x60c05c8733217e 0x3441f7828d0016 0x21448008227039a 0x11c40828ccd0fe6)) (q (w 0x14fa05cc0ad0002 0x2f0415785b10486 0x2e4c79284d707da 0xa0c20f86f51b16) (w 0x1b2c3f987371722 0x209c00d40d38002 0x112c2318a210037 0x346c0688a4507de)))) (q (q (q (w 0x3daa068c0010fe6 0x14d4070c0010e66 0x1fcc06886550cb6 0x51406989ef1432) (w 0x3460008edb146a 0x326412d806510c9 0x156428689271242 0x8425985b521ae)) (q (w 0x1fcc39989710dea 0x4062803f0d96 0x4a664c89b28233 0x2e450c811901a1) (w 0x28d419e89ef217a 0x51406988511db6 0xf748d840d18002 0x3b244ce87f10a6a))) (q (q (w 0x46600087330d96 0x14d428f90191d01 0x182468d8af90056 0x3cc76d87f3102a) (w 0x11a414682790016 0x53600087330d96 0x6e5108afd0035 0x291400d84630231)) (q (w 0x3f5c3998469029a 0xa3413c8d8b0016 0x214476d8a3501a2 0x2e450c86cb0fe6) (w 0x40a280d313de 0x19542c48b0a8037 0x43f9882f01d2 0x32c00d80ac8173))))) (q (q (q (q (w 0x162c44f401b940e 0x1c447b387f109e2 0x1ccc55e84690296 0x440786cb0fe6) (w 0x11f4068cfa70197 0x6e503801b1456 0x2c1409782b307e1 0x87c364817115e2)) (q (w 0x4306842501f2 0x13c41578e1481a7 0x328c06987e11fae 0x1b2c39b8b910fe6) (w 0x76a069c001037e 0x344c1f640e98c1a 0x2e4421182831656 0x3fc36587f30e6e))) (q (q (w 0x3d5408641198002 0x11fc34c91b10f1a 0x1ccc51c828d04f2 0x3b6c30b81190d96) (w 0x407f87f318c6 0x13c48b6800a8233 0x1c443f783bf077a 0x1ccc55e80cb12b6)) (q (w 0x2144000880f0d96 0x6c50389d10232 0x1fcc2c490c48037 0x1fcc8cf41198002) (w 0x20bc437414d8002 0x5463ca8322829f 0x20afc7f30001 0x1d0c000416394fa)))) (q (q (q (w 0x5e6268800082ef 0x20bdc4cd0001 0xa0c000417d8fea 0x6163a0800082ff) (w 0x20c7cff50001 0x1b3400041999522 0x67e3678000833b 0x20d0c6f90001)) (q (w 0x1bc400041a38dee 0x69e3778000834b 0x20d4c4dd0001 0x1bb400041af8dd2) (w 0x6e63bb80008363 0x131a0dec09b0991 0x1354000409b8136 0x70639f8000837f))) (q (q (w 0x20e1c2790001 0xa1400041c7851a 0x73e13980008397 0x20eac6f50001) (w 0x2bb400041db95b2 0x7ae5ea800083bb 0x20f6cb910001 0x260c00041f197e2)) (q (w 0x7fe5b0800083f3 0x2100cca90001 0x19ac000420b9b12 0x83e7088000841b) (w 0x2112cb590001 0x3c6c000422b9882 0x91677a80008487 0x2126ced10001)))))) (q (q (q (q (q (w 0x2bec00042519dfa 0x95e58e800084ab 0x212dcf5f0001 0x2e0c000425d9f2e) (w 0x98e7d9800084c3 0x2133c4db0001 0x3bb4000426b98ce 0x9be81a800084db)) (q (w 0x2139cb810001 0x3c84000427599fa 0x9f65a9800084f3 0x2140cf3b0001) (w 0x2b7c0004283995e 0xa1e8688000850b 0x2146c56d0001 0x43dc00042919c56))) (q (q (w 0xa6e24d8000852b 0x214ec5db0001 0x1a5c000429f9aee 0xaae1d080008543) (w 0x2156c8570001 0xd6c00042af96a2 0xad62e580008567 0x215bcbfb0001)) (q (w 0x1bcc00042cf92e2 0xb5e1cc800085ab 0x216ec7330001 0x3fc400042e19762) (w 0xba6749800085c7 0x2177cb930001 0x333c00041018202 0xbd6365800085e3)))) (q (q (q (w 0x217fcb7d0001 0x340c0004301a0c2 0xc2e1bc8000860f 0x2186c6390001) (w 0x35d40004311970a 0xc5e69780008627 0x218cc4cf0001 0x2cac000431b96ca)) (q (w 0xc862d58000863b 0x2195c6450001 0x28e4000432d8cba 0xcc68b08000865f) (w 0x219cc74f0001 0xbec0004341a2e6 0xd166b3800085f7 0x21a3c6fd0001))) (q (q (w 0x1dd4000434da0ee 0xd4e42e800086a3 0x21aaca690001 0x4554000415d82ba) (w 0xd6e794800086b3 0x21b0ca8f0001 0x3ce400043658e6a 0xdc64d6800086d3)) (q (w 0x21bac9b90001 0x2b0400041b7836e 0xdf68d7800086f3 0x213bc2770001) (w 0x2a5c000438398f2 0xe666698000870f 0x2060c0c10001 0xa24000427f84fe))))) (q (q (q (q (w 0xe6e24780008513 0x21d0cbef0001 0x6ec000405580aa 0xe968d480008377) (w 0x21d8c8dd0001 0x22ec000428b8516 0xed649d80008767 0x20ebc1d70001)) (q (w 0xd5c00043cd928a 0xf7e825800086af 0x21f2cb470001 0x192c00043f19782) (w 0x7660ec800087eb 0x21fbcac30001 0x333400043f9a06e 0xffe704800087fb))) (q (q (w 0x2203ce630001 0x37e40004415942e 0x6d60da80008857 0x2216c6b50001) (w 0x31dc00044378cd2 0x10f641880008877 0x221fc47b0001 0x11a40004445972a)) (q (w 0x81e1038000889b 0x222bc46d0001 0x18c400044598b52 0xb46168800088b7) (w 0x222ec9fb0001 0x40cc00040fb81f6 0x11a6347800088c3 0x1642000ce570001)))) (q (q (q (w 0x2c7eb80f32192 0xd3420a836504b6 0xb7417a815f02f2 0xbd45f68f9e88db) (w 0xe8c1b5447b902e 0x11ec15e913b1dce 0x205c005806100fa 0x71c0ea436b85ba)) (q (w 0x54223dc15f0352 0xaec6ca824901c2 0x2144857836b0386 0x104c1b88ee105ea) (w 0x51a0a8c2dd0772 0x41b40e1800b10a2 0x11b423d815101fe 0xbd40af82dd089a))) (q (q (w 0x32c4da8413102e 0x32e00d8a070772 0x9bc29a877b03f1 0xee406580d082a3) (w 0x2f200dc01b140e 0xf2c0af836110a2 0x20d41ac40cb8036 0xd663048e9481a3)) (q (w 0x182433f83f7183d 0x9ec510436b902a 0x29455c427b9f06 0x2962c484670316) (w 0x6043c486771081 0x3f6c21981df0606 0x29451088270912 0x3f9c42f899b114e)))))))) (q (q (q (q (w 0xf3c06280d904a6 0x23ec4df8a710192 0x9ec47788f114ce 0x27bc1cf836b148a) (w 0x6c1d3839d06fe 0x3fbc31289d1067a 0x214411380e10b2a 0xcbc0af82ef146a)) (q (w 0x29650c82f505ba 0xabc58f818b0885 0x29422584531442 0x7540d4832f0036) (w 0x29616e815f05ea 0x311441e84ff0b99 0x3541ce811f17a2 0x3641ac8a4481b3))) (q (q (w 0x254445189a9103e 0x23844748a670682 0xdfc0108fe913de 0x29422f885101aa) (w 0xb3c1978a35067a 0xe7417a815f05de 0x28641d389d10196 0x2912052c2dd0036)) (q (w 0x29fc08b827b1a36 0x27bc470839f039e 0xe9c0af837f079e 0x400451a824b1432) (w 0x3864e8843d067a 0x46c4005899d0a69 0x10a416f81ed039e 0x112c2298a211526)))) (q (q (w 0xf2c428843d01c2 0x38616e82f5089a 0x435c35b8575210d 0x4624086418185ba) (w 0x18241fb81810caa 0xe7c1a08a45102a 0x254445189ef01b2 0x23a419e89531e1a)) (q (w 0xf3c21e8a3511c2 0x92c070845f10a2 0xbd416e844d014a 0x28641d389d10196) (w 0xa58036 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,124806784991399),(1,222653386473476),(4,869297541882413084),(8,4362510361),(9,60480052191273),(10,1017924028986679398),(12,96716463916148332607905824),(13,14295023668),(14,4362575925),(16,15906611296),(18,64986884076261718925533328),(20,869295343665283174),(21,71637009173873398717079648),(22,106115221545120),(23,2453344699736344633668369814245778424594726940),(26,130854434529406),(27,477900472504124078889288654945),(32,54503702640835042062978554688285376516),(33,1387155418031357971),(34,293361379059961811513095010066685330519874565375598596),(35,65289853400915678338359429),(36,130306960744544),(37,8707732500334132953116),(39,58337423088455539783352423),(41,477901379161649330061106839593),(42,124808865587353),(43,70125113921492577663877265),(47,869295895300218924),(49,64680999720107475609231385),(52,35228355444348530478410571729640718364),(53,79724055724060),(54,106115220471836),(55,507614962566603453970093580332),(56,114912388030561),(57,112709405286428),(58,112709404557340),(59,918813498284212253),(60,918813498284212269),(61,106115288703016),(62,918811848412078109),(63,14698602622),(68,815244451555483693),(69,217903743264660562530653118484),(70,215427258723198010165697937433),(71,869291491548561436),(72,9076798001594171465751),(73,8117540287063193460898),(74,933438224939442465862746030097),(75,129660873150806793201623057),(76,1098984424098439212),(77,1459208065542299652),(78,756693258285949060),(79,900817243528798345),(81,1107991623823188149),(82,7859182270194111209574),(83,75564985015906321535598620),(84,869297538862555164),(86,14295220326),(88,7379512865139014246445),(89,75564800543957035936415772),(90,70125667436420724566597765),(91,116561118691455),(92,74357276821026439290667104),(93,129203958497324),(94,64382421148431754189340716),(95,12147540012),(96,129755862401120),(99,959370086869991452),(100,1387141674135920659),(101,959372832025657388),(102,74357719403255026746032254),(104,9076897082984795431075),(105,64382421098883911951056924),(108,3813808566303312312279353456224072487414243353),(109,106114214731872),(111,14648101936199520034845),(115,106113140523048),(116,4361245487694924852385209874800772),(119,99515802738716),(120,117107988783132),(122,106115154255974),(123,99516071190556),(124,117108257234972),(125,127556839186611),(128,959382730113720364),(129,117107988668444),(130,117110136283164),(132,6641512495602214141981),(133,7416460411876466802784),(134,1071984269495500896),(136,3914958193967011518789530981605405),(138,17946403570428333224464582416668008473),(139,117108861214748),(140,9076816018191704088759),(145,11363442076524667445273),(146,16321753078515690612342788),(147,6288235307460345269194200354848786),(148,513163091065753207800589731657697823195140),(149,33234614855291837218351555659726741636),(152,9076667381809331290140),(153,7969952822024024621084),(155,9113520335360544202899),(158,7969961829223414095968),(159,869295344537772128),(160,122609909063807),(161,527426234952074045781106040964),(163,64382421166454402459000928),(164,106114214789181),(165,16845996158),(166,66498779292607692693209185),(167,120408805195872),(168,8634094159872918847532),(173,106115154387097),(174,100616656674969),(175,2007253),(176,900820541056557159),(177,1062950678471934097),(178,109961968525449),(179,100066833317991),(180,135256372920422),(181,544751954893181759629267042332),(183,4320628669262429995081185035206685),(185,534850550051423518200377278596),(186,7969822190145161552008),(187,15638012073),(188,14295834821),(189,13758963909),(190,2007221),(191,12148088997),(192,544758907212795753022488363104),(193,87421577486364),(194,1908905),(195,102814740275228),(196,120406926319644),(198,9224218816400736805008),(199,1941548),(201,1072082068140118048554359242776),(202,7416460408577932116064),(203,981886983952621597),(204,127558516908076),(205,864795044786577437),(206,1925347),(207,1859747),(208,129757942939812),(209,1099008066618687652),(210,1099008067021586596),(211,1099008067021586628),(212,14295801989),(213,8117553799511812325472),(214,106113140097052),(215,15637979301),(216,15906414757),(217,9076667381809868161052),(218,900820542130692198),(219,120952051105864),(220,1941709),(221,905329639316201516),(222,1459212463857246212),(223,13490495621),(224,1908937),(225,12148056227),(226,121508719665180),(227,12148056197),(228,6936696432327499284508),(229,11342749829),(230,8117414157133414563868),(231,11342749859),(232,954873082366599253),(233,8117414157133011845148),(234,1099005867595432100),(235,900826040628486240),(236,8560262144831886925868),(237,7416383844085530689580),(238,101166412267564),(239,52174369200956177065852290730133962756),(242,3800412115392084123673),(243,128657491894473),(244,13909092758696585568276),(245,1130533262332338340),(247,9224362949183414722711),(248,869298094323679401),(250,65289373826115354689216608),(252,1062973771169169572),(253,477900170198882198937156771937),(255,9224480051570021122226),(256,127556503502892),(259,7859182269645160915040),(261,93699167183264624008421401),(262,134155586871497),(263,869298094323605652),(264,15771615334),(265,106113677910044),(266,118210050375776),(267,135248386768954),(268,289951650992575631570385191306430402265113),(269,106113677910112),(270,55617340012333174358851612),(271,106113677860892),(272,4077180324432435598404958967734317),(273,106113677795356),(274,1062977070576607433),(275,106113677393948),(277,73753035303672658330656812),(278,106113677860960),(279,106113677795424),(280,869295344738877536),(281,5940563244048148340765),(283,106114214789273),(284,1324114368425951271),(285,58337570671392235211563036),(288,619044375517414482605505691751),(289,73753035114504979225944197),(290,905324691983769733),(291,7859137233649222844542),(294,11342749842),(296,936859236700594309),(298,103366442524835),(299,1044959372659728548),(301,1941722),(302,8707849607119121973380),(304,1062978718971535529),(305,106115020169382),(307,127557107228716),(308,106114550341660),(309,102816485113900),(310,120960709206217),(311,128657491927237),(312,70124486732194070666453036),(313,972894631594500229),(314,73753035303672658330419332),(315,11074297900),(316,1062966623537930388),(318,129757942816931),(319,16577273900),(320,12148056210),(321,846763600760578092),(322,574472490359544984646129696932),(323,990910679572750469),(324,12148056108),(325,11074052140),(326,16845971643),(327,6641584561993418833965),(328,73753182904654543158083784),(329,869295345208860768),(330,972894630990749865),(331,1126003273486491802),(333,117111478624300),(334,13154721836),(335,1099008064605159587),(336,15973589193),(340,869287643257864220),(341,13960028204),(342,828761849051029640),(345,100617462030484),(346,1062966622397309061),(347,1130524467044769940),(348,96218475946086),(349,100616522457190),(350,100617059360870),(351,1067482317256614069),(352,783718705347706983),(353,102766701459447777629741085),(354,8782892483217924766562914797002781),(355,819750800901554279),(357,102816619151471),(358,31737512881189049751379993),(359,134156257624166),(360,7564034368312823554092),(362,900823290909343788),(363,1098998169000501292),(365,137453382910048),(366,1908838),(368,118210990227558),(369,990910679573143700),(370,7121235925710293500000),(371,137454926880894),(372,7933005275287042408550),(373,869295894494445596),(374,402940850404169515149322470511246628356121),(375,117111478583398),(376,70125519857959036899467428),(377,3837359663228242919453),(378,1859686),(381,815244451555352679),(382,574459795531526292528778248295),(383,1071974920156921958),(384,124259109773476),(386,58337570639867037819969564),(387,129757540425929),(389,100617461899397),(390,846776247694598277),(391,96218744381484),(392,134156191072452),(393,959377232891158631),(394,869297544768520220),(395,99517145047084),(396,824251650810118246),(397,9003069556699111424102),(398,99517144965267),(399,129205234262179),(400,8117526769665093959828),(401,1053944579064422445),(403,98960140623917),(405,134156190654633),(406,15772287078),(407,1044959372995371172),(408,1017930627264356516),(409,28683330100590361112347419116522316636333254246404),(410,980542206665336333281576222724),(411,106114214731804),(412,120410819076192),(413,106115422920873),(414,13422501913),(415,3800421132487614603289),(416,869287647620415584),(417,968391031161602144),(418,1099009166533214413),(419,118204949930023),(420,8707709976289287110700),(421,8707655929794820931628),(422,129756667912294),(423,8707709976288884260908),(424,905323042716328089),(425,117111478624419),(426,9002961470857877291154),(427,959377234502000793),(429,9224480056517621899427),(430,1004359347591594057),(431,3837337146881655611460),(432,134151760822316),(433,130870905910181530754719785),(434,1098988822144786534),(436,972894631594893460),(440,869295895300423724),(442,990909030104375392),(443,118209849516179),(444,1058463023575244844),(446,8744810652012683796628),(447,26599061526401721494249513),(449,1044952225296973868),(450,56826413392393993112879148),(451,134156392177766),(452,7416388338886380355628),(453,8560190076241860485289),(456,106114751733804),(457,3837314614587719827481),(458,11879653420),(459,9002857885317668741148),(460,1062973771168653356),(461,106115490029721),(462,974901),(464,846776247694557228),(466,11342749740),(472,7969952807730374058132),(473,824256600089059372),(474,1126035160867184803),(475,477901980746452708171297759273),(484,761197407736316041),(486,959377232488038444),(491,3837314614587988303897),(493,73751374894025347125379100),(494,9113538351958077005926),(495,118211795820692),(498,65289853454977017822224532),(499,905310946544566368),(504,574472490544070969979357773988),(506,127557107581024),(507,135251675652198),(508,828761849185075346),(509,6368991071057130167259431679688708),(510,103366241050772),(511,134156190556324),(512,11437373174605322534943),(514,1648386740299612203),(515,129756332302505),(518,75565722885669270118899756),(519,100616656592982),(522,1044952225028677795),(533,70125113998060367526019168),(534,574469165407681138598492291168),(535,11584834534455803985946),(538,11585001168741595570202),(539,39715473597209384405099137213150314592),(540,1071974922975166560),(541,127555362431109),(542,14295834720),(543,129206911541292),(546,972894631594926176),(547,1044956624216236208),(550,127558517170381),(551,102258943959085),(555,13758963876),(556,574464933872056487577620578357),(557,117111478722604),(558,70126036420842893163659396),(560,15234908292),(562,106115557187628),(563,106115557187612),(564,905329640121639065),(565,103916399665180),(567,106115557138476),(568,106115557138460),(569,106115556016156),(570,103915995889692),(571,6789226075725204103294),(572,851282596234371101),(574,12013019161),(584,221505006782052518720837757383968545600017609749938194),(595,5071211539351892587326175722651744),(620,1387144423049437220),(625,4989970469709138336548312931524710),(633,13423403111),(634,14362927207),(645,106115556130860),(647,130307833151532),(655,1062977068361703526),(662,129207045701728),(669,12544182333624451440660),(671,8117540287063797440674),(673,126941195970631135958433804),(679,3300891446510956668107783666904643088515596313),(680,116561655931021),(681,102266795728959),(693,217895582830901704302031716372),(695,14027399264),(697,1062977068898721937),(698,14026940512),(699,941364485729419361),(711,9076770979995400216723),(713,402911604487639949898563575517626958413828),(719,56826413432934087079043224),(733,990910679573102740),(737,10330559516384881221640),(739,124824837894019089818902553),(752,12544222867120810532893),(755,12581071318170431037465),(756,7261949420227588158694346490978342),(766,84627943648301887720202260),(769,29319144589005041095122969),(772,119311441764448),(775,119311441666144),(776,119311441272928),(778,119311307448416),(779,119311307055200),(781,119310501748832),(782,977398781111894113),(784,977398780306587745),(785,977397680794959969),(795,16577650814),(798,609140252142318295131740078227),(799,9076897086833958805682),(809,56524071293059637711978541),(810,121510733455456),(812,14228324417),(813,121510330736736),(817,869297543761887260),(819,995415378107310109),(828,1396176911071617071),(831,122610245099616),(833,122610244640864),(834,1062960025931423840),(835,122609976205408),(836,122606217838688),(837,122610245099646),(841,1004422578033639521),(847,135255702618238),(848,122610379268192),(849,122610378874976),(850,135252481007742),(852,122609573568608),(853,121510599204960),(855,8191327260608715497568),(857,999920078052524128),(859,999920078052130912),(860,999920077515260000),(862,990910679237263456),(873,9224214307852299632668),(874,5071186779642752109867098759782503),(902,131404995551334),(904,9076870068534930620518),(905,9076870068534930358374),(906,1071984267951915110),(907,9076843043636752203878),(924,15638012006),(925,15637749862),(926,828762948696719486),(933,1126035162679566462),(934,15237542090670196015154),(943,869298094457921662),(953,15906725932),(956,869294245697232992),(957,15906480172),(966,16040943718),(967,16040943742),(969,3837314610739093487641),(970,16040452198),(971,16040452222),(974,131403384602726),(975,1076488965479981159),(981,75564800543957036741820444),(987,71939794175218854493814921),(992,1071959526054281313),(993,3837305606288819126297),(996,905332388095271008),(1030,131400095686697),(1031,16576921702),(1032,3837305605739063255065),(1033,16577388670),(1034,16577650790),(1035,16577388646),(1038,10921269720586299711496),(1046,16846250110),(1047,16846119038),(1057,1107991623487627430),(1058,1126035162746568830),(1059,137455464202366),(1061,15973728382),(1062,463922444504809545),(1063,13208332681419566948390),(1068,106115020038172),(1069,216056316706820),(1071,218255339962372),(1072,4990047234988744256248665376858214),(1075,224852409729028),(1076,224853215133712),(1077,135255903658110),(1080,3481897),(1081,3514653),(1082,3542139695506580029456),(1083,3547417),(1087,963858841145106578),(1090,1062978720246399102),(1091,990902431893364832),(1092,8117553798958835507296),(1095,58337607591931672511496360),(1097,3394592769463074332697),(1105,3514649),(1106,84628386370166254490329113),(1109,106114214510694),(1111,4605602077819237059190709537260050524292923417),(1112,25692736069540179337207812),(1114,65289927250955012343316576),(1115,68625188548609412263343565637392457801),(1124,3547433),(1126,14610298713230186733602),(1129,3481901),(1137,11437445232199628939305),(1142,292185284737243469905697939481),(1148,3383611),(1149,3416379),(1151,3547451),(1153,1022576859681883557470640087078),(1154,11363433064927097757721),(1155,29319144620534637137338409),(1156,950371684984594581),(1157,534854781291855219797137703048),(1163,3219781),(1169,180877582467160),(1170,3514697),(1172,12953460894),(1174,117658147291287),(1175,89464347790447414392070149),(1178,3481959),(1180,8215217717723365528774725096161300),(1190,3514709),(1192,3383639),(1195,15906586668),(1200,9002880406064719110292),(1203,9076897086833690108051),(1205,3514721),(1213,3383655),(1218,11363442076524398977029),(1220,6652887872659338177943479205044241),(1224,869298094457823392),(1230,120409141239955),(1237,3449209),(1242,959372835784400924),(1245,3383679),(1250,105563317854232),(1253,117661167190105),(1255,117110136389781),(1257,206715098832921),(1262,1071984266475348105),(1263,1022641234502095135462077472793),(1270,109962437927015),(1272,138001058816166),(1274,562203297226368351743966718439428549238806),(1278,31132976130364993710759965),(1280,824258248282677313),(1285,102266795630643),(1289,905316444572622988),(1293,869298094457921632),(1294,4685936913866316767273),(1298,103370500061300551664197717),(1299,1265576372383326249),(1304,12618036868861838114889),(1305,11363464595622852927529),(1309,8781713156154846675041),(1311,130857723297937),(1313,14362271847),(1317,10330505466592283009044),(1322,842273747377504358),(1325,117657945514073),(1330,65289927250954464466985112),(1331,3416373),(1333,1693418338057461785),(1334,3911115109376611991556),(1335,3416405),(1336,1387141674270367764),(1340,1697253593662491852804),(1341,47189459978138878384724701075998933008),(1343,3383607),(1345,869298094457692256),(1348,84628386433234242399084569),(1349,71334777741484991117131820),(1350,108202919603130170765549609),(1357,100067035111527),(1358,65288746551240207293907040),(1361,70125409069397757016703121),(1362,4828678943751653043220439213687511945685704724),(1364,60755311598652749063069798),(1366,9003002018649833939091),(1368,8191322759758202986592),(1371,3547445),(1374,16040050790),(1375,41542837540674451530038806990527070304),(1384,255037713276658311368978759705),(1386,1071967225186164832),(1389,1071986469257093289),(1394,468424944620576788),(1399,9224218816401341014060),(1402,12544177830023884120084),(1403,1531271707766587412),(1404,9002997515050206527584),(1406,102258675392541),(1414,101167352037526),(1418,968380035307593881),(1419,1387138925356941332),(1420,35667148984234000980934681),(1425,85837312243827926678839308),(1433,38386530984999625062400029),(1434,1058449279075934252),(1435,98960409075757),(1438,6789226070776260771984),(1439,8560118009301034098824),(1442,16845856894),(1444,35666890729827963559452697),(1445,131403116462125),(1447,1531341526754951188),(1451,968375087236792470),(1454,89464311009550906924777497),(1459,94905362591999278646181930),(1460,126033763704625419623104532),(1463,103367511432038939215175702),(1475,11879653534),(1486,869291496448458905),(1488,8117553798962057125984),(1489,3837319117087701352484),(1491,869297544097431596),(1494,1693410641006108727),(1495,11437445230550093021225),(1498,1387141124380270633),(1503,11437512782895236112425),(1505,56826413396897592673140780),(1507,1107986675685204131),(1509,869295894964846688),(1511,206715098931273),(1513,732891635790272556924393431063),(1516,14899200111),(1518,89464348038156389416509448),(1519,11364032118995359801380),(1521,3837319117087701278755),(1525,106114751643692),(1531,170981977817176),(1532,109961364119641),(1534,777464730353653584870536093709),(1538,1112510068736827588),(1543,126033911292098154030465044),(1545,16624427273292065200537604),(1554,7932901677101242024083),(1556,1004398384079945824),(1557,7822153657564995403805),(1560,217895582757101217208311382024),(1562,106115422920857),(1564,128654337433645),(1566,227807566732857313112256561172),(1572,213857293451268),(1574,134701919838310),(1575,65289410679057909309022236),(1579,106115221495968),(1581,31435465907253421579608084),(1582,986391685037965340),(1583,10921215660898096848934),(1584,103367511405016791560798230),(1585,9002997513396912554080),(1588,8560284664479895593158),(1589,9076793500193768792262),(1593,6752323570481449033864),(1594,7969952814325564178460),(1601,122609975935072),(1602,9002997515050206527516),(1603,995415378645057565),(1605,729667262273962068),(1606,9003002018100078125084),(1607,106115422748716),(1611,11437445230550093045801),(1613,71335294322379397130362976),(1615,105557210341421),(1617,9002970490149880463388),(1619,1071986467175972960),(1626,1107986125795041427),(1630,106114550341785),(1636,1067482316921069746),(1637,16778248294),(1640,1693418336983523369),(1644,89464311009554755215458329),(1646,138003340689534),(1647,13691240550),(1648,9002880402215488741524),(1654,51511966255614090670908775577913057330),(1660,1396185707433091110),(1667,314463369556517323107945578504),(1670,126033652970105136648265733),(1672,954878033189175392),(1673,99517815996548),(1674,810740302977589293),(1675,11363577188362316300313),(1677,9003002018100078084192),(1678,742796666782169733297973993489),(1682,84628386437713650757304337),(1684,869295345543938076),(1689,137453853139070),(1690,963857191877664917),(1699,1693400194034868265),(1700,12544222869320035377172),(1705,1022641234502095135462077472788),(1707,10920801276951391404057),(1713,12215287927),(1714,11363577188362718978073),(1717,84628054184644544429195281),(1721,10920940892388331905032),(1724,1126003273486491818),(1726,1783461189653897241),(1728,89464347821974261319671843),(1729,1126030763625996414),(1730,14899601534),(1731,8154330176474586267744),(1733,12148170884),(1734,12913288357932669026327),(1736,869298094457749657),(1738,1071984266945257574),(1745,106115489857585),(1753,1783460091014864912),(1755,12544200349122673451028),(1756,7969961824275611672678),(1757,28412966877252667945926681),(1763,584362711161498060632718368812),(1765,51513588684945883987831368965108867097),(1767,1022435876964696212),(1772,7896107283539995852903),(1773,119997251173940307905888301),(1774,12282388612),(1776,534855083855360537176006926472),(1777,7121267469050499432550),(1778,1387141124380139545),(1779,84628054184646193965113349),(1789,8560284665579138719889),(1791,8707854107422362206348),(1792,12544200349672429297683),(1793,7261360160768445546277880891457540),(1794,3837359664329901973529),(1798,292184982358124542765692166180),(1804,84628386437720248095547414),(1805,1107986125795172515),(1807,25691961333322227715874838),(1809,14228652184),(1810,11437445226701668032534),(1811,905329638778912864),(1812,2393542227302386202213211216969736),(1816,604179726793211598816805068946),(1818,74355727132373219955335271),(1820,103367511432038939215175750),(1821,89467152236011009591320584),(1834,1112507869512106132),(1836,1115663763749165848855449471942660),(1838,4787228078621724427730910991917100),(1839,31133086752279891898900521),(1840,905332389907341457),(1843,31435871731112846156939289),(1845,128657693253660),(1846,106115490054297),(1847,609131789255712101706524459154),(1856,1108014716520022118),(1859,12214247475),(1879,101167352012902),(1884,35667148997742050480013348),(1885,968391031162069145),(1888,71333560175304735185993772),(1890,3837319117087835594788),(1892,16845996219),(1898,954846687443263509),(1899,103916399665196),(1904,100617462030438),(1907,9076626847213527654544),(1908,1126002722589589636),(1930,812120101421584147895967424520),(1931,2693490376279687766041),(1937,9076640358562769789097),(1939,6789226075724600008856),(1942,70125113998062017867710609),(1943,11363433064927097757716),(1950,84628054391811776824156179),(1952,1693418338057363481),(1954,65289927228437015951573145),(1955,99135939067030405934293000),(1959,206715098947657),(1965,9076667379610442473622),(1975,824256599484973158),(1977,1058449279075893423),(1982,7969898771131109802080),(1988,869297544702009446),(2000,544759813796547567840174211168),(2001,1387141124380196893),(2003,1572991),(2006,28412966877251568434323481),(2021,9002857885317668741268),(2024,9002835366218879410324),(2027,117112149655684),(2029,11585127268431583174698),(2033,103366958029716727928602697),(2034,106115490046105),(2036,11363442076524667445268),(2039,128657692196892),(2043,121510733455388),(2048,121510329843740),(2050,4827787950300406179649483396931681),(2051,9003002018649834406021),(2052,103367511405016790553763859),(2056,73752592536779440232890396),(2058,12214788199),(2060,819750800968704165),(2064,88520954478620),(2067,1387210944174006292),(2068,1572961),(2072,11363487112520941248532),(2076,117661972979867),(2078,8560284664479895593096),(2081,113945095817803035383988232),(2082,1648386740300103743),(2086,106115154387046),(2093,11437553339481406758953),(2102,9002880403315805683860),(2103,1053962173599522912),(2109,126038670552069171094781972),(2110,74357719601438150637248614),(2118,99516675170332),(2121,1531274456680013844),(2128,4353791929502516191257),(2129,11363577188362450542617),(2130,206715166064693),(2132,75566940623001156505231507),(2133,106115489931424),(2135,869297544769216608),(2137,1387155418501259283),(2140,6368991071057130144741433542836228),(2142,13422633001),(2143,106115489734752),(2151,108312969625746),(2153,828762948495499414),(2155,70125815077932806009831520),(2164,12953460780),(2168,9003015531098185310404),(2170,84628054391811776958373896),(2174,118209782390937),(2176,98960409075741),(2179,13422501973),(2182,94905362591999278646140963),(2188,121509792972828),(2189,1103500119159267481),(2190,15237474508084322050083),(2193,783718705347731559),(2200,8006828286427287388256),(2205,106114550341728),(2212,32039338390617948640468996),(2213,999917878290677856),(2214,7969961828124573556832),(2216,477900472504164619534889803879),(2217,9076798001594171441248),(2235,106115490046121),(2239,1947269793086627482792637315137564),(2240,70125888882923499357519968),(2243,67103500519891230627397728),(2247,95668317397088),(2250,103065279977135281921474582),(2253,64382421166437909448949856),(2264,1058473469204021350),(2270,128657692295196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2481076 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c404382b90e29 0xd8405e40e18d06 0x38464540bd82be 0x222435b85750f46) (w 0x8463190d7155a 0x165416e82cf065e 0x8b430b82f502be 0x6bc43040e185de)) (q (w 0x31d464687e105c6 0x57c0698ca32002 0x4062069c61705ea 0x14d428f91b119da) (w 0xbd4226843d04b6 0x318c11686171432 0x238453f82dd02be 0xe74069845f079e))) (q (q (w 0x3841258a19074e 0x17bc4448a4481a7 0x28d429a837f0caa 0xb74226843d2362) (w 0x322c0e7823d13de 0x34c07c80ed08be 0x214411680cb01c2 0x16540528a19074e)) (q (w 0x28aa052c01b05ea 0x2944e280cb8022 0x2947d340d38036 0x6243458640814b) (w 0x3fdc642800b0c42 0x3867eb815f105e 0x3344398803f2085 0x16243048abe8317)))) (q (q (q (w 0x8f647d83fa83db 0xd3412d882f1995 0x96c34584f084f7 0x52c51d88450e22) (w 0xbd455e82dd070e 0x9ee13d82af901e 0xae61a6833904b5 0x14d2069c0d30159)) (q (w 0xb7422681190636 0x28aa08ccf171442 0x4442883cb017a 0x345486742df8036) (w 0x462181c1a71b2a 0x27bc1e5881705ea 0x57c0088a2b209a 0x46415c8a348233))) (q (q (w 0x214400d80d305be 0xc0c167411993a2 0x57c17a82dd086e 0xd3415742b9869a) (w 0x20bc85442df82be 0xa2c7eb85350016 0x57c17a82ef04ee 0xabc3b9877b102e)) (q (w 0x57c069811905be 0x28ac00d83cb017a 0x9ea05ec01b0022 0xae213dc15f0232) (w 0x6e4069904d0796 0x4640a782110a6a 0x2f400d827b01a6 0x274400d80111456))))) (q (q (q (q (w 0xf0c15d84088023 0x185c0a380470016 0x205c014822910a2 0x3e9c00880a50836) (w 0x344139800a8023 0x6e0af858912ce 0x5ca008c0110159 0x57c2de890b0286)) (q (w 0x15441a74029850e 0x7bc2eb40478402 0x9641e940a58d1a 0x12cc0d040ad874e) (w 0x34642888aa817b 0xb740c790e90f69 0xa8466f40d3957a 0x5ec0d04119957a))) (q (q (w 0x34c5da82168287 0x28d46a389b3156e 0x281c51e89ef0232 0x3440088851101e) (w 0xefc121800a81a3 0x5f40f8820f04aa 0x5f415740d3883e 0x40a406888510232)) (q (w 0x5ee25981a281a3 0x28f20f7c0111c45 0x34433142018022 0x28842448dba841f) (w 0x19b43078a4513a2 0x1a14010918121ae 0xe9c39d82010ade 0x2c0e78aa88423)))) (q (q (q (w 0x186c02c8175189e 0x286210bc227084a 0x85c1078a070422 0x84608c8fa701a2) (w 0x210210bc47305a9 0x8e41a388bf1272 0x26a467c84311e82 0x29fc47c89bb129a)) (q (w 0x23a45338a450236 0x428c0468e1f11c2 0x1224413821708a6 0x286451081d101ba) (w 0x281c5058a3d13a2 0xb240088d6301a2 0xbaa107c20f0422 0x3e9c068820f084a))) (q (q (w 0xbd455e84a6841f 0xd140a54217901e 0x85c3ea82f5157a 0x1cec108820f042f) (w 0x63c3de420f81a2 0x344108c56f21d2 0x1c21642398e72 0xb34522824385d2)) (q (w 0x27bc1d382591632 0x4451e89d11432 0x1ce41078d6301a2 0x46f211cca070472) (w 0x8e4443856f065a 0x360211ccfa701a2 0xf7438a42739b46 0x9ee16e82f50e22)))))) (q (q (q (q (q (w 0xa1e25d80e515ed 0xb74874851f111d 0xae6239820f031e 0x3a043ca91bd0301) (w 0x184440a82990e26 0x89c17a8a45024e 0x5aa0c0c2dd13a2 0x13c413d878d237a)) (q (w 0x216c44a81810b8a 0x10c06280e504e6 0x2adc4648a21162e 0x26cc58c832714fe) (w 0x9641db837f134e 0xe9c39885fb1a8e 0x28f450c8a3513de 0x3441138a070572))) (q (q (w 0x8e410780111ac6 0x46410b40439f4e 0x10c06880e585ba 0x2e8433680628087) (w 0x117c010825b0d72 0xe7c108856f0182 0x1cec22c89d10682 0x3972031c011147a)) (q (w 0x31342a884df08ca 0x63c14e80bb05aa 0x4417a822b07ea 0x18c1c883a50e76) (w 0x42aa05dc8531456 0x5ae320819108f2 0x12cc09c824d0341 0x190c35585a70bae)))) (q (q (q (w 0x21c29a868702d6 0x15d43c687d50fb2 0xbd43de8adb0522 0xfd41a08011147a) (w 0x20541fb873b073e 0x20d45998a208273 0x21c17f816b0532 0x19fc2c685750f46)) (q (w 0x4e4010825b1f42 0x364522881507ee 0x207c1a080db13a2 0x2544451894d1352) (w 0x3fa447088e914ce 0x28d42fd80bb08be 0x286451580e300c6 0x10c6b180d1147a))) (q (q (w 0x18e0088a0710a6 0x1ce442982111455 0x36639c82428177 0x190c166888713a1) (w 0x29142f290931746 0x964474894d01b2 0x28ac05d845f1466 0x28f407189ef10a6)) (q (w 0x2ee50c83a70022 0x43a4023c18f008d 0x4e6125801105ba 0x26cc55b8f2f07a6) (w 0x42f42fd8d47076e 0x38c1d380bb146a 0x28f450c8a2b13de 0x44068885300c6))))) (q (q (q (q (w 0x3440728a070086 0x18e23880d28087 0xe7c22e80230559 0x1cec0ea80110216) (w 0x107c0be817f05ea 0x2ee02180d11f4e 0x8403c85730521 0xbd40e681c92232)) (q (w 0x10aa03cc2270022 0x465457b40d385ba 0x42e2bd811f0cda 0xfbc5229187018a) (w 0x17fc50c80fb01b2 0x89c0088a3d13a2 0x12cc167802108e2 0x5f416e82f503aa))) (q (q (w 0x15441ec81d282d7 0x840b5828505e2 0x4417a82cf03aa 0xb74238822702fa) (w 0x96c28f808682d7 0x1e40c48183217e 0x70c0e3908d0016 0x1ff40be82dd02d6)) (q (w 0x461a03cc0bf08e2 0x3647138a450216 0x28f44e885ff1432 0x3409440bf8022) (w 0x28d485e845d19a2 0x75401084b3017e 0x28644f7817d059e 0x4451e80d70bfe)))) (q (q (q (w 0xb7417a819913a2 0xe4019823c817f 0x12241058d0711de 0xce0088a3d01ae) (w 0xcc51084631339 0x15bc522832d0a6a 0x28640be80d9041a 0xb7417a819913de)) (q (w 0x26cc55289a88067 0xcc51a90bd19a2 0x2fc0e181c70016 0x1ff417a82dd0332) (w 0x35c2ff8a1913de 0x27440088a3d00f2 0x3d1c2ae85428067 0x452401e84b50ca2))) (q (q (w 0x2ff488690b90612 0x34344928b670866 0x26a44d889ab11f2 0xebc2448827134e) (w 0x288457e85fb19a2 0x34c8578a35217a 0x27bc0088a3d0ffa 0x10840be80991432)) (q (w 0x2ec7d3803310b2 0xe82019c04301a2 0x39201cc3bf01de 0x3172019c0d10066) (w 0x68201ec3c108ce 0xd3a021c1bf0516 0x9641b989570012 0xa646ab82d90496))))))) (q (q (q (q (q (q (w 0x29a03cc1130822 0x89c1e08467051a 0x170c245917e8177 0xa64018884105a6) (w 0x1c4438b85230f02 0x2dbc25984e5023a 0x183c5228af71c72 0x21c48c090d70cda)) (q (w 0x25444dd88a3129a 0x238447488e7237a 0x15bc5da8259065a 0x17fc06e88270422) (w 0x281c4e88a2113de 0x1ce482680bb0402 0x1ff4019881705ea 0x55205dc85110a6))) (q (q (w 0x26cc43b88c900f2 0x3743988cd1007e 0x281c4e88a3513de 0x119c01e8a3d03a2) (w 0x205c00883c11f12 0x11cc09c40798ffa 0x27bc3988f171632 0x288451a83a9209a)) (q (w 0x1e45038a3d13a2 0x1ff400880330176 0x291203cc8531456 0xb8438b8f6f144a) (w 0x28f439c881705ea 0x183c0a040bb8022 0x15bc39c90d72302 0x329c3868c68817f)))) (q (q (q (w 0x18d401082c3190e 0x30e422480bf0c86 0x23a44a8894d0176 0x15bc797832d11c2) (w 0x1ff41e0828d0422 0x38c82689ef0e72 0x4451e89d10bfe 0x37740df81a6817f)) (q (w 0x1ce417a80bb0fb6 0x183c2598b4e8177 0xb4c01885270a46 0x329c05d82990e1a) (w 0x12b41b981150ed2 0x23844a880e30bfe 0x239c43888e9129a 0x389c2b784551aca))) (q (q (w 0x4451e821104b2 0x11e482689ef0e72 0x23a44a68d530422 0x288422a8d6511c2) (w 0x274407185ff017e 0xcc39c8a3d140e 0x1e442887fd0022 0x44c52a8ba68177)) (q (w 0x2adc43b890502aa 0xfc40889b31442 0x74476a873119a2 0x281c4e88a3513de) (w 0xcc05d904d147a 0x1e442887fd0022 0x1f0a03cc8531456 0x1e7483e40bb84b2))))) (q (q (q (q (w 0xaba05fc81705ea 0x39440b811902d2 0x288203cc03300f2 0x3d401940d1976a) (w 0x16418c407980f2 0x1e47d340d3836a 0x3be6c68c6081b3 0x36403c902901c9)) (q (w 0x36612a908c80f3 0x5f4209847107d6 0x4405b80e58772 0x3e9a07ac0790066) (w 0x3d407b8fcb08e2 0x3d6019807902fa 0x3d40f784710ebd 0x2772085c03300f2))) (q (q (w 0x2c2718c73013e 0x2af416e80bf010e 0x205c5158a01043a 0xc2c20b80f50772) (w 0x11c47e881c301a6 0xcc08580f71f96 0x2a05fc07902fa 0xb8430782bb1b72)) (q (w 0x12431f918681a7 0xcb477385350ae6 0x389c2b78015041a 0xee440b801105ea) (w 0x34c757800b0e72 0x21440be83650826 0x554089840a802b 0x334401f89b310ee)))) (q (q (q (w 0x17fc06b8015146a 0x104c51e89d113de 0x3b841dc88170022 0x5600880b70ffa) (w 0xdcc25782af2275 0x554450887105b2 0x46451a8731007e 0x102c14c82bd0226)) (q (w 0x104c2ff80d70812 0x28f471189d113de 0x205c0088ee1002a 0xcc03c83b902fa) (w 0x1d841914015817e 0x70c15d8d950492 0xbd439c84e30016 0x105c02f830b102e))) (q (q (w 0x378c11480810106 0x1261cd84630772 0x2843de863d04b5 0xf8c005812d18e6) (w 0xb741d1845d0386 0x4417a839b0092 0x8a4185817d102e 0x467d383b91bc6)) (q (w 0x105c1dc812d0e79 0xb746ca800a8093 0x441858049157a 0x460198079002a) (w 0x3141f1817b0b45 0x1a4168810e802b 0x1b4c3d5818717d6 0x11941e08aef052e)))))) (q (q (q (q (q (w 0x17040e58fd68067 0xd4c0bc815f0642 0x9843ac874a80bf 0x45c02f88511cd6) (w 0x3fdc12d406986a6 0x1f7c112811700be 0x17e1a9817700d2 0x2c15887df1dcd)) (q (w 0x91417b82571e5a 0xd4c0bb8391074a 0x10fc28740698832 0x1fac2c48fd70732) (w 0xb5a03cc15f0b82 0x3fdc0628117015a 0x29140db8ab707be 0xa8c53587931366))) (q (q (w 0x40544f783a70e4e 0x13dc4e88a071432 0x4402f817902be 0xa5c49682408103) (w 0xadc3f0801108ce 0xc1a056c15f0b82 0x1e4735819d0ee6 0xc0203cc179022e)) (q (w 0x1e603c819f04ee 0x39ac0ce8cc9060d 0xf040bc83df015a 0x83429a40ad88ce) (w 0x45c0788461063e 0x119c01e80ad0206 0x2adc03c8bb51442 0x1814393881f1366)))) (q (q (q (w 0x274450389ef0ffe 0x440af805f0102 0x57c2c5835480bf 0x67412d830680f3) (w 0x1e42e08ff71cd6 0x57c0bc810508e2 0x1dec0a1405f80be 0x28f203cc3a502ee)) (q (w 0x634005405f80be 0xb1c17c805700a2 0x1e45e183851d92 0x440bb8391074a) (w 0x15e214806c80a3 0x26233800900a2 0x14d4025828d0065 0x2401e8b3512ae))) (q (q (w 0x26233805f0b2a 0x27ba019c8510609 0x12e4e88a1903ca 0x2402f80110066) (w 0x167c13489908067 0x832028c4670832 0x2a040c7e50faa 0xc7c0c38a6d001a)) (q (w 0x3b2429a82970e92 0xa3a056c03d08ce 0x37fc6bc8073047e 0x2b412d828d08ae) (w 0x14ec6a486430966 0xeb45378c0f16d2 0x2c644d487cf0756 0x37439382591e82))))) (q (q (q (q (w 0x1444e88a0713de 0x1ffc2fb8033007a 0x44004846700be 0x76c1b687b68013) (w 0x63c1a48a9b064a 0x441d28177053a 0x146405240338a66 0x291432181db010e)) (q (w 0x169c54d830f00d6 0xd241a7825d15ea 0x63c13f84b303d6 0x4400383a5053a) (w 0xe442fb84730066 0x214403f403381ba 0x286401985e7148a 0x2a6c3db81da8067))) (q (q (w 0x14d41a481a10ec2 0x2744503803312ae 0x5dc1c883a500f2 0x17c02b801108e6) (w 0x221429a40338012 0x5dc22b807f04b6 0x1e3c0f3403d873e 0x1fc12d87b5080e)) (q (w 0x2344288a45073e 0x281c50c8a21064e 0x44025817713a2 0xce004805f0066) (w 0x1ed4256879704d1 0x63c87481c110a2 0xf1423b404b88e6 0x12bc122800b04d2)))) (q (q (q (w 0x27bc20c839f178e 0x204c4d48f410e4e 0xc9c1e8885114ce 0x281c51080dd0752) (w 0x2402f87ff13a2 0x26008804b0066 0x70413e80430015 0x5dc0314033831e)) (q (w 0x11c401c803280a3 0x5dc07d81f08067 0x104c06c89608073 0xe44f781e51432) (w 0x11c40be89d10066 0x20bc1da40338022 0x15e25280a68073 0x22031c23b168a))) (q (q (w 0xdf2004c05f0066 0x186407c82790622 0x28f40e0815f02f2 0x43a40e087b48067) (w 0x18a02fc781031e 0xd62338e6d006a 0x4d43098f451eb5 0xb402740739032)) (q (w 0xb6008841b02b6 0xd2027c3370011 0x1e042298a2110a2 0x13c4f781671cbe) (w 0x12c50385f71432 0x13e00880090066 0x2ed451084671b21 0x1c9c85289b3156e)))))))) (q (q (q (q (q (q (q (w 0x281c027815b13de 0x87c01985f70096 0x69a019c0110012 0x1f6c1e381a5219e) (w 0x1e941d1818d0fda 0x8ec5a280630f2e 0xca025c467006a 0x315a004c00910b2)) (q (w 0x70410840338832 0x299c4d490a4809f 0x28640a48fac80c7 0x19fc3368033148a) (w 0x28f4010825b0d72 0xce21e856f0d0a 0x26a203cc9d1044e 0x3747a0802f20f6))) (q (q (w 0x13c51e82590bfe 0x1c9c4e887ff087a 0x44503807913de 0x414171402f8012) (w 0x27ba03cc6152002 0x96a028c0e500a2 0x8449486b90d06 0x4c3c087b30f76)) (q (w 0x89c2b781c11432 0x14669480510022 0x4450c81e5009d 0x24028802e810f) (w 0x2c1cf8b3e805f 0x109402c8c4f02ea 0xbc30d822702ee 0x7140b840518012)))) (q (q (q (w 0x59c0f9841b1506 0x1ecc06087811252 0x15bc0e086af0042 0xbc30d8227110e) (w 0x2602880110012 0x912017c4470ccd 0x10641bb8109073e 0x5fc198405187be)) (q (w 0x15ac8788090811b 0xa6c1cf845f005e 0x18140bb88510c6e 0x274450380d5040a) (w 0x182c0bc815f0012 0x349472c402f84da 0x389433c8b17130a 0x26cc53f8ab710ee))) (q (q (w 0x59c39390a5134e 0x4450c860513de 0xf61d2803c8123 0x19c02289170135) (w 0x15f459185a700ca 0x21cc4a6896b0236 0x23a42b58c31187a 0x214401e8fe908be)) (q (w 0xb240178a3d0c9a 0x13dc50c83a70122 0x35410286050b8a 0xbe00489d1140e) (w 0x3cbc133805b2079 0x70455b86671bf6 0x214485289b300fe 0x182c02889ef0e4e))))) (q (q (q (q (w 0x281c06a860504da 0x44017800913a2 0xddc122800a807b 0x206420c8bc7073e) (w 0x9040898e18808b 0x142c4d98b4510ee 0x20444768f411442 0x1144f788510e4e)) (q (w 0x206401e8a3d0c9a 0x1ffc0048a07005e 0xbe00889d10c0a 0x1fc19584570a69) (w 0xf60be817f10a2 0x2c23081c30601 0x1161ef810701e6 0x28640b381e500bd))) (q (q (w 0x1460088a3d13de 0x14420983b916ad 0x26cc43b81530226 0x11451e881f01ae) (w 0xbc01e89ef0e4e 0x27443ff8605040a 0xa6a017c0110012 0x354102808b08be)) (q (w 0x11e47918ee6807b 0x398412284a90016 0x1a44288813073e 0xd4c01e8a190832) (w 0xf6503800902f2 0x253c16288511025 0x193444985e11432 0x281c004803d147a)))) (q (q (q (w 0x204c5a28240807b 0x119408988510022 0x37944828e191442 0x42944d98ab710ee) (w 0xf44f780910e4e 0x29145038a5b01aa 0xbc27a800913a2 0x273c1f6403d8022)) (q (w 0x5f41a9808d0fda 0x2d2c3e0404582fe 0x118c5a284410886 0x116c0e084150776) (w 0xd9c11984ae80a3 0x10541608083010a 0x2d202dc0110382 0x3b9c70d800b037e))) (q (q (w 0x286442884771026 0x36dc4a788771512 0x31451e861d0c9a 0x3ec79683ed008a) (w 0x13d40bb817f083e 0xbc522803d02fa 0x17e008800913a2 0x14451083af0f25)) (q (w 0x28f450c88510546 0x291400487271c0a 0x1022028c01113de 0xee4428881300b6) (w 0x381451e80510826 0x291402f89ef0e4e 0x24017803d13a2 0x1a9417e402f8022)))))) (q (q (q (q (q (w 0x56c736839f08f2 0xd4201ec011084a 0x108430980591bc2 0x16e0e081d880a3) (w 0x1da41258d1d14f5 0xc040c78bbf0d36 0x234c8528a21060e 0x26cc4358a7f10e6)) (q (w 0x64c47088e911ce 0x1c9c3ff800914e2 0xb5a02fc0110546 0x115422f8a210036) (w 0x8d4428863700be 0x31407687811916 0xf7c4f781670c86 0x5e4189805504da))) (q (q (w 0x514004859502be 0x4450c86130b8a 0x214431b803c8037 0x240bb80590376) (w 0x29bc70185a0807b 0x26a412f824f12f6 0xa8c85282f3134e 0x38c01e89ef0e4e)) (q (w 0x6c51e85f70c9a 0x281c27b80091432 0x38c62d401b8022 0x38c451e85f70c9a) (w 0x1c9c8698455078a 0x27bc65e8a210816 0x2c5440c81352236 0x6c0ad841b00e6)))) (q (q (q (w 0x6e0088009140e 0xa8403f8cdd108d 0x28843c08a1d0c6e 0x118c0b38a190bee) (w 0x14487e8a3d13de 0xbc00d83570736 0x5e402d401b8022 0x286472f803d8c32)) (q (w 0x4418989ef140e 0x14422a849080a3 0x325c33c81e10242 0x28640b382a31c4a) (w 0x26cc46489a714fe 0xc4c4f78727214a 0x1460088a070bd6 0xc4c00481110079))) (q (q (w 0x124c42880510022 0x2914521802f0012 0x286201ec0110036 0x240ad81bb1fd2) (w 0x1c9c8524051940e 0x2adc4d4805113de 0x1784071894f14de 0x24503803d147a)) (q (w 0x6c52285eb005e 0x11a44f7403d8022 0x4112028c02f007a 0x1d345d7885f132a) (w 0x33c4d38a7f223a 0xd7c572881f002e 0x28644288167075e 0x29142bd864d0bd6))))) (q (q (q (q (w 0x1c9c16484631442 0x21440fd40178022 0x28f402882c9002e 0x5f41ab80990736) (w 0xbc00d8a43007a 0x14d200bc0110012 0xce464186370d3e 0x6e30a8587088a)) (q (w 0x1af2017c41f0089 0x1d2c8378521013a 0x162c1408107053e 0x301417180930fce) (w 0xce40bc815f06ea 0x7e201ec02f0c2a 0x39542c582810e96 0x1160ce817906d2))) (q (q (w 0x14642586a10a41 0x14d202ac0170879 0x1fc16d882d0102 0x284c6144059802e) (w 0x44ec0dc807d0d72 0x240ca868504a2 0x16e00b856f009e 0x2b5402fc36f0f3d)) (q (w 0x440be832b04c6 0x44ec2528ec080cb 0x1a14010805a80cf 0xe3c160405b802e) (w 0x440e080c104fa 0x1abc3178c8680d3 0x221c2b781c118d2 0x1ce00b861b0012)))) (q (q (q (w 0x27c423c892d1dd1 0x28648bb8419167a 0x13d452282510116 0x96c1b6836f1742) (w 0x86c89d822f0042 0xcc3428ad503ee 0x117c2b789d101aa 0x281c0048017009e)) (q (w 0x1c9c05d40338022 0x13c22f803313de 0x17fc50380170012 0x15451e801113a2) (w 0xcc00b80648067 0x845d0825a809f 0x183c8a689290f7a 0x12ba032c1c10ade))) (q (q (w 0x44c0fb8b0d103a 0x148c018815502b2 0x13d45228af50966 0x5c2b781c100ca) (w 0x44209800901ae 0x26a443b88c914de 0x1c9c043881f1366 0x28f42ff804f13de)) (q (w 0x27443ff801700aa 0x142004c0110066 0x28841d78e290062 0xafc3aa82a3023e) (w 0x70c40981a31432 0x16bc6c5800b0fe2 0x114062810701e6 0x196c29a819d105a))))))) (q (q (q (q (q (q (w 0x29144f7803d0be6 0x185400d802f09ea 0x27443ff81790672 0x5c004803302fa) (w 0x96c034401b8022 0x21c409814f1086 0x16427a805b13de 0x5c004803313a2)) (q (w 0x26008801b147a 0x5c039806509e9 0x2602a80110012 0x1ac54d805d05f1) (w 0xe941a781a90692 0x24239818f053a 0x11a00bc011073e 0x6e1c883a5030a))) (q (q (w 0x6a017c15f2021 0x1bc26f401b8012 0xbdc011846500ba 0xe9414e801b03ba) (w 0x2420c8185073e 0xce0048a348047 0x10a40c280170035 0x2a8a00bc47300da)) (q (w 0x6942bb87970002 0xe9415583830f6a 0xf60c7815f030a 0x27bc022c8a513a1) (w 0x28f450390e9007a 0x207c4d98877002e 0x1ffc42880330e4a 0xf6008800917f2)))) (q (q (q (w 0x11e036841913dd 0x6dc12582ed13a1 0x1d454585c5069e 0x1fa441785770d26) (w 0x1e5c17387b91096 0x7dc111821304d2 0x63c8748131095a 0x232423988130012)) (q (w 0x1c9c85289b310ee 0x245fc8a07008e 0x11e0088851007a 0xaac0b183830aed) (w 0x2420c8185074a 0x21dc022404f831e 0x27b44f7881f1366 0x28d451e87ff009e))) (q (q (w 0x11c5fc803d140e 0x27ba01ec0110012 0x27f45a4844b0036 0x28d450389d11432) (w 0x165400487ff002e 0x2a00dc011007a 0x176403a813b0506 0x20bc2bb86930766)) (q (w 0x1ee442587e90fce 0x84c134879705ce 0x63c87484ad0446 0x11cc409800909e6) (w 0x11451a40478022 0x21dc0238a0713de 0x8c4f6881f1366 0xf42ca86230036))))) (q (q (q (q (w 0x245fc87ff10a2 0x12cc0a6401b8022 0xcd47f7803b1e2a 0x94c062885f07fe) (w 0x29c4064824b04ca 0xc1451084531d8a 0x26cc55b89a714fe 0x1c9440f89b1124a)) (q (w 0x27440048bf90ffe 0x8e0088a3d02be 0x8c4f7825919b1 0x232442889d11432) (w 0x28d4392881f1366 0x245fc87ff0036 0x2882011c011140e 0x345c0488327060a))) (q (q (w 0x2adc01189d101ba 0x3a1c392881f1366 0x1ffc4288a07146a 0x4400d800917f2) (w 0x27440918a188047 0x1c9440f89b3156e 0x1ffc0118a07146a 0x4400d800917f2)) (q (w 0x12bc1c582688047 0x2420c8185073e 0xf0402b81b28077 0x204c5a2823b08ce) (w 0x288478b89ee807b 0x28d44e8803d0076 0x8c00d8009140e 0xb144d9403b90a2)))) (q (q (q (w 0x274430189d313de 0x204c01d8a07146a 0x245fc801b0046 0x12a00dc01110a2) (w 0x8ec2338e6d0f4e 0x3444f74023806a 0x1ffc40f89b3156e 0x180451a40358022)) (q (w 0x8dc4f68023006a 0x281c0d6821f0012 0x1e5c65e40238022 0x6141cf8237200a) (w 0xd60088009084a 0x37c0c989891b65 0x2adc4928455175e 0x26cc4d88a2114fe))) (q (q (w 0xe9c1518053134e 0x28644f78601175a 0x2401a89ed146a 0x6c5038023028a) (w 0x241a01dc01110a2 0x28d450c89ef074e 0x281c01a803b08be 0x6c42880090046)) (q (w 0x106c0ad80368047 0x6c01180358022 0x2f64383401b90a2 0x49c2f484e70cda) (w 0xa8c53f895112f6 0x380442d88950022 0x26a488e8a6f1a1a 0xcba011c81f134e)))))) (q (q (q (q (q (w 0xbc33f819f039e 0x161c80090070d6e 0x323201bc15f0c12 0x27ba01dc15f2002) (w 0x1da01ec01b0552 0xdbc163834b000e 0x77417c84191536 0x15642ba850d0062)) (q (w 0xe943da83f50966 0x63c0c2829d0556 0x1c94491801121d2 0x1ffc0048a3513de) (w 0xf400d80078022 0xffc33f85348063 0x27241fa815f22a6 0x17ec0c2827f074a))) (q (q (w 0xcf44e589c71382 0x6c00484f30062 0x2e72018c01121d2 0xc411689ef21d2) (w 0x52468b40318036 0x26cc55b82271d0e 0x440048a35179e 0xdc4e88a3d03ae)) (q (w 0x27bc1138009030a 0x75a01bc01b140e 0x7a44e9403d8012 0x28d44e88a1901aa) (w 0x4400d8009007a 0xc4503803713de 0xc600d80e7148a 0xde19e81d11391)))) (q (q (q (w 0x269c1c9895113e9 0x1c942738f4f074e 0x274451a8a19023e 0x272c3ff803d140e) (w 0x4400d80090b8a 0x6c073803113de 0x28840fb8c8e8063 0x2adc06a8de51496)) (q (w 0xcf485289b310ee 0x1c9c503800913a2 0x28d4874808f0022 0x2a471d403d8012) (w 0x3c5c4d98a211192 0xb243938a07214a 0x2451a803f067a 0x4400d803d13a2))) (q (q (w 0x281c0318904808b 0xcf4393803d008a 0x44004801b13a2 0x7d2022c031007b) (w 0x2912023c0090c22 0x3f6a01dca3d0076 0x115412780df119a 0x299c47d8a211f46)) (q (w 0x20ec64b88ef191e 0x59c50c87870f06 0x23c14980110592 0xea025c22d21d2) (w 0x28cc6a38f4f08be 0x23bc53f8a67134e 0x59c50c883b192e 0x28c201dc0110592))))) (q (q (q (q (w 0x1f343e78a8d1072 0x269c1bf895112f6 0x29142258f4f0bde 0xec20d80471fca) (w 0x28d4503804b0022 0x6c01880450012 0x272c1a180368063 0x14d201bc01109e6)) (q (w 0x1ee201dc52d00fe 0x24640de40458372 0x7e2025cd7310ce 0x34cc3c787e504de) (w 0x10a418a404f9096 0x22ba028c01b0cc6 0x29140ef80031332 0x32401d826504a6))) (q (q (w 0xe7c22983f517be 0xf44f78017030a 0x282c5108a19006e 0x1c94503803100a2) (w 0x26cc55b89a711f2 0x27440048a3513a6 0x3fa2001c0110036 0x207c4d98a19156e)) (q (w 0xf439280d5000e 0xdc3ff8a35140e 0x6c4e880090062 0x27ba001c0110006) (w 0xc400d803d0462 0xd7442540038006 0x269c4bd884f0f96 0x174a003c0111e9e)))) (q (q (q (w 0x320c31b86110872 0x4c3c08007148a 0x286400bc0110546 0x13cc51a80db13de) (w 0x1a01dc0110012 0x27bc52287810546 0x1e0088a3502ce 0x6c00180310075)) (q (w 0xec116802c8077 0xe00d80310006 0x321a00dc0ef1c71 0x184435b914b18d6) (w 0xfc2018cc830c6e 0x2c07f83b1077a 0x61417d846104ea 0xc740bf817d0012))) (q (q (w 0x44001842113de 0x3f6c1948b5c8077 0x23cc56888fb10e2 0xf682d848911de) (w 0x323a028c05f0021 0xa2487484a900ce 0x14e001846f031e 0x1b5413785b703d9)) (q (w 0x182473787dd053e 0xeec0be83ef01e6 0x13cc2c3800308c6 0x33e202ac0110012) (w 0xcf4510829917ee 0x2744392833b04c6 0xc0048a3513de 0x288202bc011100a))))))))) (q (q (q (q (q (q (q (w 0x274419e8053143a 0x4402b800910a2 0x8455f825a80a7 0x41c079800b00aa) (w 0x5f42318ec907de 0x24279800314ca 0x442c38609088a 0x288457e803c80ab)) (q (w 0x63201ec0110546 0x14d40d78f73147e 0x2be42df800b0056 0xf840e181c71a36) (w 0x118c8578ec900aa 0x4cc5328445007a 0x79451e86090b0e 0xc0be800909e6))) (q (q (w 0x274400987810592 0x274419f8a450022 0xcc02b805310a2 0xa01eca190022) (w 0x317c8cd40538736 0x2f3c51e80ff040e 0x23cc53f8871134e 0xa8c210885120b6)) (q (w 0xc2318a210e52 0xf401d80530022 0xfb201ec0331432 0x20c0b2805d0876) (w 0xe7c1568bcb095e 0x240bf841f030a 0xb6a029c00302fa 0xd0c2a881a30fca)))) (q (q (q (w 0xc0be800909e6 0x63c874834f0022 0x242401c405588de 0x754670825b0372) (w 0x41638637034a 0x40147338797148a 0x614131839f0532 0x27444f7807b02fe)) (q (w 0x5f400480330e4a 0x6008803d0006 0x43a41a780710f71 0x24144846f031e) (w 0x11c406640398006 0x9bc0a640578006 0x384423882d1fde 0x4141fe8057038e))) (q (q (w 0x18dc001800908e2 0x44019833f148a 0x228c5e9815680af 0xfc47988f510e2) (w 0x379c60940598022 0x231c88e88a3012e 0x2efc2018dcb1182 0x28f402b820500b2)) (q (w 0x28841d7803903ca 0x1ffc522863710d6 0x1e04151800917f2 0x44019833f0026) (w 0x601e800113a2 0xe6000805313dd 0x28f40f2828900a9 0xcc19f8a450686))))) (q (q (q (q (w 0x44001800909e6 0xe401e800113a2 0xe601d80019432 0xfb43f187e9108d) (w 0x3a4003403b82fa 0xec0e181c70016 0x4c3c08421007a 0x5f404c82c90162)) (q (w 0x401c80030012 0x193401140138022 0x28841d78013147a 0x26451a84630c02) (w 0x5f400488590736 0x5143ff803d0006 0x4401c87270002 0x27c25740139432))) (q (q (w 0x2407f82072336 0x8e11680030842 0x13cc42c8031000d 0xb24011822d0012) (w 0xf400980030002 0x650c80110072 0x2003c6550c81 0x172009c00301ca)) (q (w 0x14400f87bb0142 0xe7c0c282ad0566 0x240bf83ff04c6 0xc000841302fa) (w 0x5f42388396803f 0x12ba011c0010006 0xe7c15682b302ca 0xc00084130012)))) (q (q (q (w 0xfc51381568063 0x27ba01cc0110ffe 0x28d410280390062 0x44c0048bf913a2) (w 0xc1dc84130816 0x214400980011026 0x4e0008851006a 0x94494807d05c9)) (q (w 0x182429f813d088a 0xee420983710b0e 0x9600980030002 0x1ae41f887b12261) (w 0x41dc84130d6e 0x434a018c0130006 0xd65e584af10fe 0x44c40d781b10f79))) (q (q (w 0x4c20985bd0b82 0x4001817d20da 0x71c083906c8073 0xe3c6c380388077) (w 0x41b40e191231fae 0x204c204801302fa 0xc00084130772 0x96c15a403d8022)) (q (w 0x14600180010826 0xcbc25787ad009d 0x34d4230887f0d12 0x14401e83e301e6) (w 0x53c00484f30686 0xee4209840b0146 0x14c00088130006 0x14d201ec0110026)))))) (q (q (q (q (q (w 0x212c41686a9008a 0xe3c3cb84af05ce 0xc2098013029e 0x30ac83640458002) (w 0x11489182c11c6a 0x10240be8053007a 0x28c23884130772 0xc00980011026)) (q (w 0x70c867403d8022 0x81c30b814707ca 0xc000841301fe 0x18d435c40458026) (w 0x30c89881970c76 0x4ac3f0813702e6 0x12ba027ccb5025a 0x14403080250d46))) (q (q (w 0x182409e867f1252 0x2427985871562 0x400189b50826 0x14d2012c0110026) (w 0xac32d86551936 0x104c0048039095e 0xae00980030002 0xc000841322a1)) (q (w 0x2c7eb802b0022 0xc0be906d0386 0x104c01a402b8002 0xd600980030002) (w 0xc412d85b703f1 0x3c9c3f081f3000e 0x104c20489f1161a 0x450d83e30772)))) (q (q (q (w 0x3342003c0030026 0xa645ae8871135e 0xdcc49484a3000e 0x3cc230800b006a) (w 0x286c19e88050056 0x944f789d10002 0x4c0018a35003e 0xea003c0110012)) (q (w 0x1c000800302fa 0x14ec1b18332800f 0x5546b589df1162 0x21dc5378d0d0bfa) (w 0x26cc4d488f9223a 0x209c01f881f134e 0x27bc4f681d101ae 0x28f4019844b1442))) (q (q (w 0x34a450d90af003e 0x104c1b883f30012 0x274400180010772 0x4400388050026) (w 0x13c0054007807a 0x5f40048fd10386 0x56c18583b90826 0x30d411680230002)) (q (w 0x7e00380130006 0xa6400a8903128d 0x11743bc813f0f5a 0x7c07583e308c2) (w 0x28f4522857b0bde 0x104c0048a1b008e 0x4c39280450616 0x1c019800302fa))))) (q (q (q (q (w 0x8b401680110002 0x60008013000e 0xe00080cb140d 0x3e9a003c0011455) (w 0x4141ed40098002 0x71c059401382fa 0x4c15b846b0386 0x360a009c10508fa)) (q (w 0x54200fc78f105a 0xf341bc89cf1b9e 0xa240bc83390c2a 0x9630a82948047) (w 0x1a001c00313a1 0x11d4063402b90aa 0x154c1eb402d8006 0x153a018ca211432))) (q (q (w 0x4423e88771192 0xd64d98cd08067 0xc415989ef0ffe 0x5f468d8a450e4a) (w 0xdc8008013146a 0x414015800900f2 0xe600880070006 0x10d449a84050e01)) (q (w 0x40240578955085e 0x164c42f899b02aa 0x7f424c8d7d10d2 0x24bc5ee8d730412) (w 0x21dc47f88c90066 0x27bc1bd803f0072 0x139c01888130566 0x28d45108a450e4a)))) (q (q (q (w 0x4c68d8037089e 0x414800802d00f2 0x1ffc001817d0012 0x4e00880070056) (w 0x2d1476b840d04d5 0xc2016c0030012 0x80c1238a190432 0x1c9414480070026)) (q (w 0x242798343148a 0xc0158023146a 0x43d443a40318022 0x42844d9853710ee) (w 0x139c3ff89d30316 0x12741c08011007e 0x6401b8a35148a 0xd0c0168a2108a2))) (q (q (w 0xac011800909e6 0x80c001803113de 0x6600880070026 0x1ffc24b80330069) (w 0xc44f78dd91026 0x28d42798343148a 0x240018023006e 0x1c01580130406)) (q (w 0x26ac668402d8022 0x27bc0168019121e 0x8c01b8a350062 0xac3ff80030012) (w 0x3c53c40198022 0xa9415384811e7a 0x21dc0ab8153012a 0x26cc08f8e670b8e))))))) (q (q (q (q (q (q (w 0x274c2738a19134e 0x80c51a8a450e4a 0x13cc1a182470022 0xc004817f004a) (w 0x4400380130056 0x379c79e804a8007 0x14dc4d988771192 0x1ffc0c590a1103e)) (q (w 0x44273803f0e4e 0x13cc51a8343148a 0xc4f7837b087a 0x80c01585950012) (w 0x4400380130032 0x14d40a581fe8007 0x2431b8587088a 0xcf42f98339148a))) (q (q (w 0x1c23e80030bbe 0x1a001c9d10056 0x514001c0030cb2 0x99400783d48027) (w 0x3e00985090082 0xbec2118d1307f1 0x660088003063a 0xffc197826f1b9d)) (q (w 0xac0af8c630c2e 0xa2011c1850006 0x185c0af8aad1a36 0x2912012c0030056) (w 0x28d47a788530686 0x1c26c8a671352 0x44015843d09e6 0xe343c8810c8053)))) (q (q (q (w 0x9bc0148a19153a 0x281c7eb85bd0b7e 0x8c12581cf0396 0x57c6318617030a) (w 0x8e4f780030056 0x9600084270049 0x21343368853003d 0x15e40128a35148a)) (q (w 0x346c2dd85bd04de 0x57c63180070c2e 0xac21e80230592 0x286200fc0030022) (w 0x20b43c7801705ce 0x196c51a88530a6a 0x1c21e84f3003e 0x8c015815f18c6))) (q (q (w 0x291200fc0030022 0xd0c011c9a91e9e 0x2864538885314ce 0x16546458a3502ba) (w 0x1c88080ed018a 0x10f4279801f01f2 0x27bc00180110056 0x5c51a4025940e)) (q (w 0x9400388530053 0xc015843d09e6 0x33741ad402d8022 0x11140af88130172) (w 0x404001802b0c2e 0x322c50c82771bba 0x3f4230859510a6 0xb400f800701da))))) (q (q (q (q (w 0x3aec01140318006 0x3cbc51a8a1914ce 0x13cc503802d0062 0x3e4062802b087a) (w 0xc0088025003e 0x3fc00c89ee803f 0xba011c003003e 0xc2c7e890010386)) (q (w 0x28d400b8a1902de 0x1c004843d09e6 0x3fc015861702be 0x40018023003e) (w 0x8e51e801f8022 0x1340138dc705f1 0x960018011074a 0x94013cd110555))) (q (q (w 0x6141ca829d0056 0x10a012c01f031e 0xa2016c18f0382 0xa6008800309e6) (w 0xa42b781c10f65 0x27bc50c818f101a 0x26012802b0012 0x10740ae82710015)) (q (w 0x960018185072a 0xbe00186111169 0x42cc018c1e30249 0x21344a88ab718c2) (w 0x139c5f189a71366 0x29142fd8bcf0af6 0x281c00e89ef146a 0x13cc0b08853005e)))) (q (q (q (w 0x1ffc005800d005a 0x24012802b07e6 0x440118013000e 0xe2406040258006) (w 0xc2016c003031e 0x31848598031850e 0x21344a88ab714de 0x139c4d389b31352)) (q (w 0x29142fd8bcf0af6 0xb4279802f146a 0x8d44298a07003a 0x1ffc0158007004a) (w 0x8c009800907e6 0x6fc7be40258022 0xce001804d0c36 0x1f243598c8309e9))) (q (q (w 0xc008856f0c36 0xce019800a806b 0x320c29691bd0d6d 0xde00190210c22) (w 0x12cc312825b0341 0x139c00dc00f0036 0x312443c8037148a 0x24946ed90b312ca)) (q (w 0x26c41298951156e 0x72c76289a71366 0x2f3c4fe83a7001a 0x286400587250bf6) (w 0x327c3ff8033146a 0x8c0c282c910a6 0x302006c0010022 0xf9c01a8b870042)))))) (q (q (q (q (q (w 0x96c05e40338006 0x19ec43c8625001e 0x10047f189651892 0x376c859857b09ce) (w 0x254455b8925148a 0x26c401b826514fe 0x27f476289a71366 0xe9c39285fb179e)) (q (w 0x73c0198a19146a 0xb240c2800d046a 0x8c0088853193e 0x884883400d8002) (w 0x28644f787271cbe 0x1c42a800d001f 0x8c0128a07193e 0x3600080110006))) (q (q (w 0x463c08983c902d9 0x19b44a88d8518c2 0x207c42684e7134e 0x15ec2f28161146a) (w 0x103c20e815d0066 0xc42a88530ffe 0x288201ac0110046 0xea44bd87010596)) (q (w 0xdfc4d384e70f9a 0xbc2fd8d47148a 0x1c9c11084f3146a 0x214c01a8a0713de) (w 0x340038855166e 0x8c00880250ffe 0x26a46a340358006 0x22dc55b90268073)))) (q (q (q (w 0x28d440f89a71366 0x107401985e502c2 0x4401187ff081e 0xe451a403b8006) (w 0x1c9c818822114ce 0x281c429803b13de 0x1c42a800d004a 0xc0118035018a)) (q (w 0x9c14e400d8022 0x18dc2c74025803e 0x6a013c0030c22 0x312442d887912c6) (w 0x9944a88ab7124a 0x26cc4d8824b04a6 0x2f3c2738ba3134e 0x29141d387250bf6))) (q (q (w 0x13cc0138a19146a 0x1ffc16481850066 0x4401188530156 0x2459b8a07001e) (w 0xc0038855001a 0x3182004c0110046 0x26a44a88a6f0062 0x139c4268be3134e)) (q (w 0x29142fd8d470af6 0xbc00e89ef146a 0x942798161140e 0x143ff8853005a) (w 0x1c42a800d0156 0x8c009800907e6 0x102a002c0030022 0x3e0018813083a))))) (q (q (q (q (w 0x17ec75c82990821 0xdec12c8221146a 0x204c00789ef0e4e 0xf140028a0710a6) (w 0x1c42a8009025a 0xc011800d0ffe 0x1c9c00840058022 0x3620b80028013)) (q (w 0x8a007c4f30021 0x1ffc00840138bf6 0x7609780028037 0x8a012c5e50045) (w 0x7c81c40278af6 0xc67068010803f 0xa019ccb50005 0xc3400140358616))) (q (q (w 0xee30d80028073 0xa01ec8e30021 0xbec008403f863a 0x3f4400140118006) (w 0x10e07b80028083 0xa000c0010335 0x12400140458112 0x5600a8022808f)) (q (w 0x2a001c0170005 0x1401f83170022 0x291401380148023 0xcc53783e908c2) (w 0xd40208813005e 0x28644d4800d0772 0x28d4009800319a2 0xac429802d001e)))) (q (q (w 0xa240be801b13de 0x1c0c78011000a 0x1402280188007 0x74612400f8006) (w 0xc40c38025148a 0x92c4f78a190016 0x11ac01c83fd07de 0xc0be801b0776)) (q (w 0x1c0028043001e 0x207c0128a448023 0x29fc42a89a7006e 0x288450c8009007a) (w 0x6c008885313de 0x4c007001e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,103916331442205),(1,44),(2,180),(3,64),(4,1490972),(6,12416639157),(7,169),(15,14363025563),(16,15906611296),(20,900789201149550633),(25,135252212621459),(26,12282404997),(29,14564270176),(32,1098978926540390548),(33,12147925020),(35,100617461850238),(190,2007221),(213,8117553799511812325472),(224,1908937),(225,12148056227),(266,118210050375776),(298,103366442524835),(301,1941722),(560,15234908292),(695,14027399264),(809,56524071293059637711978541),(1030,131400095686697),(1033,16577388670),(1442,16845856894)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2481076 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (w 0x214c40980330015 0x2401a80410386 0x140be8043000e 0x4600f87f08013) (w 0x1ecc12d80210355 0xa40e0856f0076 0x3c4f78855101a 0x194a007c00710a6)) (q (w 0x45a282150022 0x204c005846104aa 0x341dc8035008e 0x214c42a800f1432) (w 0x140be8009000e 0x6 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h56 h58 h60 h62 h64 h95 h120 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have good : Claims4 f s2481076 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u60 (R u57 Z3002 57) 60),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z769,Z4022,Z769,Z769⟩,(R Z1364 u28 28),(R u60 Z2240 60)⟩,⟨⟨(R u71 Z320 71),Z3384,(R u71 Z320 71),(R u71 Z320 71)⟩,Z904,Z1559,Z2411⟩,⟨⟨Z483,Z3601,Z483,Z483⟩,Z1023,Z1833,Z2615⟩,⟨⟨(R Z621 u5 5),Z3792,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1199,(R u57 Z2076 57),Z2806⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3105,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z797,(R (R Z4063 u62 62) u126 126),Z797,Z797⟩,Z1432,(R Z2274 u124 124)⟩,⟨⟨(R u71 Z367 71),Z3436,(R u71 Z367 71),(R u71 Z367 71)⟩,Z924,Z1644,Z2463⟩,⟨⟨Z509,Z3653,Z509,Z509⟩,(R Z1072 u69 69),Z1866,Z2650⟩,⟨⟨Z662,Z3835,Z662,Z662⟩,(R u120 Z1227 120),(R Z2140 u58 58),(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3237,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u65 Z849 65),Z4141,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z1495 u95 95),Z2325⟩,⟨⟨(R u65 Z431 65),Z3508,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z966 u67 67),Z1731,(R u57 Z2490 57)⟩,⟨⟨(R Z541 u67 67),Z3696,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1111,(R u37 Z1913 37),(R u120 Z2686 120)⟩,⟨⟨Z688,Z3940,Z688,Z688⟩,(R u121 Z1274 121),Z2168,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3323,(R Z191 u67 67),(R Z191 u67 67)⟩,Z879,(R Z1524 u62 62),Z2373⟩,⟨⟨Z458,Z3563,Z458,Z458⟩,Z999,(R Z1761 u97 97),(R Z2563 u58 58)⟩,⟨⟨Z579,Z3746,Z579,Z579⟩,(R u7 Z1149 7),(R (R Z2035 u39 39) u56 56),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z722 7),Z3982,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1328,Z2224,(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z3013 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z775,Z4033,Z775,Z775⟩,(R Z1389 u95 95),Z2250⟩,⟨⟨Z334,Z3390,Z334,Z334⟩,Z908,Z1566,Z2418⟩,⟨⟨Z487,Z3613,Z487,Z487⟩,Z1032,Z1842,Z2627⟩,⟨⟨Z632,Z3809,Z632,Z632⟩,(R u120 Z1212 120),(R u121 Z2096 121),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z3123 57),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z801,Z4074,Z801,Z801⟩,(R Z1444 u124 124),(R u37 Z2290 37)⟩,⟨⟨Z386,Z3452,Z386,Z386⟩,(R Z938 u3 3),(R (R Z1654 u95 95) u128 128),Z2470⟩,⟨⟨(R Z519 u3 3),Z3661,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1077,Z1870,Z2657⟩,⟨⟨Z668,Z3859,Z668,Z668⟩,(R u57 Z1242 57),Z2144,(R u120 Z2895 120)⟩⟩,⟨⟨⟨Z179,(R (R Z3260 u95 95) u128 128),Z179,Z179⟩,⟨Z859,Z4148,Z859,Z859⟩,(R Z1499 u95 95),Z2336⟩,⟨⟨Z443,Z3515,Z443,Z443⟩,Z970,(R Z1737 u33 33),(R u57 Z2503 57)⟩,⟨⟨Z548,Z3708,Z548,Z548⟩,Z1124,(R u101 Z1934 101),Z2700⟩,⟨⟨Z699,Z3951,Z699,Z699⟩,(R u121 Z1280 121),Z2193,(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z285,Z3328,Z285,Z285⟩,Z883,Z1531,(R Z2380 u126 126)⟩,⟨⟨Z467,Z3569,Z467,Z467⟩,Z1005,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2583⟩,⟨⟨Z588,Z3756,Z588,Z588⟩,(R u71 Z1165 71),(R u120 Z2051 120),Z2753⟩,⟨⟨(R u71 Z733 71),Z3991,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1336,Z2228,(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u121 Z3037 121),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z785,Z4042,Z785,Z785⟩,(R Z1393 u95 95),Z2256⟩,⟨⟨(R u7 Z341 7),Z3410,(R u7 Z341 7),(R u7 Z341 7)⟩,Z912,Z1577,Z2427⟩,⟨⟨Z492,Z3619,Z492,Z492⟩,Z1051,Z1848,Z2641⟩,⟨⟨Z641,Z3818,Z641,Z641⟩,Z1219,(R u121 Z2109 121),(R u120 Z2836 120)⟩⟩,⟨⟨⟨Z141,(R u121 Z3144 121),Z141,Z141⟩,⟨Z805,Z4108,Z805,Z805⟩,Z1469,(R u101 Z2307 101)⟩,⟨⟨(R u1 Z398 1),Z3469,(R u1 Z398 1),(R u1 Z398 1)⟩,Z948,(R Z1658 u128 128),Z2479⟩,⟨⟨Z525,Z3668,Z525,Z525⟩,Z1095,(R u101 Z1892 101),(R u60 Z2667 60)⟩,⟨⟨Z676,Z3863,Z676,Z676⟩,(R u57 Z1250 57),Z2152,(R u120 Z2904 120)⟩⟩,⟨⟨⟨Z183,(R u64 (R u60 Z3270 60) 64),Z183,Z183⟩,⟨Z868,Z4157,Z868,Z868⟩,Z1503,Z2347⟩,⟨⟨Z450,Z3530,Z450,Z450⟩,Z986,Z1752,(R u121 Z2525 121)⟩,⟨⟨Z568,Z3716,Z568,Z568⟩,Z1129,(R u101 Z1938 101),(R u37 Z2716 37)⟩,⟨⟨Z703,(R (R Z3958 u62 62) u126 126),Z703,Z703⟩,(R (R Z1311 u28 28) u58 58),Z2214,(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨Z290,Z3335,Z290,Z290⟩,Z892,Z1538,Z2388⟩,⟨⟨Z473,Z3575,Z473,Z473⟩,Z1010,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2589⟩,⟨⟨Z595,Z3776,Z595,Z595⟩,(R Z1177 u95 95),Z2055,(R u120 Z2780 120)⟩,⟨⟨(R u71 Z746 71),Z4000,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1340,Z2232,(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R u121 Z3041 121),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z791,(R (R Z4048 u62 62) u126 126),Z791,Z791⟩,Z1425,Z2264⟩,⟨⟨(R u71 Z362 71),Z3427,(R u71 Z362 71),(R u71 Z362 71)⟩,Z917,(R u64 Z1616 64),Z2439⟩,⟨⟨Z497,Z3641,Z497,Z497⟩,Z1060,Z1859,Z2645⟩,⟨⟨(R Z651 u69 69),Z3824,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u120 Z1223 120),Z2126,Z2843⟩⟩,⟨⟨⟨Z158,(R u64 Z3219 64),Z158,Z158⟩,⟨(R u1 Z823 1),Z4132,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1473,(R u101 Z2316 101)⟩,⟨⟨(R u65 Z418 65),Z3488,(R u65 Z418 65),(R u65 Z418 65)⟩,Z956,Z1726,(R Z2485 u128 128)⟩,⟨⟨Z532,Z3675,Z532,Z532⟩,Z1102,(R u37 Z1908 37),(R u120 Z2679 120)⟩,⟨⟨Z680,Z3875,Z680,Z680⟩,(R u121 Z1265 121),Z2164,(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨⟨Z187,Z3318,Z187,Z187⟩,Z875,Z1511,Z2362⟩,⟨⟨Z454,Z3546,Z454,Z454⟩,(R Z995 u28 28),Z1756,Z2541⟩,⟨⟨(R Z572 u28 28),Z3724,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u7 Z1139 7),Z2011,(R u101 Z2734 101)⟩,⟨⟨(R u7 Z713 7),Z3973,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1317,Z2220,(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3351,(R Z296 u69 69),(R Z296 u69 69)⟩,Z899,(R Z1551 u126 126),(R Z2404 u39 39)⟩,⟨⟨Z479,Z3589,Z479,Z479⟩,Z1019,Z1821,Z2593⟩,⟨⟨Z599,Z3783,Z599,Z599⟩,Z1187,Z2064,(R u120 Z2792 120)⟩,⟨⟨Z759,(R (R Z4015 u62 62) u126 126),Z759,Z759⟩,Z1358,Z2236,(R (R Z2998 u124 124) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u60 (R u57 Z3003 57) 60),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z770,Z4025,Z770,Z770⟩,(R Z1365 u28 28),Z2241⟩,⟨⟨(R u71 Z321 71),Z3385,(R u71 Z321 71),(R u71 Z321 71)⟩,Z905,Z1560,Z2412⟩,⟨⟨Z484,Z3608,Z484,Z484⟩,Z1025,Z1834,Z2616⟩,⟨⟨Z626,Z3801,Z626,Z626⟩,(R Z1206 u56 56),(R u57 Z2080 57),Z2817⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z3116 57),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z798,Z4064,Z798,Z798⟩,Z1434,(R Z2275 u124 124)⟩,⟨⟨(R u71 Z368 71),Z3437,(R u71 Z368 71),(R u71 Z368 71)⟩,Z926,Z1646,Z2465⟩,⟨⟨Z512,Z3656,Z512,Z512⟩,(R Z1073 u69 69),Z1867,Z2651⟩,⟨⟨Z663,Z3840,Z663,Z663⟩,(R u120 Z1228 120),(R Z2141 u58 58),(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3251,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R u65 Z851 65),Z4142,(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z1496 u95 95),Z2329⟩,⟨⟨Z436,Z3509,Z436,Z436⟩,(R Z967 u67 67),Z1732,(R u57 Z2493 57)⟩,⟨⟨(R Z545 u67 67),Z3699,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1120,Z1931,Z2689⟩,⟨⟨Z689,Z3944,Z689,Z689⟩,(R u121 Z1276 121),Z2169,(R u57 Z2922 57)⟩⟩,⟨⟨⟨Z261,Z3324,Z261,Z261⟩,Z880,Z1527,(R Z2376 u126 126)⟩,⟨⟨Z459,Z3564,Z459,Z459⟩,Z1000,(R Z1763 u97 97),(R Z2565 u58 58)⟩,⟨⟨Z581,Z3752,Z581,Z581⟩,Z1151,Z2048,(R u101 Z2745 101)⟩,⟨⟨(R u7 Z723 7),Z3984,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1331,Z2225,(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u57 Z3014 57),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z776,Z4034,Z776,Z776⟩,(R Z1390 u95 95),Z2251⟩,⟨⟨(R u7 Z335 7),Z3397,(R u7 Z335 7),(R u7 Z335 7)⟩,Z909,Z1568,Z2420⟩,⟨⟨Z488,Z3614,Z488,Z488⟩,Z1038,Z1843,Z2630⟩,⟨⟨Z635,Z3810,Z635,Z635⟩,Z1213,(R u121 Z2100 121),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u57 Z3124 57),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z802,(R (R Z4077 u62 62) u126 126),Z802,Z802⟩,(R Z1445 u124 124),(R u37 Z2294 37)⟩,⟨⟨Z387,Z3456,Z387,Z387⟩,(R Z940 u3 3),(R (R Z1655 u95 95) u128 128),Z2472⟩,⟨⟨Z520,Z3663,Z520,Z520⟩,Z1083,(R u37 Z1885 37),(R u60 Z2661 60)⟩,⟨⟨Z671,Z3860,Z671,Z671⟩,(R u57 Z1244 57),Z2145,(R u120 Z2897 120)⟩⟩,⟨⟨⟨Z180,(R (R Z3261 u95 95) u128 128),Z180,Z180⟩,⟨Z864,(R (R Z4151 u62 62) u126 126),Z864,Z864⟩,Z1500,Z2340⟩,⟨⟨Z444,Z3517,Z444,Z444⟩,Z973,Z1749,(R u121 Z2516 121)⟩,⟨⟨Z551,Z3712,Z551,Z551⟩,Z1125,(R u101 Z1935 101),(R u37 Z2703 37)⟩,⟨⟨Z700,Z3952,Z700,Z700⟩,Z1288,Z2194,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z287,Z3330,Z287,Z287⟩,Z884,Z1532,(R Z2381 u126 126)⟩,⟨⟨Z469,Z3570,Z469,Z469⟩,Z1007,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2585⟩,⟨⟨Z590,Z3762,Z590,Z590⟩,(R u71 Z1167 71),Z2052,Z2760⟩,⟨⟨(R u71 Z736 71),Z3993,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1337,(R u60 Z2229 60),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R u121 Z3038 121),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z787,Z4043,Z787,Z787⟩,Z1421,Z2258⟩,⟨⟨(R u7 Z342 7),Z3417,(R u7 Z342 7),(R u7 Z342 7)⟩,Z913,Z1606,(R Z2430 u103 103)⟩,⟨⟨Z493,Z3620,Z493,Z493⟩,Z1053,Z1850,Z2642⟩,⟨⟨Z644,Z3820,Z644,Z644⟩,Z1220,(R Z2112 u97 97),(R u120 Z2837 120)⟩⟩,⟨⟨⟨Z155,(R u121 Z3149 121),Z155,Z155⟩,⟨Z806,Z4109,Z806,Z806⟩,Z1470,(R u101 Z2310 101)⟩,⟨⟨(R u1 Z402 1),Z3477,(R u1 Z402 1),(R u1 Z402 1)⟩,Z950,Z1712,(R Z2482 u128 128)⟩,⟨⟨Z526,Z3670,Z526,Z526⟩,Z1098,(R u101 Z1901 101),(R u120 Z2674 120)⟩,⟨⟨Z677,Z3864,Z677,Z677⟩,(R u57 Z1251 57),Z2156,(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨⟨Z184,(R u64 (R u60 Z3271 60) 64),Z184,Z184⟩,⟨Z869,(R (R Z4160 u62 62) u126 126),Z869,Z869⟩,Z1505,(R Z2353 u62 62)⟩,⟨⟨Z451,Z3531,Z451,Z451⟩,(R Z991 u28 28),Z1753,(R u121 Z2529 121)⟩,⟨⟨(R Z569 u28 28),Z3718,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u7 Z1132 7),(R u101 Z1939 101),Z2722⟩,⟨⟨Z704,Z3961,Z704,Z704⟩,(R (R Z1312 u28 28) u58 58),Z2217,(R u121 Z2930 121)⟩⟩,⟨⟨⟨Z291,Z3337,Z291,Z291⟩,Z894,Z1540,Z2389⟩,⟨⟨Z476,Z3577,Z476,Z476⟩,Z1011,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2590⟩,⟨⟨Z596,Z3778,Z596,Z596⟩,Z1182,(R u120 Z2056 120),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z749 71),Z4002,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1341,(R u60 Z2233 60),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨⟨Z61,(R Z3050 u124 124),Z61,Z61⟩,⟨Z794,Z4049,Z794,Z794⟩,Z1426,Z2267⟩,⟨⟨(R u71 Z364 71),Z3432,(R u71 Z364 71),(R u71 Z364 71)⟩,Z919,(R u64 Z1622 64),(R u64 Z2454 64)⟩,⟨⟨Z499,Z3644,Z499,Z499⟩,Z1062,Z1860,Z2646⟩,⟨⟨Z652,Z3825,Z652,Z652⟩,(R u120 Z1224 120),Z2132,Z2847⟩⟩,⟨⟨⟨Z159,(R u64 Z3220 64),Z159,Z159⟩,⟨Z833,Z4135,Z833,Z833⟩,Z1479,(R u101 Z2317 101)⟩,⟨⟨(R u65 Z421 65),Z3500,(R u65 Z421 65),(R u65 Z421 65)⟩,Z958,Z1727,(R Z2486 u128 128)⟩,⟨⟨Z535,Z3689,Z535,Z535⟩,Z1103,(R u37 Z1910 37),(R u120 Z2680 120)⟩,⟨⟨Z682,Z3880,Z682,Z682⟩,(R u121 Z1268 121),Z2165,(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3319,(R Z188 u67 67),(R Z188 u67 67)⟩,Z876,Z1512,Z2366⟩,⟨⟨Z455,Z3547,Z455,Z455⟩,(R Z996 u28 28),Z1757,Z2544⟩,⟨⟨Z573,Z3733,Z573,Z573⟩,(R u7 Z1141 7),Z2022,(R u101 Z2736 101)⟩,⟨⟨(R u7 Z714 7),(R (R Z3978 u62 62) u126 126),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1319,Z2221,(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3352,(R Z297 u69 69),(R Z297 u69 69)⟩,Z901,(R Z1552 u126 126),(R Z2406 u39 39)⟩,⟨⟨Z480,Z3591,Z480,Z480⟩,Z1020,Z1822,Z2594⟩,⟨⟨Z602,Z3784,Z602,Z602⟩,Z1193,(R u57 Z2067 57),(R u120 Z2795 120)⟩,⟨⟨Z762,Z4016,Z762,Z762⟩,Z1361,(R u60 Z2237 60),Z2999⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z3010 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z771,Z4026,Z771,Z771⟩,(R Z1366 u28 28),(R u60 Z2242 60)⟩,⟨⟨(R u71 Z330 71),Z3386,(R u71 Z330 71),(R u71 Z330 71)⟩,Z906,Z1564,Z2414⟩,⟨⟨Z485,Z3609,Z485,Z485⟩,Z1027,Z1839,Z2618⟩,⟨⟨Z628,Z3803,Z628,Z628⟩,Z1209,(R Z2086 u33 33),Z2819⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 Z3117 57),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z799,Z4067,Z799,Z799⟩,Z1437,Z2276⟩,⟨⟨(R u71 Z369 71),Z3439,(R u71 Z369 71),(R u71 Z369 71)⟩,Z932,Z1649,Z2466⟩,⟨⟨(R Z514 u3 3),Z3658,(R Z514 u3 3),(R Z514 u3 3)⟩,(R Z1075 u69 69),Z1868,(R u60 Z2655 60)⟩,⟨⟨Z664,Z3854,Z664,Z664⟩,Z1235,(R Z2142 u58 58),(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z3258 u128 128),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u65 Z853 65),(R (R Z4145 u62 62) u126 126),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1497 u95 95),Z2330⟩,⟨⟨Z440,Z3512,Z440,Z440⟩,(R Z968 u67 67),(R Z1734 u33 33),(R u57 Z2497 57)⟩,⟨⟨Z546,Z3706,Z546,Z546⟩,Z1122,(R u101 Z1932 101),(R u120 Z2692 120)⟩,⟨⟨Z697,Z3945,Z697,Z697⟩,(R u121 Z1277 121),Z2170,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z264,Z3325,Z264,Z264⟩,Z881,Z1528,(R Z2378 u126 126)⟩,⟨⟨Z460,Z3566,Z460,Z460⟩,Z1001,Z1765,(R Z2567 u58 58)⟩,⟨⟨Z583,Z3753,Z583,Z583⟩,(R u71 Z1158 71),(R u120 Z2049 120),(R u101 Z2746 101)⟩,⟨⟨(R u7 Z725 7),Z3987,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1332,(R u60 Z2226 60),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u57 Z3015 57),Z35,Z35⟩,⟨Z777,Z4038,Z777,Z777⟩,Z1391,Z2253⟩,⟨⟨(R u7 Z339 7),Z3401,(R u7 Z339 7),(R u7 Z339 7)⟩,Z910,Z1571,Z2421⟩,⟨⟨Z489,Z3615,Z489,Z489⟩,(R Z1046 u5 5),Z1844,Z2639⟩,⟨⟨Z637,Z3813,Z637,Z637⟩,(R u120 Z1215 120),(R u121 Z2102 121),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 Z3142 121),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z803,Z4105,Z803,Z803⟩,(R Z1446 u124 124),Z2299⟩,⟨⟨(R u1 Z389 1),Z3458,(R u1 Z389 1),(R u1 Z389 1)⟩,Z945,(R (R Z1656 u95 95) u128 128),Z2474⟩,⟨⟨Z522,Z3665,Z522,Z522⟩,Z1091,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u60 Z2662 60)⟩,⟨⟨Z673,Z3861,Z673,Z673⟩,(R u57 Z1245 57),Z2148,(R u120 Z2898 120)⟩⟩,⟨⟨⟨Z181,(R (R Z3262 u95 95) u128 128),Z181,Z181⟩,⟨Z865,Z4152,Z865,Z865⟩,Z1501,Z2342⟩,⟨⟨Z446,Z3521,Z446,Z446⟩,Z980,Z1750,(R u121 Z2519 121)⟩,⟨⟨Z555,Z3713,Z555,Z555⟩,Z1126,(R u101 Z1936 101),(R u37 Z2712 37)⟩,⟨⟨Z701,Z3954,Z701,Z701⟩,Z1294,Z2195,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z288,Z3331,Z288,Z288⟩,Z887,Z1534,Z2382⟩,⟨⟨Z470,Z3572,Z470,Z470⟩,Z1008,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2586⟩,⟨⟨Z593,Z3763,Z593,Z593⟩,(R u71 Z1171 71),(R u120 Z2053 120),Z2772⟩,⟨⟨(R u71 Z740 71),Z3994,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1338,Z2230,(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R u121 Z3039 121),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z788,Z4044,Z788,Z788⟩,Z1422,Z2260⟩,⟨⟨(R u7 Z343 7),Z3424,(R u7 Z343 7),(R u7 Z343 7)⟩,Z915,(R u64 Z1610 64),(R Z2434 u103 103)⟩,⟨⟨Z494,Z3632,Z494,Z494⟩,Z1054,Z1857,Z2643⟩,⟨⟨(R Z647 u69 69),Z3821,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u120 Z1221 120),Z2117,(R u120 Z2839 120)⟩⟩,⟨⟨⟨Z156,(R u121 Z3150 121),Z156,Z156⟩,⟨Z811,(R (R Z4112 u62 62) u126 126),Z811,Z811⟩,Z1471,(R u101 Z2311 101)⟩,⟨⟨Z410,Z3483,Z410,Z410⟩,Z952,Z1723,Z2483⟩,⟨⟨Z529,Z3672,Z529,Z529⟩,Z1100,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2676⟩,⟨⟨Z678,Z3866,Z678,Z678⟩,(R u57 Z1253 57),Z2158,(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨⟨Z185,(R u64 (R u60 Z3283 60) 64),Z185,Z185⟩,⟨Z871,Z4161,Z871,Z871⟩,Z1506,Z2356⟩,⟨⟨Z452,Z3534,Z452,Z452⟩,(R Z992 u28 28),Z1754,(R u121 Z2532 121)⟩,⟨⟨(R Z570 u28 28),Z3721,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u7 Z1135 7),(R u101 Z1940 101),(R u101 Z2729 101)⟩,⟨⟨Z705,Z3963,Z705,Z705⟩,(R (R Z1314 u28 28) u58 58),Z2218,(R u121 Z2931 121)⟩⟩,⟨⟨⟨Z293,Z3338,Z293,Z293⟩,Z895,Z1543,Z2394⟩,⟨⟨Z477,Z3578,Z477,Z477⟩,Z1017,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2591⟩,⟨⟨Z597,Z3780,Z597,Z597⟩,Z1183,(R u120 Z2057 120),Z2786⟩,⟨⟨(R Z754 u95 95),Z4009,(R Z754 u95 95),(R Z754 u95 95)⟩,Z1353,Z2234,(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R u64 (R u60 Z3058 60) 64),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z795,Z4057,Z795,Z795⟩,Z1428,(R Z2272 u124 124)⟩,⟨⟨(R u71 Z365 71),Z3433,(R u71 Z365 71),(R u71 Z365 71)⟩,Z921,(R Z1627 u28 28),Z2457⟩,⟨⟨Z500,Z3645,Z500,Z500⟩,Z1064,Z1862,Z2647⟩,⟨⟨Z653,Z3830,Z653,Z653⟩,Z1225,Z2135,Z2850⟩⟩,⟨⟨⟨Z160,(R u64 Z3221 64),Z160,Z160⟩,⟨(R u65 Z840 65),(R (R Z4138 u62 62) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1490,(R u101 Z2320 101)⟩,⟨⟨(R u65 Z422 65),Z3501,(R u65 Z422 65),(R u65 Z422 65)⟩,Z961,Z1728,(R Z2487 u128 128)⟩,⟨⟨Z538,Z3690,Z538,Z538⟩,Z1107,(R u37 Z1911 37),Z2683⟩,⟨⟨Z683,Z3881,Z683,Z683⟩,(R u121 Z1270 121),Z2166,(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3321,(R Z189 u67 67),(R Z189 u67 67)⟩,Z877,Z1514,Z2368⟩,⟨⟨Z456,Z3550,Z456,Z456⟩,Z997,Z1758,Z2551⟩,⟨⟨Z577,Z3737,Z577,Z577⟩,(R u7 Z1146 7),Z2024,(R u101 Z2738 101)⟩,⟨⟨(R u7 Z716 7),Z3979,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1325,Z2222,(R u121 Z2935 121)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3353,(R Z298 u69 69),(R Z298 u69 69)⟩,Z902,Z1554,(R Z2408 u39 39)⟩,⟨⟨Z481,Z3593,Z481,Z481⟩,Z1021,Z1827,Z2601⟩,⟨⟨Z605,Z3786,Z605,Z605⟩,Z1194,(R u57 Z2070 57),Z2798⟩,⟨⟨Z764,Z4017,Z764,Z764⟩,(R Z1362 u28 28),Z2238,(R u60 (R u57 Z3000 57) 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z3012 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z773,(R (R Z4032 u62 62) u126 126),Z773,Z773⟩,(R Z1388 u95 95),(R u60 Z2243 60)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3388,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z907,Z1565,Z2415⟩,⟨⟨Z486,Z3610,Z486,Z486⟩,Z1028,Z1841,Z2619⟩,⟨⟨Z631,Z3805,Z631,Z631⟩,Z1210,(R u121 Z2093 121),Z2824⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z3118 57),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z800,Z4071,Z800,Z800⟩,(R Z1442 u124 124),(R u37 Z2278 37)⟩,⟨⟨(R u71 Z370 71),Z3445,(R u71 Z370 71),(R u71 Z370 71)⟩,Z935,(R Z1653 u95 95),Z2468⟩,⟨⟨(R Z515 u3 3),Z3660,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1076,Z1869,(R u60 Z2656 60)⟩,⟨⟨Z665,Z3858,Z665,Z665⟩,(R u57 Z1239 57),(R Z2143 u58 58),(R u120 Z2892 120)⟩⟩,⟨⟨⟨Z178,(R (R Z3259 u95 95) u128 128),Z178,Z178⟩,⟨(R u65 Z856 65),Z4146,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1498,Z2333⟩,⟨⟨Z441,Z3514,Z441,Z441⟩,(R Z969 u67 67),(R Z1735 u33 33),(R u57 Z2499 57)⟩,⟨⟨Z547,Z3707,Z547,Z547⟩,Z1123,(R u101 Z1933 101),(R Z2697 u124 124)⟩,⟨⟨Z698,Z3948,Z698,Z698⟩,(R u121 Z1279 121),Z2191,(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z267,Z3327,Z267,Z267⟩,Z882,Z1529,(R Z2379 u126 126)⟩,⟨⟨Z461,Z3568,Z461,Z461⟩,Z1004,Z1773,Z2574⟩,⟨⟨Z587,Z3755,Z587,Z587⟩,(R u71 Z1161 71),Z2050,Z2748⟩,⟨⟨Z728,Z3990,Z728,Z728⟩,Z1335,Z2227,(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u121 Z3036 121),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z782,Z4041,Z782,Z782⟩,(R Z1392 u95 95),Z2254⟩,⟨⟨(R u7 Z340 7),Z3408,(R u7 Z340 7),(R u7 Z340 7)⟩,Z911,Z1572,Z2424⟩,⟨⟨Z490,Z3616,Z490,Z490⟩,Z1050,Z1846,Z2640⟩,⟨⟨Z638,Z3816,Z638,Z638⟩,(R u120 Z1217 120),(R u121 Z2106 121),(R u120 Z2834 120)⟩⟩,⟨⟨⟨Z87,(R u121 Z3143 121),Z87,Z87⟩,⟨Z804,Z4106,Z804,Z804⟩,Z1468,(R u101 Z2304 101)⟩,⟨⟨(R u1 Z392 1),Z3465,(R u1 Z392 1),(R u1 Z392 1)⟩,Z947,(R (R Z1657 u95 95) u128 128),Z2476⟩,⟨⟨Z523,Z3666,Z523,Z523⟩,Z1094,(R u101 Z1891 101),Z2663⟩,⟨⟨Z675,Z3862,Z675,Z675⟩,(R u57 Z1248 57),Z2150,(R u120 Z2901 120)⟩⟩,⟨⟨⟨Z182,(R Z3263 u95 95),Z182,Z182⟩,⟨Z866,(R (R Z4156 u62 62) u126 126),Z866,Z866⟩,Z1502,Z2344⟩,⟨⟨Z447,Z3524,Z447,Z447⟩,Z982,Z1751,(R u121 Z2523 121)⟩,⟨⟨(R Z567 u28 28),Z3715,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1128,(R u101 Z1937 101),(R u37 Z2714 37)⟩,⟨⟨Z702,Z3955,Z702,Z702⟩,(R (R Z1310 u28 28) u58 58),Z2201,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z289,Z3333,Z289,Z289⟩,Z891,Z1537,Z2383⟩,⟨⟨Z472,Z3574,Z472,Z472⟩,Z1009,Z1799,Z2588⟩,⟨⟨Z594,Z3775,Z594,Z594⟩,(R u71 Z1174 71),(R u120 Z2054 120),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R u71 Z742 71),(R (R Z3997 u62 62) u126 126),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1339,(R u60 Z2231 60),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R u121 Z3040 121),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z790,Z4045,Z790,Z790⟩,Z1423,Z2262⟩,⟨⟨Z360,Z3425,Z360,Z360⟩,Z916,(R u64 Z1615 64),Z2435⟩,⟨⟨Z496,Z3633,Z496,Z496⟩,Z1058,Z1858,Z2644⟩,⟨⟨(R Z649 u69 69),Z3823,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1222,Z2122,(R u120 Z2841 120)⟩⟩,⟨⟨⟨Z157,Z3211,Z157,Z157⟩,⟨(R u1 Z814 1),Z4113,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1472,(R u101 Z2313 101)⟩,⟨⟨(R u65 Z415 65),Z3486,(R u65 Z415 65),(R u65 Z415 65)⟩,Z954,Z1724,(R Z2484 u128 128)⟩,⟨⟨Z531,Z3674,Z531,Z531⟩,Z1101,(R u37 Z1906 37),Z2677⟩,⟨⟨Z679,Z3868,Z679,Z679⟩,(R u57 Z1254 57),Z2161,(R u120 Z2908 120)⟩⟩,⟨⟨⟨Z186,Z3317,Z186,Z186⟩,⟨Z873,(R (R Z4167 u62 62) u126 126),Z873,Z873⟩,Z1508,Z2359⟩,⟨⟨Z453,Z3543,Z453,Z453⟩,(R Z994 u28 28),Z1755,(R Z2537 u97 97)⟩,⟨⟨(R Z571 u28 28),Z3722,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u7 Z1137 7),Z1957,(R u101 Z2732 101)⟩,⟨⟨(R u7 Z710 7),Z3968,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1315,Z2219,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3339,(R Z295 u69 69),(R Z295 u69 69)⟩,Z897,(R Z1550 u126 126),Z2401⟩,⟨⟨Z478,Z3579,Z478,Z478⟩,Z1018,Z1818,Z2592⟩,⟨⟨Z598,Z3782,Z598,Z598⟩,Z1184,(R Z2059 u103 103),(R u120 Z2791 120)⟩,⟨⟨Z758,Z4010,Z758,Z758⟩,Z1355,(R u60 Z2235 60),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R u60 (R (R Z3076 u28 28) u58 58) 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z796,Z4059,Z796,Z796⟩,Z1431,(R Z2273 u124 124)⟩,⟨⟨(R u71 Z366 71),Z3434,(R u71 Z366 71),(R u71 Z366 71)⟩,Z922,Z1643,Z2462⟩,⟨⟨Z503,Z3651,Z503,Z503⟩,Z1067,Z1865,(R u60 Z2649 60)⟩,⟨⟨Z657,Z3833,Z657,Z657⟩,(R u120 Z1226 120),(R Z2138 u58 58),(R Z2858 u103 103)⟩⟩,⟨⟨⟨Z161,Z3231,Z161,Z161⟩,⟨(R u65 Z843 65),Z4139,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1494 u95 95),(R u101 Z2322 101)⟩,⟨⟨(R u65 Z424 65),Z3505,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z964 u67 67),Z1729,Z2488⟩,⟨⟨(R Z540 u67 67),Z3691,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1109,(R u37 Z1912 37),(R u120 Z2685 120)⟩,⟨⟨Z685,Z3883,Z685,Z685⟩,(R u121 Z1271 121),Z2167,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3322,(R Z190 u67 67),(R Z190 u67 67)⟩,Z878,Z1517,Z2370⟩,⟨⟨Z457,Z3551,Z457,Z457⟩,Z998,(R Z1760 u97 97),(R Z2562 u58 58)⟩,⟨⟨Z578,Z3741,Z578,Z578⟩,(R u7 Z1148 7),Z2029,(R u101 Z2740 101)⟩,⟨⟨(R u7 Z719 7),Z3981,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1327,Z2223,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3382,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z903,Z1555,Z2409⟩,⟨⟨Z482,Z3596,Z482,Z482⟩,Z1022,Z1828,Z2604⟩,⟨⟨Z609,Z3789,Z609,Z609⟩,Z1196,(R u57 Z2074 57),(R Z2804 u126 126)⟩,⟨⟨Z765,Z4018,Z765,Z765⟩,(R Z1363 u28 28),(R u60 Z2239 60),(R u60 (R u57 Z3001 57) 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
