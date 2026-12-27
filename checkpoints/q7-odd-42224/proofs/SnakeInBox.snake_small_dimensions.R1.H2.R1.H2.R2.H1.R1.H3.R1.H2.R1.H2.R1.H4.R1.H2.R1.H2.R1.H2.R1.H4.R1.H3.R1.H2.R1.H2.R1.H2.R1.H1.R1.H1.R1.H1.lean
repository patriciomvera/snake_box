import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2468359 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 57349) (lf 57349)) (lf 125906229436549) (lf 1044949476249747592) (lf 1117020816129196200)) (node (node (lf 112711552966797) (lf 1695751) (lf 112711552966797) (lf 112711552966797)) (lf 1433647) (lf 46734814781461) (lf 1007735)) (node (node (lf 118209782210711) (lf 138549740404776) (lf 118209782210711) (lf 118209782210711)) (lf 991285) (lf 51133398294557) (lf 141304224653533)) (node (node (lf 14966841503) (lf 15301640259) (lf 14966841503) (lf 14966841503)) (lf 499745) (lf 15504023779) (lf 3326251))) (node (node (node (lf 872488965) (lf 3441009) (lf 872488965) (lf 872488965)) (lf 127005875364007) (lf 7315529805) (lf 8389501035)) (node (node (lf 5435957261) (lf 85772107743256) (lf 5435957261) (lf 5435957261)) (lf 1450033) (lf 48934106488855) (lf 8121131109)) (node (node (lf 10738671752) (lf 102266661453876) (lf 10738671752) (lf 10738671752)) (lf 1126004372998013082) (lf 139103053766813) (lf 141304224751841)) (node (node (lf 88521223381137) (lf 14227767375) (lf 88521223381137) (lf 88521223381137)) (lf 55530236715013) (lf 128108474179749) (lf 3522875))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (lf 1044931881915941000) (lf 647239) (lf 130307497500845)) (node (node (lf 7674638256168252833928) (lf 136349643374616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959857203) (lf 48934106603545) (lf 7986798647)) (node (node (lf 51129237069845) (lf 109963377180726) (lf 51129237069845) (lf 51129237069845)) (lf 103916399665309) (lf 6510338135) (lf 3547567)) (node (node (lf 15235080355) (lf 125358553464916) (lf 15235080355) (lf 15235080355)) (lf 8412670170696942895236) (lf 1071984270166999238) (lf 3424585))) (node (node (node (lf 92919001325701) (lf 10200743943) (lf 92919001325701) (lf 92919001325701)) (lf 1417261) (lf 123709085524113) (lf 131407076245678)) (node (node (lf 29139004465157) (lf 138548935098396) (lf 29139004465157) (lf 29139004465157)) (lf 1499191) (lf 66526426767385) (lf 8255135803)) (node (node (lf 2214846487) (lf 117660227125306) (lf 2214846487) (lf 2214846487)) (lf 516151) (lf 12986944728738600452128) (lf 3195163)) (node (node (lf 88255274378863047984037892) (lf 136354877866086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 57729796874311) (lf 7047258185) (lf 3539285)))) (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (lf 56628003282983) (lf 1679555) (lf 7449960547)) (node (node (lf 385041) (lf 14362001415) (lf 385041) (lf 385041)) (lf 7449468971) (lf 102762974708232082422267924) (lf 1007715)) (node (node (lf 1253401) (lf 11543273516) (lf 1253401) (lf 1253401)) (lf 991257) (lf 53332555767837) (lf 1153060609606910140)) (node (node (lf 6509830175) (lf 16643981379) (lf 6509830175) (lf 6509830175)) (lf 581699) (lf 15504007331) (lf 3522861))) (node (node (node (lf 4630618117) (lf 3539313) (lf 4630618117) (lf 4630618117)) (lf 1384489) (lf 7315628109) (lf 7315693645)) (node (node (lf 5436088337) (lf 100065759117336) (lf 5436088337) (lf 5436088337)) (lf 3288703017) (lf 103367511432038939215052822) (lf 8389566549)) (node (node (lf 50031738724379) (lf 12080242740) (lf 50031738724379) (lf 50031738724379)) (lf 4094124061) (lf 123709890863261) (lf 3187075)) (node (node (lf 1008894837821472912) (lf 15033172047) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 97926681079912863791333380) (lf 1062975421309026468) (lf 3440961))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (lf 58826892337187) (lf 1695943) (lf 1135037413930401964)) (node (node (lf 3422724115) (lf 98966515908636) (lf 3422724115) (lf 3422724115)) (lf 1482805) (lf 66526426882121) (lf 17181909224)) (node (node (lf 85837127663781805736280084) (lf 117659958689846) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 139100906021021) (lf 123710025195735) (lf 3178765)) (node (node (lf 55528088969251) (lf 123159664394326) (lf 55528088969251) (lf 55528088969251)) (lf 98530627489893313900199942) (lf 1071983720075411622) (lf 3195211))) (node (node (node (lf 110511187435657) (lf 11275395112) (lf 110511187435657) (lf 110511187435657)) (lf 90673421238059478307651620) (lf 6107603027) (lf 7449944145)) (node (node (lf 83417800140907063963435012) (lf 102265856147496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 105015642742935) (lf 104576584825608357357961242) (lf 16846250171)) (node (node (lf 6375596059) (lf 136351925076026) (lf 6375596059) (lf 6375596059)) (lf 4228341807) (lf 141302345490593) (lf 3522845)) (node (lf 99517413499043) (lf 99135754491495030974873608) (lf 8121032777) (lf 3490135)))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (lf 88858040197222780681601030) (lf 1925327) (lf 15906726115)) (node (node (lf 1433745) (lf 15301640199) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 120960574963908) (lf 811059)) (node (node (lf 1677893641) (lf 116559775957036) (lf 1677893641) (lf 1677893641)) (lf 94905178124558541550665754) (lf 51132995575837) (lf 8255299679)) (node (node (lf 53328528777233) (lf 13893173320) (lf 53328528777233) (lf 53328528777233)) (lf 1630403) (lf 107598678076773038304280612) (lf 3359031))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 128104447402149) (lf 15906480325) (lf 7315497005)) (node (node (lf 10805715085) (lf 109961363914776) (lf 10805715085) (lf 10805715085)) (lf 3288670225) (lf 122060220809414) (lf 7852433461)) (node (node (lf 102815008792731) (lf 123157382692916) (lf 102815008792731) (lf 102815008792731)) (lf 4094074925) (lf 139103053717661) (lf 3260675)) (node (node (lf 3422855203) (lf 15435874383) (lf 3422855203) (lf 3422855203)) (lf 117111478853765) (lf 108203214782563847118798918) (lf 3547567))) (node (node (node (lf 40133315338245) (lf 3539325) (lf 40133315338245) (lf 40133315338245)) (lf 10994736881380318601250) (lf 5436448841) (lf 909415)) (node (node (lf 115459056910483) (lf 109961632350236) (lf 115459056910483) (lf 115459056910483)) (lf 3557072917) (lf 66526963769429) (lf 1024123)) (node (node (lf 121508719763613) (lf 136351656640566) (lf 121508719763613) (lf 121508719763613)) (lf 139100905906333) (lf 1843297) (lf 3244303)) (node (node (lf 55528357437477) (lf 138552827412566) (lf 55528357437477) (lf 55528357437477)) (lf 7896134315035445444742) (lf 57731273498697) (lf 3342667))) (node (node (node (lf 24740957921293) (lf 12080701492) (lf 24740957921293) (lf 24740957921293)) (lf 130304812916909) (lf 14430150867) (lf 1657385143260479536)) (node (node (lf 84023517438318590189256710) (lf 11274936360) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12282282134) (lf 14967070931) (lf 14020088513050675347548)) (node (node (lf 10805829783) (lf 1695811) (lf 10805829783) (lf 10805829783)) (lf 105015911309487) (lf 1013431976714698912) (lf 3309861)) (node (lf 95119098552453) (lf 128106595147973) (lf 136904835915977) (lf 3277149)))) (node (node (node (node (lf 1597587) (lf 3539303) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 1053962173398220994) (lf 16040943787)) (node (node (lf 1695919) (lf 16643981319) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 14765695172) (lf 2056403)) (node (node (lf 87971199107208) (lf 126455380754476) (lf 87971199107208) (lf 87971199107208)) (lf 855787295844155546) (lf 123709890978005) (lf 1720442135784570942)) (node (node (lf 6509830161) (lf 125357748158536) (lf 6509830161) (lf 6509830161)) (lf 46734412161093) (lf 107598678076773038304034852) (lf 3326265))) (node (node (node (lf 882795696314450053) (lf 3449251) (lf 882795696314450053) (lf 882795696314450053)) (lf 1044931881915957412) (lf 15906480269) (lf 130307900350637)) (node (node (lf 14026940553) (lf 117657945423896) (lf 14026940553) (lf 14026940553)) (lf 97318524526761) (lf 999917328870719638) (lf 974951)) (node (node (lf 981871590655615122) (lf 138550545711156) (lf 981871590655615122) (lf 981871590655615122)) (lf 8389107757) (lf 9298154428528259072156) (lf 3350935)) (node (node (lf 11208532131) (lf 16912449615) (lf 11208532131) (lf 11208532131)) (lf 125908377182341) (lf 108203214782563297027211302) (lf 3227975))) (node (node (node (lf 79791760533807327459983364) (lf 3441023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167038635) (lf 5436416017) (lf 7449927727)) (node (node (lf 46732801122323) (lf 123155772080156) (lf 46732801122323) (lf 46732801122323)) (lf 1540277) (lf 66526426865689) (lf 1007723)) (node (node (lf 8117414157133615939724) (lf 109963645616186) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1135011022027194524) (lf 53332690018337) (lf 3277077)) (node (node (lf 55528894341157) (lf 138553498501216) (lf 55528894341157) (lf 55528894341157)) (lf 44535120453701) (lf 7047274537) (lf 3391829))) (node (node (node (lf 9887797121270329483268) (lf 12483354682) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707655931444491223180) (lf 14430134419) (lf 1007733)) (node (node (lf 100615985504407) (lf 123156577386536) (lf 100615985504407) (lf 100615985504407)) (lf 991287) (lf 53332555817045) (lf 114852565098911132447113276)) (node (node (lf 12819095707) (lf 14362001475) (lf 12819095707) (lf 12819095707)) (lf 516157) (lf 7181475939) (lf 3260711)) (node (lf 125905424130181) (lf 1044949476249747652) (lf 136904835899561) (lf 3440993))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 155653) (lf 155653)) (lf 8412490009117514285188) (lf 1044949476249731208) (lf 1117020815994978472)) (node (node (lf 918828891648401540) (lf 1695879) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719403) (lf 102762974726248130400632900) (lf 974947)) (node (node (lf 6715326495144419672198) (lf 98967589650476) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 8120606761) (lf 68725718605853) (lf 141304224653501)) (node (node (lf 1318945) (lf 15302418532) (lf 1318945) (lf 1318945)) (lf 401441) (lf 15772459235) (lf 3375405))) (node (node (node (lf 1409359877) (lf 3457393) (lf 1409359877) (lf 1409359877)) (lf 8486285992611741450374) (lf 5436448781) (lf 7315742765)) (node (node (lf 2214731785) (lf 92369177608216) (lf 2214731785) (lf 2214731785)) (lf 401455) (lf 103367511432038939215151174) (lf 8121131093)) (node (node (lf 1269787) (lf 12080144436) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 123709890928845) (lf 17249042680)) (node (node (lf 123705863938201) (lf 14228774996) (lf 123705863938201) (lf 123705863938201)) (lf 55531042086981) (lf 1062977070778040516) (lf 3350935))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (lf 1400875) (lf 778319) (lf 139104127393965)) (node (node (lf 1204243) (lf 138548666662936) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 53332287348809) (lf 2039929)) (node (node (lf 18143888187405) (lf 12214460470) (lf 18143888187405) (lf 18143888187405)) (lf 139100906021045) (lf 6510338079) (lf 3383707)) (node (node (lf 15235113123) (lf 126458065109076) (lf 15235113123) (lf 15235113123)) (lf 8412670172895966150788) (lf 1071984270166999206) (lf 3457353))) (node (node (node (lf 110511187370117) (lf 10201653272) (lf 110511187370117) (lf 110511187370117)) (lf 59926403964965) (lf 1008921229322190992) (lf 1076488969238724782)) (node (node (lf 46731190509573) (lf 94569274638376) (lf 46731190509573) (lf 46731190509573)) (lf 3691405351) (lf 6376104027) (lf 16980599019)) (node (node (lf 4228128799) (lf 123157785346106) (lf 4228128799) (lf 4228128799)) (lf 516143) (lf 12986944728738332016672) (lf 3277083)) (node (node (lf 95119098552483) (lf 138553901154406) (lf 95119098552483) (lf 95119098552483)) (lf 48933703852101) (lf 7047258153) (lf 3359063)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540153895) (lf 1794253) (lf 7449960491)) (node (node (lf 647185) (lf 14362402902) (lf 647185) (lf 647185)) (lf 7449600047) (lf 102762974726246480931749908) (lf 1007699)) (node (node (lf 1677910037) (lf 13087637548) (lf 1677910037) (lf 1677910037)) (lf 11511308763640348606488) (lf 53332555702301) (lf 1153060609606779068)) (node (node (lf 2214830105) (lf 16644595832) (lf 2214830105) (lf 2214830105)) (lf 680003) (lf 15772442787) (lf 3522863))) (node (node (node (lf 2483200005) (lf 3359091) (lf 2483200005) (lf 2483200005)) (lf 2751782949) (lf 14027432133) (lf 7315693613)) (node (node (lf 5436219409) (lf 102264782405656) (lf 5436219409) (lf 5436219409)) (lf 3288702993) (lf 103367511432038389123694614) (lf 8389566517)) (node (node (lf 10404368998033204142098) (lf 13893009460) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8389107771) (lf 139103322218653) (lf 3195139)) (node (node (lf 1335331) (lf 15034081376) (lf 1335331) (lf 1335331)) (lf 117111747322053) (lf 1062977070777794724) (lf 3473729))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (lf 58827831877675) (lf 1827023) (lf 1135037413527748780)) (node (node (lf 5570256915) (lf 100066027552796) (lf 5570256915) (lf 5570256915)) (lf 3557187621) (lf 48934106505241) (lf 2097401)) (node (node (lf 85837127663781805736230924) (lf 123157516910646) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 103915996946589) (lf 123710025162911) (lf 3195149)) (node (node (lf 55528357404707) (lf 125358687682646) (lf 55528357404707) (lf 55528357404707)) (lf 98531217785703672605851654) (lf 1908841) (lf 3244363))) (node (node (node (lf 110512261243017) (lf 11543085063) (lf 110512261243017) (lf 110512261243017)) (lf 90673421238059478307602444) (lf 5704933395) (lf 7449747505)) (node (node (lf 1237015) (lf 11274838056) (lf 1237015) (lf 1237015)) (lf 104465886920854) (lf 14967087323) (lf 16846119099)) (node (node (lf 4228112407) (lf 138550948364346) (lf 4228112407) (lf 4228112407)) (lf 4228341791) (lf 141302345474209) (lf 3490079)) (node (lf 125905692565667) (lf 99135754527523827993837576) (lf 7047028777) (lf 3539287)))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (lf 100616656707747) (lf 1794243) (lf 16846266603)) (node (node (lf 1302663) (lf 15301927012) (lf 1302663) (lf 1302663)) (lf 16040468655) (lf 14765695186) (lf 679987)) (node (node (lf 2214797321) (lf 117659287601196) (lf 2214797321) (lf 2214797321)) (lf 105016045559979) (lf 68725718556701) (lf 7986864191)) (node (node (lf 6509830173) (lf 116561655005256) (lf 6509830173) (lf 6509830173)) (lf 1728707) (lf 107598382910851810972958756) (lf 3211577))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (lf 128104447402121) (lf 13758931085) (lf 68726792429613)) (node (node (lf 11879456909) (lf 10201194520) (lf 11879456909) (lf 11879456909)) (lf 401449) (lf 122060220809366) (lf 991351)) (node (node (lf 102814874558611) (lf 125356405981236) (lf 102814874558611) (lf 102814874558611)) (lf 4094074909) (lf 139103053652125) (lf 3285391)) (node (node (lf 2886000675) (lf 15436734566) (lf 2886000675) (lf 2886000675)) (lf 125907571875973) (lf 108203214782563847118798886) (lf 3178821))) (node (node (node (lf 40133852274697) (lf 3359103) (lf 40133852274697) (lf 40133852274697)) (lf 96218878664867) (lf 6510223437) (lf 7449927727)) (node (node (lf 46730922074131) (lf 13892812828) (lf 46730922074131) (lf 46730922074131)) (lf 7852171285) (lf 53332287332377) (lf 8389615723)) (node (node (lf 846764701413228684) (lf 138550679928886) (lf 846764701413228684) (lf 846764701413228684)) (lf 851282596235411612) (lf 53332690051153) (lf 3260687)) (node (node (lf 55528894308389) (lf 125359358771296) (lf 55528894308389) (lf 55528894308389)) (lf 8486430125394151096454) (lf 57731273498665) (lf 3178833))) (node (node (node (lf 24740957888517) (lf 12214255623) (lf 24740957888517) (lf 24740957888517)) (lf 130303739076749) (lf 14698586323) (lf 1657385142991847472)) (node (node (lf 87421443301523) (lf 13892911144) (lf 87421443301523) (lf 87421443301523)) (lf 450613) (lf 16846151899) (lf 14020088513050675347516)) (node (node (lf 12819112095) (lf 1695939) (lf 12819112095) (lf 12819112095)) (lf 105015911309471) (lf 1153045214564843680) (lf 3326245)) (node (lf 125905692598437) (lf 110514274869385) (lf 136904835915945) (lf 3318163)))) (node (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (lf 127005875314855) (lf 1679437) (lf 9224444023324234498218)) (node (node (lf 927837191354318982) (lf 16644104312) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 1761367) (lf 1859795)) (node (node (lf 10738671766) (lf 136350985551916) (lf 10738671766) (lf 10738671766)) (lf 1126004373065261226) (lf 123709890977949) (lf 1720442135784439870)) (node (node (lf 87046200935750735069642768) (lf 126457259802696) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 55530505183301) (lf 128108474425541) (lf 3359035))) (node (node (node (lf 73735) (lf 3473785) (lf 73735) (lf 73735)) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 139104127639725)) (node (node (lf 11879587985) (lf 123155503644696) (lf 11879587985) (lf 11879587985)) (lf 97318390276241) (lf 53332287348821) (lf 974935)) (node (node (lf 981886983952621714) (lf 102266795671606) (lf 981886983952621714) (lf 981886983952621714)) (lf 8389107741) (lf 1826911) (lf 3416479)) (node (node (lf 11476967587) (lf 16913129596) (lf 11476967587) (lf 11476967587)) (lf 8412670172896167502018) (lf 128108608643271) (lf 3260743))) (node (node (node (lf 79791760605864921497911300) (lf 3473791) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102816082649251) (lf 6510223377) (lf 131407411994799)) (node (node (lf 29139004497941) (lf 125354795368476) (lf 29139004497941) (lf 29139004497941)) (lf 1482916) (lf 66526963769417) (lf 1007707)) (node (node (lf 990895282651873420) (lf 12482895930) (lf 990895282651873420) (lf 990895282651873420)) (lf 1564735) (lf 53332287299617) (lf 3211543)) (node (node (lf 55528357404677) (lf 126459138850916) (lf 55528357404677) (lf 55528357404677)) (lf 57729259987013) (lf 66527500755017) (lf 3424597))) (node (node (node (lf 86321394720901) (lf 1597575) (lf 86321394720901) (lf 86321394720901)) (lf 8707709976289488486540) (lf 14698569875) (lf 958563)) (node (node (lf 118208171548823) (lf 125355600674856) (lf 118208171548823) (lf 118208171548823)) (lf 8120623129) (lf 68725987057755) (lf 14020088509751603462204)) (node (node (lf 14966579355) (lf 14362894422) (lf 14966579355) (lf 14966579355)) (lf 516145) (lf 6778806307) (lf 3326247)) (node (lf 99517413499013) (lf 936859236700815496) (lf 128108474212521) (lf 3473761))))) (node (node (node (node (node (lf 286725) (lf 3391845) (lf 286725) (lf 286725)) (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 7449976939)) (node (node (lf 918828892453732493) (lf 14227767303) (lf 918828892453732493) (lf 918828892453732493)) (lf 7449485359) (lf 102762089264516544363790356) (lf 974931)) (node (node (lf 7895918115861830975622) (lf 100067101294636) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 335897) (lf 53332555767885) (lf 141304224522429)) (node (node (lf 2214846493) (lf 15435874371) (lf 2214846493) (lf 2214846493)) (lf 1441185969645944864) (lf 15369789603) (lf 3391789))) (node (node (node (lf 2483101701) (lf 3482023) (lf 2483101701) (lf 2483101701)) (lf 8486322024707362447494) (lf 6241755205) (lf 59930565189677)) (node (node (lf 3288473609) (lf 94568200896536) (lf 3288473609) (lf 3288473609)) (lf 3288703017) (lf 103367511432038939215151126) (lf 8121131061)) (node (node (lf 32437673631771) (lf 13087703092) (lf 32437673631771) (lf 32437673631771)) (lf 4094124085) (lf 139103322218709) (lf 17249042656)) (node (node (lf 123705863905425) (lf 14362001487) (lf 123705863905425) (lf 123705863905425)) (lf 55531042021381) (lf 1062977070778040484) (lf 3375425))) (node (node (node (lf 1237127) (lf 3375485) (lf 1237127) (lf 1237127)) (lf 32438747504683) (lf 909391) (lf 1135037413930598572)) (node (node (lf 1543675923) (lf 92369446043676) (lf 1543675923) (lf 1543675923)) (lf 3959840803) (lf 66526963769431) (lf 13872496543863466164312)) (node (node (lf 51129505521685) (lf 13893025846) (lf 51129505521685) (lf 51129505521685)) (lf 103916399599773) (lf 6376087639) (lf 3178761)) (node (node (lf 1017906985415508131) (lf 136353669906516) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 1630279) (lf 1044962122311188646) (lf 3490121))) (node (node (node (lf 110512261111941) (lf 10470088732) (lf 110512261111941) (lf 110512261111941)) (lf 59926672416805) (lf 1728595) (lf 7449976913)) (node (node (lf 46732801187861) (lf 98967321215016) (lf 46732801187861) (lf 46732801187861)) (lf 3691307031) (lf 6241869851) (lf 16980599003)) (node (node (lf 6375612447) (lf 125356808634426) (lf 6375612447) (lf 6375612447)) (lf 516127) (lf 12986944727638820388896) (lf 3375389)) (node (node (lf 99517145063587) (lf 138555109113976) (lf 99517145063587) (lf 99517145063587)) (lf 44535120437257) (lf 66527500738633) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (lf 56628540137507) (lf 1925325) (lf 7181459499)) (node (node (lf 9961593105864873607174) (lf 15033171975) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 91277957943850287122169894) (lf 102762974726248130400518164) (lf 1007667)) (node (node (lf 2214797335) (lf 109962706092076) (lf 2214797335) (lf 2214797335)) (lf 1531963) (lf 68725987057693) (lf 1139548160517701820)) (node (node (lf 53328528777241) (lf 16912449603) (lf 53328528777241) (lf 53328528777241)) (lf 811075) (lf 1876069) (lf 3375413))) (node (node (node (lf 4630814725) (lf 3391859) (lf 4630814725) (lf 4630814725)) (lf 89464347790445215167578120) (lf 15906513101) (lf 8389501005)) (node (node (lf 82209907429036952849055752) (lf 10201096216) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 401453) (lf 118211661586583) (lf 7852564565)) (node (node (lf 10404369013426501148690) (lf 116560312827956) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 33539064438813) (lf 139103053717709) (lf 3227907)) (node (node (lf 2617548835) (lf 15301640271) (lf 2617548835) (lf 2617548835)) (lf 112713432342661) (lf 1892455) (lf 3506497))) (node (node (node (lf 13745036271621) (lf 3473789) (lf 13745036271621) (lf 13745036271621)) (lf 58827831861283) (lf 1958095) (lf 1957999)) (node (node (lf 10403111059) (lf 102265050841116) (lf 10403111059) (lf 10403111059)) (lf 3557187605) (lf 66526426882073) (lf 2040040)) (node (node (lf 121506840682651) (lf 125356540198966) (lf 121506840682651) (lf 121506840682651)) (lf 139100905971885) (lf 1008928926708908190) (lf 3162383)) (node (node (lf 55528894275619) (lf 126458199326806) (lf 55528894275619) (lf 55528894275619)) (lf 98531217821735768159698950) (lf 7047274597) (lf 3260747))) (node (node (node (lf 7379454313395251101828) (lf 11543830572) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 130303739125901) (lf 6107619411) (lf 7315529777)) (node (node (lf 47830836371475) (lf 13087604776) (lf 47830836371475) (lf 47830836371475)) (lf 12752183462) (lf 16846135515) (lf 1135045110511911098)) (node (node (lf 86441664369572614550798358) (lf 13422362691) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228309039) (lf 141302345375905) (lf 3178785)) (node (lf 125906229436579) (lf 99135754527527676485877768) (lf 136904835916005) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (lf 127004935774371) (lf 1925315) (lf 15906726059)) (node (node (lf 1433759) (lf 15435874311) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 14295908548) (lf 111830139851395718072385586)) (node (node (lf 84628054144109948558278664) (lf 123156845821996) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 105015911211163) (lf 105181121531399715726917660) (lf 7449862207)) (node (node (lf 2214797329) (lf 117661166649416) (lf 2214797329) (lf 2214797329)) (lf 1859779) (lf 107598678058756990325784612) (lf 3277113))) (node (node (node (lf 13221601413) (lf 3408249) (lf 13221601413) (lf 13221601413)) (lf 128104447385737) (lf 15906611405) (lf 59930162339885)) (node (node (lf 10805715081) (lf 13892780056) (lf 10805715081) (lf 10805715081)) (lf 3288670225) (lf 118211594469526) (lf 8121147495)) (node (node (lf 120409073885339) (lf 126455917625396) (lf 120409073885339) (lf 120409073885339)) (lf 8389107765) (lf 9298167940976811344076) (lf 3293443)) (node (node (lf 3422871587) (lf 16643981391) (lf 3422871587) (lf 3422871587)) (lf 125908377247941) (lf 108203214755541699262988326) (lf 3227973))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 40134926016521) (lf 40134926016521)) (lf 102816082665643) (lf 6510223433) (lf 909359)) (node (node (lf 29139004465171) (lf 116558702215196) (lf 29139004465171) (lf 29139004465171)) (lf 93091568025196665124454420) (lf 66526426865737) (lf 8389615707)) (node (node (lf 990879889489084556) (lf 12482797626) (lf 990879889489084556) (lf 990879889489084556)) (lf 1135011022429913260) (lf 53332690051105) (lf 3326223)) (node (node (lf 55528088969221) (lf 126458870415456) (lf 55528088969221) (lf 55528088969221)) (lf 8486466157489704943750) (lf 8121032807) (lf 3244369))) (node (node (node (lf 42334217805837) (lf 12214919222) (lf 42334217805837) (lf 42334217805837)) (lf 6936768500368374268044) (lf 14295916691) (lf 1657384043480219696)) (node (node (lf 100615582834835) (lf 116559507521576) (lf 100615582834835) (lf 100615582834835)) (lf 450601) (lf 14967070875) (lf 14020088513050675216444)) (node (node (lf 14966595743) (lf 14227767363) (lf 14966595743) (lf 14966595743)) (lf 105015844126878) (lf 1859683) (lf 3211559)) (node (lf 99517145063557) (lf 128106595147913) (lf 128108608430249) (lf 3375457)))) (node (node (node (node (lf 873787397950718084) (lf 3375473) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059360931) (lf 5436448837) (lf 1941613)) (node (node (lf 1187857) (lf 16912449543) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 48934106587207) (lf 16779067602)) (node (node (lf 10268885128) (lf 138550008840236) (lf 10268885128) (lf 10268885128)) (lf 1126004373065261210) (lf 139103053766869) (lf 1720442135247568958)) (node (node (lf 88521357631641) (lf 136352864600136) (lf 88521357631641) (lf 88521357631641)) (lf 55531042054213) (lf 130307766132933) (lf 3391803))) (node (node (node (lf 188423) (lf 3506553) (lf 188423) (lf 188423)) (lf 1044928033423917192) (lf 1695823) (lf 139104127590605)) (node (node (lf 14027071633) (lf 125354526933016) (lf 14027071633) (lf 14027071633)) (lf 97318457409680) (lf 48934106603593) (lf 974903)) (node (node (lf 1286173) (lf 12214362166) (lf 1286173) (lf 1286173)) (lf 68723570745373) (lf 53332690034775) (lf 3449251)) (node (node (lf 15235063971) (lf 117661971955796) (lf 15235063971) (lf 15235063971)) (lf 7822338331541218279556) (lf 128108608643239) (lf 3342663))) (node (node (node (lf 84122371432581) (lf 3506559) (lf 84122371432581) (lf 84122371432581)) (lf 129205167022243) (lf 101553310987325458780586000) (lf 131407344877774)) (node (node (lf 46731190542357) (lf 126454307012636) (lf 46731190542357) (lf 46731190542357)) (lf 12617949348) (lf 53332287234073) (lf 1007675)) (node (node (lf 990895282853224588) (lf 13893058618) (lf 990895282853224588) (lf 990895282853224588)) (lf 4228341815) (lf 12986944728738600517712) (lf 3277079)) (node (node (lf 55528894275589) (lf 136354743648356) (lf 55528894275589) (lf 55528894275589)) (lf 40136939708425) (lf 57731273269289) (lf 3473749))) (node (node (node (lf 95118293082253) (lf 13422362631) (lf 95118293082253) (lf 95118293082253)) (lf 8707709974640019669132) (lf 8043744303020015894674) (lf 958547)) (node (node (lf 118209782161559) (lf 126455112319016) (lf 118209782161559) (lf 118209782161559)) (lf 434217) (lf 53332555816989) (lf 141304224768221)) (node (node (lf 12819095703) (lf 15033172035) (lf 12819095703) (lf 12819095703)) (lf 516129) (lf 7181492323) (lf 3522857)) (node (lf 125906229502117) (lf 8560226109437932765320) (lf 136904835670185) (lf 3490145))))) (node (node (node (node (node (lf 548869) (lf 3424613) (lf 548869) (lf 548869)) (lf 1368103) (lf 1695949) (lf 7315742763)) (node (node (lf 253969) (lf 14228185172) (lf 253969) (lf 253969)) (lf 3154468903) (lf 102762974726248130400632852) (lf 974899)) (node (node (lf 7896026205551422750854) (lf 102266124582956) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 991273) (lf 68725987057749) (lf 1153060609606910172)) (node (node (lf 2214846489) (lf 15436636262) (lf 2214846489) (lf 2214846489)) (lf 565315) (lf 15772475619) (lf 3457325))) (node (node (node (lf 4630585349) (lf 3506545) (lf 4630585349) (lf 4630585349)) (lf 8486322024707295297670) (lf 5167947789) (lf 8389501029)) (node (node (lf 5435957257) (lf 98966247473176) (lf 5435957257) (lf 5435957257)) (lf 26941055115281) (lf 103367511405016791359471638) (lf 8389566565)) (node (node (lf 32437539397651) (lf 109963242962996) (lf 32437539397651) (lf 32437539397651)) (lf 4094124077) (lf 123709890928797) (lf 17249009888)) (node (node (lf 1008894837821505680) (lf 14362992726) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 97926090784102505085681668) (lf 1044961022799544484) (lf 3408193))) (node (node (node (lf 1368199) (lf 3391869) (lf 1368199) (lf 1368199)) (lf 32438613270563) (lf 1712335) (lf 1067481769849749676)) (node (node (lf 1812111379) (lf 94568469331996) (lf 1812111379) (lf 1812111379)) (lf 3959840787) (lf 53332287348761) (lf 17181909224)) (node (node (lf 85835946946058649289785356) (lf 116560447045686) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 139100906021037) (lf 6376054815) (lf 3227913)) (node (node (lf 1351717) (lf 138552693194836) (lf 1351717) (lf 1351717)) (lf 56630687899719) (lf 1071984270166769830) (lf 3162443))) (node (node (node (lf 92919001391241) (lf 11274616839) (lf 92919001391241) (lf 92919001391241)) (lf 90671650296583557193433100) (lf 5839167571) (lf 7449976881)) (node (node (lf 46732801122309) (lf 100066832859176) (lf 46732801122309) (lf 46732801122309)) (lf 93696104730988573316399126) (lf 6107586587) (lf 16980598971)) (node (node (lf 4228112411) (lf 126456320278586) (lf 4228112411) (lf 4228112411)) (lf 4228341815) (lf 141302345490653) (lf 3391773)) (node (lf 125905424130211) (lf 99135754527527676485877828) (lf 57731139051561) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (lf 56628540203047) (lf 1794255) (lf 16040960235)) (node (node (lf 1302673) (lf 15033491552) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 121510330785989) (lf 811091)) (node (node (lf 2214797333) (lf 13892943916) (lf 2214797333) (lf 2214797333)) (lf 94905178124558541550665770) (lf 68725718556749) (lf 1153060608667254972)) (node (node (lf 2214830097) (lf 16913031292) (lf 2214830097) (lf 2214830097)) (lf 1614019) (lf 107598678076773038304280644) (lf 3522869))) (node (node (node (lf 9463472261) (lf 3424627) (lf 9463472261) (lf 9463472261)) (lf 92919941079177) (lf 14832738501) (lf 8389500973)) (node (node (lf 9731940489) (lf 13087473688) (lf 9731940489) (lf 9731940489)) (lf 3288702993) (lf 122609976533143) (lf 7852564533)) (node (node (lf 87421711769747) (lf 117659824472116) (lf 87421711769747) (lf 87421711769747)) (lf 68723570860061) (lf 121510330736797) (lf 3252619)) (node (node (lf 2885984291) (lf 15302516836) (lf 2885984291) (lf 2885984291)) (lf 125908377215173) (lf 61029942616135) (lf 3522881))) (node (node (node (lf 22541129293829) (lf 3506557) (lf 22541129293829) (lf 22541129293829)) (lf 10994736874783114616866) (lf 1712209) (lf 909419)) (node (node (lf 14161207443) (lf 13087506460) (lf 14161207443) (lf 14161207443)) (lf 4094074901) (lf 53332287332425) (lf 17181909224)) (node (node (lf 121506572230797) (lf 126456051843126) (lf 121506572230797) (lf 121506572230797)) (lf 139100905971869) (lf 1004422578034032798) (lf 3211535)) (node (node (lf 29140078370853) (lf 136353804124246) (lf 29140078370853) (lf 29140078370853)) (lf 127008023060679) (lf 66527500755045) (lf 3293515))) (node (node (node (lf 1155085) (lf 12080021511) (lf 1155085) (lf 1155085)) (lf 130304007577765) (lf 5839151123) (lf 1657385143260479568)) (node (node (lf 84022336846697872777953286) (lf 109962437656616) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12752183446) (lf 14832853147) (lf 2072701)) (node (node (lf 10805829787) (lf 13423370312) (lf 10805829787) (lf 10805829787)) (lf 4228309023) (lf 1153045214564942032) (lf 3211553)) (node (lf 99517413531813) (lf 99135754527527676485861384) (lf 128108608659625) (lf 3195229)))) (node (node (node (node (lf 1335443) (lf 3506535) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 1925339) (lf 16846282987)) (node (node (lf 1695903) (lf 15436144742) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 120960574963908) (lf 2056419)) (node (node (lf 87971199107208) (lf 125355869110316) (lf 87971199107208) (lf 87971199107208)) (lf 138001528610971) (lf 105181121517887267174711324) (lf 1720442135784570974)) (node (node (lf 6509830169) (lf 123158724870216) (lf 6509830169) (lf 6509830169)) (lf 1613893) (lf 107598678076771388835266596) (lf 3309881))) (node (node (node (lf 13221798021) (lf 3424633) (lf 13221798021) (lf 13221798021)) (lf 792726454291169416) (lf 14832738445) (lf 139104127639781)) (node (node (lf 11879456905) (lf 116558433779736) (lf 11879456905) (lf 11879456905)) (lf 401425) (lf 122060220711062) (lf 8121147479)) (node (node (lf 102815008776339) (lf 136351522422836) (lf 102815008776339) (lf 102815008776339)) (lf 4094009373) (lf 9298167940976811278492) (lf 3326211)) (node (node (lf 3422904355) (lf 16644694136) (lf 3422904355) (lf 3422904355)) (lf 117111747289221) (lf 108203214782563847118569510) (lf 3211591))) (node (node (node (lf 79790579942186610048679940) (lf 3408255) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 102815948431523) (lf 53331750363153) (lf 7449960551)) (node (node (lf 46731190509587) (lf 117658213859356) (lf 46731190509587) (lf 46731190509587)) (lf 12617949348) (lf 48933972287513) (lf 8389615675)) (node (node (lf 990895282853224602) (lf 13087752250) (lf 990895282853224602) (lf 990895282853224602)) (lf 1135011022429847708) (lf 53332690018385) (lf 3490065)) (node (node (lf 29140078338053) (lf 136354475212896) (lf 29140078338053) (lf 29140078338053)) (lf 1646665) (lf 7047274569) (lf 3375445))) (node (node (node (lf 9887797112474236461060) (lf 12482723847) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8707709976289488486564) (lf 14698602707) (lf 974965)) (node (node (lf 118207768879251) (lf 117659019165736) (lf 118207768879251) (lf 118207768879251)) (lf 450585) (lf 1810525) (lf 14020088513050138345532)) (node (node (lf 10671579287) (lf 14228676692) (lf 10671579287) (lf 10671579287)) (lf 105015575691422) (lf 6913040483) (lf 3227943)) (node (lf 125906229469349) (lf 128106595131529) (lf 136904835899593) (lf 3408225)))) (node (node (node (node (lf 1089541) (lf 3408241) (lf 1089541) (lf 1089541)) (lf 127005875298467) (lf 6241787981) (lf 7315742821)) (node (node (lf 2214731789) (lf 16912539772) (lf 2214731789) (lf 2214731789)) (lf 16040583343) (lf 52232775721031) (lf 8389599349)) (node (node (lf 87971199107208) (lf 100067638165556) (lf 87971199107208) (lf 87971199107208)) (lf 1126003273486385306) (lf 121510733455517) (lf 1720439936224313406)) (node (node (lf 123705863954585) (lf 138551887888456) (lf 123705863954585) (lf 123705863954585)) (lf 46734143692805) (lf 130307766132901) (lf 3440955))) (node (node (node (lf 319495) (lf 3539321) (lf 319495) (lf 319495)) (lf 1044931881915957384) (lf 663631) (lf 139104127590573)) (node (node (lf 14027202705) (lf 126454038577176) (lf 14027202705) (lf 14027202705)) (lf 97318457376912) (lf 66526426882133) (lf 7986798679)) (node (node (lf 18143888236557) (lf 13087719478) (lf 18143888236557) (lf 18143888236557)) (lf 103916399665325) (lf 6510338139) (lf 3514795)) (node (node (lf 11476983971) (lf 123159530176596) (lf 11476983971) (lf 11476983971)) (lf 8412634141899923931268) (lf 128108608413863) (lf 3375433))) (node (node (node (lf 92918464454789) (lf 3539327) (lf 92918464454789) (lf 92918464454789)) (lf 1053937981860438178) (lf 123709085556937) (lf 131407344681134)) (node (node (lf 46732801155093) (lf 136349911810076) (lf 46732801155093) (lf 46732801155093)) (lf 12617949348) (lf 66526963769369) (lf 8255266875)) (node (node (lf 2214846491) (lf 116560715481146) (lf 2214846491) (lf 2214846491)) (lf 516155) (lf 12986944728738600517664) (lf 3424537)) (node (node (lf 88253503491431971867082756) (lf 138553766936676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 48933703852103) (lf 8121032805) (lf 3490133))) (node (node (node (lf 95118293049477) (lf 13422878792) (lf 95118293049477) (lf 95118293049477)) (lf 8707709976289488437388) (lf 1744981) (lf 958515)) (node (node (lf 118209782145171) (lf 136350717116456) (lf 118209782145171) (lf 118209782145171)) (lf 434201) (lf 68725718605909) (lf 139105067180221)) (node (node (lf 14966579351) (lf 15033983072) (lf 14966579351) (lf 14966579351)) (lf 499761) (lf 6913024035) (lf 3195179)) (node (lf 125905692565637) (lf 1044945627757707400) (lf 1049465172316979368) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p2468359 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24ca540c297013520de0f3823c8e7b18ac313873c800f012c02780eb000e2016026811d11451cf6480873d11c51eee18088e48e7b07a455a448d90921d9a003ca8100a201340458087004a009c003800300022a8c458848d0b9617d42fd85fd117e22f440288c0891b01345518ab3114e1cf443188af024603ac246474385f222a239ecaa3009a029c36688c1116e1a8c55988a700a22a04052809d0116021c025800300020be407784a191521d7439987bb01d61284175823d047e0a440f782bc8943001c000821b117e1ad42ea86510ce6207441087430e7a203c41b85b70d8a12841e44ab7843608f255ac34d05ad2ace0268aa30d9a0c044604ab186022672557c2f312a12ab635786b11381201635a85770d42165440188050e861cec40788350b6a1b1425080f107921d7440d87ba95571cec41a86c4891b123416d4aa9879e12d2553c6d10c661bca552c32305b12a8e0258aa181d6047254fc56d034d1e1e13587870de52a76412884c891b29bc2464a9b84260bc254cc5770b9e165254bc01d152b0e3c1c883fe9527202441287dc9523084c1754a8f85222a360b9809a8ed3111c22484008e831d043b44787909a20943c34a8b875e29f42d34a898cea1664543c81f150b21244024205848208fc0dc82049507079416b4a81809e0134044808705ca001253fc40107fe10ac1e14a7d8d36125253dc4bf14f3119c2444a778b9617d42ca8577117d29d61e785c48ec3210c3b0478590921e12539c56514ab29543ec4a15942a20123bfc8430efd25de4bb801c94e31c843674a6f88ea0342403c839100d255e4ab887900391de62fd81f7047900160028003000203bc108875d10361de2105c20b0d9529b62fc86ce94d71f9c1c24a6994921fd2533c8551039299604684050e9e210c3e44a63882e14da530c2ed05e205f40824a5f8a4e124a525c5310e1528de29284928417082c4cf869f133a1a9c4cc86a91326292c355892712de21fc51b8a5d88ea29643664a5b8f5a1ff63ff87fc94b3168424a4a578abe211c52ac8490fed293e23884b49497082c4cf86ab05b6249a523ca11103d28d633887170ecb292440e420b841622c43b2830913391d96523820b11621d942fc8a428ecb082c4588765124e291c51a81f7148528d65238765124e292c10588b10e42265c0cb86790cee0b5c51a8323069a1604486899b055a19441c287e70e3128964ac885386860b623f3ca2510a5082e523867b0cf219dc3f3899704160d6c52789270d4a26741b089410d9a0bb417785cb0bda081c07e899b132a19442a08717148a16ca409c8391025293e1058a4b85b20d0c1af895884171f9c10589968fcf291c43f896f0e42267435186a51326249c2928a4b0925082e1058765124e1f9c4ce86a3132628262388a4e8fcf1d944938a470cf219dc36685ed1336194438c88530e861e945044765948e1a944ce86cd0bf20b4e17e88ee8417291c33c8677132a150438d88530e861d943d2820b0fce249c3588993092613dc38287010a6223441998193070a0a8415682b305a62434477814b03e601bc13f4a4d8bf216923f3c995041619e433b85410e36216439e87e710ae1cec3ce8a470cfa293c4c984bb094a03ac5264a538a12064c2af4a5185ea23ba527c4930e0a0b62526c67f0cf221fc4b782d905b60c8c1a18a3712b2034409183108417291c43f896f0416267435186a51326249c525c475146e0b6a105c6790cee150438d88530e861e945238a09124e1ac44c98a310415282616c8323069a0d3c48688d1055a156e0c9838484171a6433c86770a821c6c42c873d10261f9c4298743103a1e9433e867b10fe26444b784750d9a17b42fc899b11de19441598671041616cc339861d1282081c17880eb094a156c1c2832305fa1c344938a371411291e33d86790cee266435786a10d5a249c4ce89930e42265c5238471146226542a082d905b61c141a68343038e12644868959072e18ac1af85930e36200c524c85510a5291e4cc86ad13261abc493896f09261254382852d077e00dc16f4a45902620e442c4a43860a23ba520c6e70d3928fe41c8836941328242c185a9091e1a7251ec5810bde170a51dca0f1065040e0bb80cd020528e63288670946f07b4100801c946b1694519c70305ad28c62e586cc945f0bdc4a04a2d84360bb42e285c70b0e0a7c32f4a2b894a28a642c8a2790721f9a105c67b0cee082c2d94a2590aa1e92511c5290a361062510c4cd13291e3e3a0878e943f11c4258482b8d2a1bd441588551089287623a84929437144c37a4a19834a026a3a2c82b0d29016e046805b0e9a21043a24a178f7a1d5604687390ea91f7e03e809a8e7f1cfc3ef4a1590921e9a509c7a7142321244234a0f90aa203a3c8c8550f21283641b88390f511cbe005808d0e56210c3a7472d80161cbc3964a0b904a20223d7c7410f5d282628e852d0831281e42487d8940b002c202872d10621f2a501c847109220d2329c1ef05ad12360f281f50039105620a801c890b121433e848c841f083c32985b29403114c285856493ff13f429e855e93fb27f426284db132927f64e484c9132d27ee26284df117127e64de84c5137d27de1d7849093eb2524262894a93e7177c2ea89da93e3177c4a649ef85e627b617c893693d721d44f4c2f91135279e17982f7114d) (q (ReplayFast.packedGroup 6 0x2363a6808c8e6b1d44046400b8e6a002a398c73100151cde39b800a9673130c5c74aeb8d4e2baa584c6ad16112a561c68b3895271ab45494609889a18220b7c09702dd29fe54a8a7e80b700ec02d42cd8cfe0b32586c6ad16192d563508b54841f1b041074b7d833a2df2511c8f314452be631d8af8900b173c40247db87221f6a045c0bd0115009e354802694f71a8c53d477980d61de254cc6a11531084601f821081df00f407743a9870e0ea21d3c387074d016601d805880af00ec02b43cd80820f321e5c04107950f2602083c888bb10fc22e40f1807a03c23e3c44d0f8d0ef61c783bc80db010c0364463888e118a082c0450209041e0228106844b011c1124223808e088a113c047044d27e65c189f88a9b112c2a6447d872611f21ddc38f07750efe1c783be87830e3c1e0465d889a197232fc44d0cbd198622686608a9f112c2a743d587220f521e8c39107a1198e226866287a70e441e9417b889605ea081c04502052ed632885770b652cee1e78b3a8ea71d4c046472b8e56002a02fc05f046d1e763ce884910ad1e863d887a08f3721543cd4a8f81762a3a5d9c58503892ec607f82ee975f0aec04d474590aa1d125d6c25706352eae374831a8f0329244194315862a09d239cc24f080a1ce43c04ba98e2e14ec2584ba7897e136445c4ba582020bba21bc435086e09ea5d1c1f1046d2cbe59786f4974303f425b4b9f81362e76022804705d52e6e374825906352e6650186f0972f1ad42ea86c4972b11a45024b938a8e15145324b91873a163a5bccb7909051db63b6808c971f15741ec84a2971b19342e4476d8e9a21043b64b8b8ca2259a5c4c0fb0a9612da5c3c6d10de91d4e40d8752970b134426c88ba9707134425f89c89703258c2a0896087870e3c1e14b6d96da0f0c2014b7f879e12c25bec0f302352dee03f81f104f92de634784810b292dde07b84b296eb119c2434aab889a11242e348479556211a560c2ef05da03e45604b7381ea045a5b8c06b023d2dbe0ec81cf11f5288e4768a2311892db61c7839107f12dae36284a716d31f8c4194b678dea2d96345848296c7119c2534b618062045a5afc5810b810b3634982cd09112d760f1825704e92d6e12b81c48a7b11b429e84a296b31b4438d4b5780fa06840ae47b590621ed25aac6b716a7177c3624b5181d6129a3a3c8310e8d2d3e2fe806b080511de25a84b708ee15325a6ca0f10892d2e36b850d0de91f463e8840496930cfc16e4b478e4a1b2a5a2c61d0e192d0e29884929683149c24c4a8d85e20bbc14d8a8c967f20242c84a9388ce12f41ce84891526163a59ec5fd167701ac1ff4b398afa15fc5024b378d52141c2434b358d16121a599c20705e12c3e1ce8b0e96630d2c16b4b2f828e121a596c8070b1d2cae3798b29948e19d2593c3c70b692c96404858e953b1bc4404ca9d10112c8e3538b218c4e1bca3afc8390ebd1d3e3a7808c963f0f1c58ec5770b612c6e04687d310821d3258cc7af07092c5e10d82ec94b7296c2b24b1588aa1592589c0ff05e11f2e3e58404962329cc5824b0f8aee163a586c39d0bc2166209dc0cd02752c2e072850916092c262ca868f09112c162678b04960f0e7453c4b05873a1212581c35b05d92c0607e82ee95ff17bc2d24afd84260bb23e6c3b50b511cce20287330f9904ee0bb813a95f719cc1f3864d078a172257cc34704b209f250cc19f14312bde07e82f0958f1b5c1b386bd158e1bca579c5ef04712a9e3538aa686431a74190847315e52bd618d83190dd62bce0bb813895d314745744af18a4a1262577c6bf0ca2150433984a3103a1f8e42a87e295db13bc09c4aeb8bbe189c3628a030de515262a4847709612ba6239849095cf185c34e4ae58b06168a54fc06307620ffa3e3c0bb0526026a394c7290f8e101253bc6510a821c72402c6a10aee16423edc3d50bea0f42304c60f0cbe0a7c14c831a8c0b1814304858e82f705ec27a854c8f93119c252476787d6029c1f3471f840e086c4f085770d7216ca38ec71f0d021c7239dc6dd061d128649b81d313b9051e42580a590721f6a045c171153d021e027809b00a304c41b9831c809f09545724001809e000402580eb100901361d785a2804f11a427f848a800f19443374001809a2a8c02888b1157e230418088a7154a0002002c5850b4900060268aa3004e009405280a700a222c455f88c1000e230c34f80010b9617ec45e862714ee000e543867480030134551804b013a029402888b1014e2afc4608301114e001c461869f009e022c04480870006000417c80ef000a1282011c7c90809008636886f2800f2a8c02680230042001c051873b028e228402888b1157e23041808ae1114d1cee3b3873b0f4e013455180a3014a014445880eb157e23041c282f906b60bbc4544ae586e20c6a571c1f705b52b861a782d88fb31cec3ec848895bf0c044934add83c608da56dc7270e152b6612b831e95af14c456ac47109251ce639c87d09503150438d416f82de0c7418f817315012b4e15c809a95a3085c1b882ea959f17f43674acd8d36124a565c301114d2b261988325120d2b1e38d8ac594922112561c23f03720902533c5070ac9203e533880e9583085c04d4abf8bfa1b3255ec33511852aee35886ab138d2ae6198833512392ace49b86b113892ab6556892d0d5a) (ReplayFast.packedGroup 6 0x114c282855c884b121c21284888a2b1ccc3f88514982f0d6c5e14c0b87160e1c2444bd78c7e1c325ddc46909c6121a274c5510e4d059623484f90a7e13a20b1c16302ca1c6a3dbc44508861c5a1b5c6dd0a860daa1b4c6dd06d21dee32a87188d2730442cc83a3004506d63db890111fe06d446788e68c0f23cc60543cd90b61d5c2d841b5982a239447a88a30d9623a439088f9154a065c2698c19036a23bc1e686ad11f61a4c36643cd8e4223e40cb84d318322a9430388670d9a1a4c47d83cd0ef51a4e1af85ed11fa2f2442f87af070a0ab45eb88e28c0f037460b43cd8d1e1a4c22a835f09a6065c475886711e20e742f083cd1792217c42b885d0f5e1e845038a850ffa0e1439d8b050b1e158c15b82a30c0e2eea1e6c5e1073a1a3c22a835f0dba134c0cb88eb10ce23c460d8385055a238c55a81c70b2a0f344054c1b8d0a1a4c36e87a50f521e6c52487c10e760c4438d871907de0f9c144816900a6242a3bdc45506be0e742f084890fae1f843ee8a0714921ebc3a887f717920e141f38563056e0a8c2a1890a836b23a436e82e111d623c41eb8bc517b223f447d85cd1792194435c86ad0aee215c42d8a850eae16c42d983c9040e1ef43dc82ed05e21dec0be8375050208440da81ad0e9a164460884690c521f2a60ccbf10a8221743fe855f0a12305e57088c4982b0bfc4514c0b8022006c00c87e897930d7c5ed47b78f6e302a0c6c18d0a1211545e44b1188aa2c42605c30511851ede3db8c0a9827194435c87169823187c2bc8590981f11a427c8486981b193c30f867086d70dac38d4a358bb2194451a4c0b860a2302604c6bb139d301e1d18a64980b025404782be980719445ed8c018eca19c25fdc6e30c6e1c323dbc7b717f52ffe3d28a4917e12ff61a7870a97f70c1445b493f802224fa080c10109692fe61b183650e692fde39487d297eb1f74505859497e724bc5f8c6dd06be2a025c1c92b17052fbe0e8859097db065c0c588d897d7251400d80110032206a5f4c1d10c5616445f3ca870ce104060808be58a9a12c25e4cbc90ce52f8e26980dd0a12121a3dbc3050f6d2f8614d822297bf1b745404bdd8b0217b42d24bdb8dba2f0a5ecc5f70d992f5e0fe8ab497ab2a044a4429d8b82171414e865e8f6f0bf43db4bd38e2e28a42514bd1855218ac22a8a88979f13e428287d0979b1f9c5e147b7914e1edc3654bcb950a207c51c4bc9904e1ff42b247b791561b741af87210f6e0acc45d86510bb22f0c42d876b0ce619c422a88b10d9a17dc45e862b114a296e1a682d88f6f0acc39088bb117e2f144588455099e0b64191834f114214240c98a5b07090f361ce86ad099e11543c5873f07ce2c145848489079a13e428288030d0a1edc52487190c9e008a5e3c5ed0d992a0635d8a80978b17c43664bc38d72194438c4bc18e6a1ee41e54bbf8f8220825dec5e7073a2c225ddc505176d2ee63e0885892df00444b749838be2170a492c011124925de4db898312ed2ede29f854314c90a9e153807104d52e3e23584869707006c00c8011102928863158b0c942f07a416b498f8aa21c924c5c5f11329261e2298a6493071c2c38786e30dca190c008497f879e170434d84b092f7292438c49778e161c3c37186e50c8624924b9c3cf07f525be00d801912ad24fe00d80190fdd249600d80191045242e2208a17079923b61568674919f0bd417b88a2911f223c4638327119922be2d385a508620ef2447c329066e241a397c8f111d61cba445c34500fa09d2443c699092521fe151862114c921ee15d82b9173d21b60f1821305e20bb407c83710136019c15d8236826f03d409b811715a2019c04d486584ae2eac00d40c188c20302266c9fb1392133445d44e189c2288445844e18992138445c485590aa22ec270899690ab137c26d88b09093160c34e4843886a10c424b484182620dcc18c48398af61d12418c62711f504de23a80f3026e03420b7c6990929021e1a280868127024c0b7401d911e0072416c89f1059209643188249047226c411481b90ea206a40ac871102920be44389768fff222c3ff47f3912e1fca3f7c8650fdd1fb644987ec8fd321a43f447cf90da1f3a3e2c87f0f891f6e22487da8833220c20c439180920e421eac44907a90f4622483d087a711241e947a391061e8a1e6c44107990f2e22083ca879311041e443cd87120f321e5c38907950f261c483c8883321ec20c401b80361062008c0110831006600c8418803b25fc00e482d931e0072412c8af0039208e4c5801c903724fc00e4815924a00723ffc97b00391fce4c3801c8fdf233c00e47ed930600723f4c8ed00391f3e485801c8f8b25bc00e47a392e60072209c41300390e461c8801c87270e4c00e4409881200721c7c38f00390e561ca801c8e6f1e8c39b47998f461e623bdc7a30ef51dce3d18772880b1fcc202400b8fe6002a398c81b0e611dde41887768f7320c43dc40239086008a395c8430e551ec642187ee8e97210c3a5408d90820232146c7b105191df63d8877c8f131ec43c4469590721a523e0c8390f811d36424874c82db1ffc0b640ad8ffe02b23e1c7ff0fd11e2e3ff87c48ed720944114757904a20523a8c8250f8513a642a84e88d2b20bc34a474d905a1a52274c7ed09d110163e78404851b1e2c146416d8ed605b2056c7570159))) (q (q (ReplayFast.packedGroup 6 0x25ac62c85a1196625942fc85ed11d2259c1598c9c99671d244b58c590b4200844258807108a283c2e586d1163e259c2f988e905662cac1f18caf9966166258fc6bb0ca22c7a52ec74912d62f142fb85fd12ce25944748627195d263e3a4898e92af1d244b58c590e9225ac4ab862712ca1b342fc8a5c92af1d244b585a1060a23a401086cd108a29243a4896b0da221e42fe85f312b20f4c4b384d709961ae4328895f12ae258265bc7490e492e665cc86c4996b14345c34cb3838e074c16d8920995f0acc2e585a118b232763288a46992f1c3434b85a495df11542b147658e3a1d946474ab597861a242d84a938cd6261c36c87188e9325bc4b188790e92259c36685cb15de25641e9845515262ad449d82f506c20bcc47489210bf2259464b8a5b120d325e32885a1055a18ac339881d103e2924542871d161e14ec50f895e956b25bc3a489670d9a172c57789591526258c22a887907a619444ae8c9717d203f407f88ab032e0c1417f88e91242321455a82d7120e0d3c15688cd0ce60634413895f0ffa287c29d856297d312dc23b818117492bbe36685cb0e92259c32885a10bfa17dc474896505660bf42bb892114b62fa44834a9392c21ae44b18caf09860df42eb896308aa1ae43288961193a0f1c549837b0d1e2bba658c2ed05e20d6c0758a2b0e391d263a48cb08b47086c17843bd97ba0ef42d1474992de258c2d086cd0b9617b42f9896511d20bf44908a5b120e07445e88397073a257c63f849880ef02343a4807699632f144ac4caf92c2258c2618c9c988f0d8c32a82a3188e1c72399c50507321ccc656ca550905328636c8ca09957119c2514ca981d6047a653c471092132963288bc30e3a1b645db4ca388aa15dc314839b000e2a1c2c74ca18db6299264fc85710ba216c542878b0ed616541f78673038e012c1508236993b19444b18961170229dc1e3885d10b61f0c3ab84a319371a3c2d84c998b0e1a7264bc4dd099e22ac62e895e930f116c4c34c958d1e165a1dec0370779324e0f78ab4992317cc364480f901e19ca647c4550bd619ca646c4551911322e31586709913133c2b24c87940e121a407c80f0b61320e2d8881710261f0c42c84a318f71a2c62b4c79940e1f9263bc5f314b9305e1e38bd29753305c548495788e22ea22d0c5a112be1ac4356892112ca31dc2d0895f0d4625a44ab86cc98eb1f0c40b495798f616844af86ad12ca1a8c4b485ed04521ac449082f512760b6c10081ed12ae2f8607a8afb85e22f84177496f8e421b2a2d0c5a112ca1abc4908c7912d21a9c4b58c8308e2258423a84730d321a6c33d895d05b60b640e3834d120e321447482a518ea12641cb80370d961b344ab87210b9606e4643896312de18ac1d5859312b217fc4058807098611543c5882115f5321e47489650d4e25ac3578921069a241c4b0867903761b2c390870312c6186c2f1862b0c9a300462b4c8583ea07944ab4c8398f225a42d089650d4e25ac3578921092631fe16c8c758e0a1b2a52ec30511d1168652e89210d5625ac2d084730a3a124a578c5810d3916864ae8af1076a25bc2c18a5d12421aac4b58c7f18f225a42d085a50bf20bf447445a198f225a457885a10d992bc652e89210d5625ac63c896912ba2bc4574896318fe31d42d485a30b9617b42fc85f712ce23a44ac84990a5a25bc24a84550cfa21e4238847512c2130c1e38c81120e0aa45774c8183d607fc20a4c7595d2257434d858318ea125a63fc95d0c6e18f44b74a5d94ba0b6a63ec5810b89297663c8969040207b452e895698f70c144554c798d4a24843508965060e31de57188e898eb14b44b74c7385ea24ea638c3350656248262cc32b18b131be0c1812098db0e1433a876b0f55284e156862f070a284c3794c6b97060bf43034c67852a319a634c1330639319e0df825e95271ae41e385410b62158c3fe881694f30e74356857709ae1afc1e38a9314f21f5c3ee8a0f0ea216c433283e68e9707bc5a44167872e0fea03cc1490296059c03c874b0e9d31961038b0298c714ec2b94c61860a240261ac16f085e221a312c6251869317e236846f1409317607e8a4e98b709740e24a478042291c3384c5986460cd416c8920989f313c3198a0b941621343794c578d76150438b4c558de6291c3374c5383fa2cc2628c4cf090a303c1cc8a6498771aa406e8513187630c2627c63317dd3136354846909fe312e61c86f4989318bc1548b2a988f1d943394c4581fe11e45544a79898229e2621c6a909a6141c61d86f096eb13045ba4c418d52141c22a86f107de1f044254c3f924e17c449a4c3d94221bd20b2c12902c930ee42580a5090930e642580a5090530de2358488986b15e45f742c5858a15ec3a64c33858e11ac3a64c318dae0cbc50d4c2f8d1e16d2616c7cb0af61cb23bdc02306da1dec5324c2b8c4e2592614c77f0e9d309e2c4821f0b8530963b0812a984723641a589148a1f143c31686f098430e2c1c38482983f1f4c22e45158af6145260ec5850b511a4e60886930c52008a58dcb1b08b9306e338864d0c3530664dd801b002200644164bbb840e16ca1b7c6b70f910db61b7836d0e9d14560e48590836b0c1c0da44259776121c2128514907310fc22286728fe30d341a788c68f670e4c1ca869c87531f4439487370f660b1441c83a88e67) (ReplayFast.packedGroup 6 0x2944038cdb05a22c32587c6ad161d354e23a82db16cf07940fa839294cf11542678a669653281c5088b6694cf141c59483fd0706213c3fe8a669a5f34bc3794d51942213dc1fe4d4f892a124c21783be9a9b0bfc49c4d4b808a011c1784d49847233c415e4d47838e0b6a6a2c2ff124d350e63a84a6985f189c5058d128df708e4018823e8def30bc25343fd8df619e437b410b898e042a032c06507660ff26a0c35f032e0e12082c62f0041033606681049a7f0bfc49a4d3d8d72194431385cd199e19c41ad881d05da283c69dc2071a0d32c635d8cb09a731ae41b186590e3134de216846292b3064c28489589a6b0d3c63c81931141333e3688627199d1b3e39286ce9a6712ec28386a90a821b4442587f910b21bc42ae866518ad34c619182d69a5f1b5c1e6410b8d7615040854d2d8d4e189c5234d1b8d4e346a695c34105b134a64ea8bcd979a0e1263cc32306860f345f8835f14d52cde57088ca821b07d416f410b88ce042c087810d18f22cda693c37d14ad2dd619c8aa68217131c354850702152cbe3548b2e8217157c3fa87f70fc6281c3e4810b16e9349621883c29a470ab44894d1988ce1afc2a08d190ca2081c6584d21855a244268fc2ad1231347615689169a37189c6608d129a33194435d8d0718f6204c075885905de0d6c53b4c7998f21f22680c2f71a01345e17b894a9a2b010c023823e9a271a9c3138c4286db1af41b6874f0a861c6a240c6f11096201c2cb84811055310e2bb8c4292b325642af4d119586089a4f3c9e71151342631386d11a11343e2a08509185530c63548c309a1b18bc4824d098de21ae46844d0385fe340a685ca11154d34263288845141e341a63dc5410ca2341c40b88130f86216463d84a486cf0b0c1b382e69a0f15dc2e685b29a0b0bdc4a94d0393ce247a680c2ad12091d8e2fe806b04811b7e1c58387091504ae3a9876314ca04ac36f831082ef0d0c1af8968820b05dc0824cff909a1dac4228a490b9a194400385570e2d33f610f82f099ef0c0447f8cf70d9a33d460a80fd10d223cc1788cf917d212dc67dc569023533e62df83d299ef0c0447f86cd19ea305418088ff19ee24045ec8831066a23ec35785cb0be223f44bdc6d10d7219440108a47108a0dec4bd4cf781fa23cc39086cd17d20fd408e4c1585fa305267ac2fd05e6239a679c54f0ae133c611c80b70479036e07280db116d2ebe1488bae990f143452b4ae78d4e32d2067c2ed053e0bc40678c8715ce197a677c58103f2079c1c885c496130e742f08673103e281c5428b0899db0bfc4644ceb85fe24c2674c2ff125924fe469893e995b32b42ae4ce7806e0e4a672c6d10d76189c2f087490c9e195435386f312ae2114228845914922e4c38d4ce39026216440b87c30d76128c345871699070f1c35d84c30a82320c344868f17a533862fa83cf0b8d306637386eb1831337e14b829b038933760f682d6865b0cb41884cdb89121a3c2c74cd981fa12ca664c4550ab930b62bc8c2c967f2cfc55345038a06332266bc4fd0a7e157266ac0f9023d334e09081710239029e1e6830112d1028e05380a30ac528ee51d85b699a30a8411f4ccf8b9a168243fc2b70c5a21fa662c47514bd30ae38d8a690abd30060bf849309d615325c5c3c716c51d2660087188b432f0c3288c00879b1d244b585a1079a23a436685cb0be630ac4b386d1171633143798a47108a0dec5df4ccd8be61b32615c74912d617e46154ccb8bf21b325c5c5f31715332636a86f4998f20445038482998b1d2462c896a98e7189c2cc43cd879a31ca659c6511965330e02581208fbb1d5c3ee4b2996521bea243c4f7090d0f361e686ca9983201c4258020982f11b42a286bb0ca2305a65fc36319770d9453246d38c421b4a65bc2a310fe2994369c6d30de532be32a864f14c9295e52b86f4990f161c32f4c77806600dc11e43ed88aa175c00343cd879a0fb2621c5cd0b2131064228bbf94922f0a50aca1507092d362f985c694bb0a7c1ba495b840e16da1f6c3ed12c10446313839d0bc2310c0888c4092b3321c3fb49578c4e1784595495587320f9a1f6c3ed0d9921e63138455161e299c3fe880a90ef284401043ed94ba0fb4455887910ee0fb4455874912d61c9452e895918b225544af8a1f08e2159e2b3849292ab172c3a4896b0b420c1447485f30bf2259c4b2862700422024587487798ee0f4a1f6ccb70d9a297465d83cd8d9a29744ac85cb0e9225ac3688c5912ae168443b895512b61aec6578967078e19445a689650bf223a41598a470c4232f4316805517262f4c38b868f0799015602a845907da2efc3394cbd8ca20d8c1048cb3978629142db4b4d8c4e2c7c5a68020995f1aec3668a5d12b2172c3a4896b0da231644ab85a110ee25544ad85ed0be625944748627056600845238b2b108a212c32a864f08b211443f18a49100e2e4c5ac836514ca11b425183d9195d031606280ee87db175c1e383ec976b1ff459c8482963b173435c86511639263e2e68bb492af263c4b1895711561b3452e89591966257c25e8cbb92c203f465d84b70a97152c17782f105360dd265dc879197532ce3668a5d12ae22ac43c8cb312c203f462e8cbb87a616fc1784cb38d9a29744ac874912d632cc313862f12ca241c2fc88e919720bf44904cb983fa0b6a659c5cb0e92)) (q (ReplayFast.packedGroup 6 0x2eac297801a9b3f18e46cf4da985ea252a2cfc27304ae0d146d4888b04f609d42cf81b9037a17fc6d586991a3136ae34e86091b5536b606785c89b57172423880ce84e7095c00a8b8f068a020403e801b0b162eac3748179010e0ddc66f829f04e6186a445c257002a2e3c1a281e316ba222c040801b0b162eac66f8179013536a63678da7971e0d1437385310e1a3696321863b0035368e12b8345002a005c420811306e206e4445809a9b4307a45984d9f8c82006a6cec8f911de23dc68288fc9a332e3c3ef8d190036162c6cdc6e90d3936665e1893497ab2f544a54d9791ca23ec48088fd1b2b0cd468d4d9385220dda6c8cd910bc617644ed4d9191f6173447e4c3599be0dda3efc257002a2e3c1a28c351b2207ac2c28cdf1b260ed400d8639175609f40bc87de9b2716140f584910b5214bc31c801a9b23003c6a74d8f9756006a61acb8f068a2eb461a88649b1b178c2f589989acb0c146abc2fd114d355647c82fd126134661d5852f092133fe38484350e15298e2068a62971f0d1409a86eb15b1034e0698b8e8e2f1b6c29f87170cca1572436c6ad073a21b2501ca03154d2e6628384d1173132de1ad8b5898b71a9c31981d10f0d2eae374831e8c2b18545d54b7788f22dda605c36112992cbe2898467097a2cba5e8c17d05da071414b83748ddb1ecc20a84130dd91db63b6819a96b707a40fd882c967316240f18b5a847702d411d404d809a0ebc53e4a93887e2a4a3bdc6bd0ef5299e25d8d18884b302c2124a138d52299a43cc6b919fd0ad6354887880ab0ad402a486d83a22f4209bc3391425004e00981368c97005443643cb88e228da145c58b18b505ae28386a90da21bd44228a4918ae12ec3f184670d761504251884b014a120c42787fd16722a0414587c902d6111401e855f0aba02a439a87b90ca20f2a322c645081a192a1d4c3870751314615b8cb68ef71edc3bd44818d52120236fc6df18a11096221842498f71afc63d48798bae21e265ec6b9197901562f58054831b135c0c646938d5a1a4a5e8c5eb17a12a8e35f8aa29a130e1c6b24d038d76340a66dc6ad19b533be3578d54995f11146574987887e261a4abc6a712ad1cce2678732946b1ae451a4b9388862e4a627c6a7189d2f4e35d8bd2976f110c5db406583f20192617c6a7185d2ca63548b2898bf1a9c6844c4d8b9a355a60bc6db182d0e2e1c58c5e94f3175c53c41b5845206d2397c8670e5d2a366a58a8c969717bc677432f865e2d2a58fc5cd163d1b8636a8c4c8a1f1aa428741658dc2059202fc2bb00bd2c3e2e88b0e86cf1af41b3470382121c0a1b7c4bf06dd242e020890a8127023c0494925936e249267cc04719f130663748c188fb701243ed43d580920f521e9c04907a525a61e68968818301f40604223837e088a6c5c755179d1f763ee8488954712f41e384670d5a15dc2e8839d0b2a200c40587e30f16129c55183ea9b130b442ca4d8784b20c7a045c06b02421004045811c9b0718ec3844107811e019c083811e9afb1abc1d081dd0b2935164938d05125d35064cc8d051395345e4e28471139d13c62bb85d10b2106060c084f10a99326e2eb83c70fc6283c64d84a699db0bfc57240658bf60ecc0328d370b55328e4f08c7d84360ef202fc1f100bd2b960298a61861224da1e8c3af0bf62b921dec5ef18f90a7631b870880a70bfc02941139a962982088c5810b820a74206860f0779033e02483d080a728c46be89331b0615dc35c865100a616cc10381091a2e351418288e5019e24ac438886f124624a422a84dd07ae15446a0892d155a04441ce8ca31272327c0cb8bc9079a1b9c6c282ed02fa0d6c04d8bc30e3a027434586d9176e0a8c339881f19da2a1430e8b0e80a7360c3288d7d1266042468b8d45060a2394067887110de248c494845509ba0f5c2a88817141e1e2c3fe881d000e19cc30f86291a8224b41ce83ef00a6044c57782a3176d361610b837105d9360e1828d8191ca35fe6668934819f21c41eb892f07a2341449a85f30436171c0678a6099db207c4138a070ffa2f8c2b28ced09ee0d243864d7d860a332c4724d7b8ffa2bba6bcc54115dd2eee5078bbb05d935166a28d759aea0c144724d75821230526a2cabf1a89357635781d90c56310a6a0c6cd08e217cc1e98d3b943e04042758ad49a2f04244f34c9f8aee216c64f87571a75044626e86d102211c0e38186ca9a0b175c3288c829a0307d416d470393ce2afc3814a2f958a2f6a381ca2f05ee35e468287251a2e2cdc3818d610bc2324c68089050c560cdc6ba47e786862a0a381c2d706461c0c1a6834317ba34041e68d5d17921f9c6a04d05945e1c846828d311af6332c6b04d7b85ee178431386a712f635da6bcc2f7038e07dc0f78d611a0224142f0862b154a35d468b87211a0a346c6bbcccd129d35d62a88c6d0e4a35ce1af8d7190a60f32095c2450255342e68588569adf11e407f82f105de034410b8d6d82f20dd26b5c47901fe12e222bc457033215926b4c4570ac5359e1a2813302b52c9e2e88577164d35961cd83a11409358e45a82f71289340e2a08a810d16128a0bec2f102fa0bb24f3cd0313cd358617b894c9abf230c19a88a69a5f201c4258323068234ba6aec2f7129d356e08687a29ab311f434e4c6d832e11546364d5781ba29e26aac5e1073a) (ReplayFast.packedGroup 6 0xafe1a2827304ae2e3c00d8bab0262222c6cf814d1b220f0c30e886506b607a4367426f84ea071414782be829b0d1412b8273018202dc0a68b0904e9053613782f505ae247a060c0b7042a33d205bc2150b12087c060814d0782182418088ff130617c414980b7057d182617e83c0886f0cd40b543c1868a095c5c782731b3e162410f81c503d2085449988e507822b4a0a6c34504ae162410f81c503d208545c782731b3e053421b89330782239221bc34504ae162410f81c5019a2e3c1398d9f03d22ab40e3821507860bf44188608829b0d1412b80c10b12087c5c782731b3e08543018c270b8a0a4c0678d190d3a12b417840c184ae087c1a28215019a2e3c1398d9f04f6030421b80cf1982180c0a68c269983087c10a8d6515ee305221bc25704e60d1413d8589043e10da304c8fb11ea23bc19a8cc1161903061a282570b12087c139827b01820f3c21bc5c9029b182468c829f05d90306060814d0b120d140668273171e005c23e869d1b2a0c5c0ad414d84ae2e3c1a28437029a363a060c25704e60d1413d821f0b120f0c37780cd002a2e3c6d284371b26006c374860f010e309c2e48da707ea03026d3c345002a2e3c12b82731b3e085410f8589019a0f0c3778da51b2610dc00d86e9010e09ec3078c270b92369c3018c151acb095c1a2827b0b12087c0e281e9038e08544998d6511c9369e6d38af7019d369e03480c09b4b0d14139815c9b2b087c1764d93886e14d21e0c0cd038e06f40f481e307820c0c6b2c61d178a0bf42f1892d0f9a249c586880710420c1433888a70c9a306e57b8dac878303341a28b8f04ae09cc6cf81e903c606f40e383c304f60a8458486270bc60bf436882ed06b60a4415f80bf078217c42e185c50c9a0f3c3a48b6d8d7624ba1e0c92d0c4e003c49383c1161a006c40386e91042306a54ec25704e60d1413d8b8f1b26219221dcd9306350f064968627155a0f04493843b161a13dc54e4b0983d20c0e17e830287870d141398b8f0786369412b8b0904ea07a45ae840c96130d1400a8b8f04ae09cc1e18da504de2c24480888b02620c6418f8a8f1832056621a815896130bf45a48938881b2c2448040b7816e02fc12b8345019a003c5c782731b3e25cc2068b6c9a331ba432f43c387860d14139825704fa078c48081e916130bf449c49738526197a1e1c3450dce1c341a2825704e609ec373827d03c60c6c14882bf017e02dc18f8179054207a40de81b9038e03340078b8f1b3e005c29585330786006c30d864d06ee198434e847d15ee25cc58488bd060a23ea584cd65114623bc47288f511f2133c22a80df1611307e49b8baf85fa23fa394c729183d1f7e18387bb85fa24da181c2f5123d033618182150f7603346d087df15a70c1c49b47df8606085417e87ba84e72e3c1a2808104e6219210ac21516711eee0668da10c831eec47f43039b4e03346d08257171e0d141818bad10ca0c6434b80810c8204c43ef888b11ca23ec47e8baf12022b4c2e788fe975f0d145c7830310ca020412b83190262222c3ef8bad0d2e19046d38da104ea071c6cb4ad385420cd44f3c6511a59222e00a8b5d05762b4a3efc307060603344f080cd068a2eb434b8b8f10ca19046d084a11b4e279449b8d9513b90c0e1818da7019a1c8a181c273068a00544f3888b1b5e05e41818baf16b90c0e6d08273068a279c5c782571b3e03343ef81c704ea0a8418184a111fd0c0e3dd835b060624cc49c8ccf12691f7e6d08273068a279c5c782571b3e03343ef8345171e095c1398d9f1b4234644998da385fa23ea68cc0cd068a2e3c12b82731b3e2d04313830712012d064ee862713c91f7e1a289e70fbd1b3e36782fd1269222e1a28015171e095c1398d9f019a3684547888b04f609d430e81c70fbf0d6c3ef49e78dce292a3efcd970fbe0c1c4f247df9b2e364436789e1060624d2367c6d105661682066c6cb019a00546d08da704ae0d1468c8699063609cc6d9831f02f21f7c36787250346368c4f346cf819a00545c78da71b66346434c8257068a0c6c18f817904e61f7c13d86cf1b722d042a78b470a4e15c25a0c0b9168136e61a280cd1a32095c34c831b04e61b3c00a8db3063e05e43ef827b1b4e0fec5a080c1168d2d065a08d369b6b23ec66788fc8fbf2a3c14887de87f7100c1fd85f107a91f7e04d80b7017e1b342f883d507f61b3e247815c819b095c1a280150fbe1a6c34c831b063e09cc0bc80cd03c62d7415d8cdf013503361a28b8f04ae03343ef8699063609cc6cf869b0a4e36cc36786c89b3f07ac6cf827c8d9f095c18d831f02f200542a786cf151e0a442b880bf01351b3e12b827b04ea06e46d546c98bfe1b322cfca490da22f0a066cda704ae00545c78345019a1f7c34d869906360c7c13981790b3e1b2413d82751b3e06e436747cd85662392367cdab0bfe1b3a364c179151e0a4404d80b70241167e139834516ba192c6c940cd868a167c6d08db304ae0c6406686c88c8307ac32087cc8d930bbc4f3459f868a09cc12b86c904fa06e42cf8015151e36bc0bc82911b66005c08983768d93167c00a8273151e36bc0bc829101360aec18b8da7171e0d146cf8db50e4a36e42ff86c89b73162410f8daa9b6f1b445404ae595ca229a6dacda113cd36ce2388d189b6336342f088fa9b5f095c5c7834502b2)))) (q (q (q (ReplayFast.packedGroup 6 0x291a295c0b30a5626bc0df8ae311e514ae36880b30d4e189c379884b100e20a416d852b136520a60df88f30892113410d8aab104317242e585750ed3351c2c84701878e128a059c92b037e23cc0598361128a20844d9830106f61da44db40b392561b443808bc3136602cc410c6cf060226da380c6d112561aac0df88f310ae284437983010c4e1c044db47699a7a1c0666589ae8d9f06fc479821b0be62aaa363c34b05b11a5e14589a68c9318bc37941bf837e0c1c4db441188ca1292145c44908962e820dfc1bf05fa24aa0dfc6cb081e104420382b305b20c8c0df89b3051626ec1a78721068624fc4d5895d03260d7c2c5ca6b17b50a2e14589af1106162c35489a30c8f1b3416d8a5903da0804304c4750725162e14589af037e26cc2ec82d906460acc3288a470c5e32e4487428b837e26cc2ec82d906460acc4f341bf85b2026404b81bf121e0cfc17a8945060a22d41ba82db05de03d414541bf837e26bc16c82b30d96112420784110896101c2c589bb069e1c8449f89ab032631e44d38a1f134621b45e289908b1706fc4d781d10c56178c16c83230566112422686a70da21bcc6278c4910a2212c2ba877d100e17242e08599040e17c411683e5132114ae0e38c2e828f1aa41ce86270906051c378443b8cea33bc41041bf8bda06fa21cc0eb095110d619c8c4e885b0e041bc8c2a85bb03d417842bf8132104418d825f03760b72158c1fd16910a2e0f481fb0f4509f6292856e84f72a145874273866a008212ec2b1070907060358768837f11242268b5e82c30ebc1fc40778516333403b40b385e6251203bc6e7069202cc15f80770e1a13dc29885330a4209cc0b081bf0b16097430d809306350586208892b136626ac4d189af0382084c0b042738b0a09ca0b0ca67134e2bdc55f88b51322065c26980df162101de3738349016601dc4d986e7069202cc4d582bf1256103c208840702c207061798bea82c3101c20881610892026422582130382095c0e2869b0962269c0e1cd05157e26420e0c21304f505860f381e30c8d02ce390852b0e15024e14f866080ef1b9c1a481c1037e097418d835b175604c42c5869d082e02dc15f800f002e187431b807708fa349405981c306ee024469b823b02c217f43638b4f0e02024a11dc93305e625320e1c21315ee2afc0b081c30d9902ce1ad800f010602bc059809106ee084c57b8abf158605840e1c5cb122e347449989d3133222f41988c6c80ef07040df86370dce162c34e861d016e11c415f8077157e040c2018919126a347c4ea899b03b21abc22985e107362a220e0c0b706921b9c15f841b19fe14cc390870d0c3a18f421c8431085a01dc34e81c1037a070c18d831f026205ec248823b07a605842588102847700542fe8b4f02ba06a4547823a80ef0afc09e8abf08ca01dc2388161122e347449989db13a6266419886510d72175c338881d141e09f42d08c6d0d1222f417985b3129a0e861038af684fb0d6c57e8c0a82c305842e6865104fa0ab4690890d161e201c410891508aa001a13ec5cd0ce2207c54283a104fa2444587890c874324b4587892682c3246449a8d1f138627544cd81d9161a000e2f08455000501de08184031362225448c89351a3e27544e6899b0662076435786bb0a82178422a84c30cea311c40e8829103e209c3f18789150a1ff4252826b0b322bbc0b083a1033201da201c651080624c448a82ad04f9100e3288d45080609f41e0c3c11225100e1568d2307833414486410393b635044e94093802e11f40ae815b012606a40bd8103016a12dc20183d2837f02dc1a486e7003604d4290831f0e1a06fc12d827b84f6191a145c2bf199a26ec4f180b712722474156865104fa277c2c281e70bf216942d384310c920a2c109823884fb18ac13e42bf86822a0a13ecd5d0b9a2f9a13dc1e70bf23522139c1e7149909be6ae88071042173431582ad147108e61798952842b05f46c2809a818325cc11c40b7868a053410a80b7018209bc50b830284df285c472422591ce0be447f41d393da247a0a6c345142e05320acc6a90d4e27020a6c3c3068a095c0ac8273108208945c78d9f1116033413d8257068a09cc0ac88411116053411281d306b62eb434b81c704fa09bc21a80bb02b909ee55682a11b221bbc6cb82fd126624d431382759796310a112c34504ae09cc0ac81d306b609d40dc82ec83a70d14139825702b2210444583c3171e367c50b86ef03a6365c112862705fa24ca0e9c345038e09d415081d3057d08966c886ef0d9e365a0acc14d07860d1400a8b8f04ae09cc6cf822504f610ec54783c103c6222c13e813102b10f0613d834504e62e3c12b8d9f078608941a283c088772d741e0427b844a0f0c3778345171e095c1398d9f063204c444588e706c20afc3048274844b08a41a2825704e60c0c0f48275180a08940e28697087508961478224829b0d145c7825704e6006c432858b0dd2053413d861b052219840a68257068a2e3c00d8bab026202dc54e414d971e006c1a2827304ae2eac098888b10ca162c6cf83c3029a0f0405b80c111ca07a461a43c18dde0f04304c1c703d2365a1e0c35b04ae09d415fc2a11b6905361e18b8f003618741a2827304ae2eac098888b10ca0d6c6cf814d1b220afc16b86ce83a7074c17e8ccf1265074e4ed81d31269) (ReplayFast.packedGroup 6 0x230435c86bb13c2273c51cc21b15ed27b6030811c93cf28e44f689e70ad3333407e8abf0d9a1b2c1e984b70ad22bdc119811e949b0e745924a3993ce27b4516c0fd0ade28663668a178be617f41e949ed85fe33344ae49e7999a25c24d1c9a3175d26ee27b8492936f28445c349a38d961aec4d182fd19ed26ce677884a9323264436649af8d7622e24d5c2fd11f9269e1998331064a237448c83cd03421b9c04345bf81fa1b342df856e93470bf447b499198ba16fe2df8af6930714c45ab808692e31ae435d89cc92bb1ae445f49459762208a49fc5c90fb6170a495c335125523361998325119924ae192896a921f0cd44e348d38a5a234a0b8c15702b605c405881a891e70d2418e405380a629d2469c0190022006c00e43b587720ed420c801900360e3a1dbc52f076d22d63858cff0a3a2492089c21f0225222e1d8849891070c9447448818dde0ccc05981388093011402484b490f71a0433b8b2090cb274c58789d49083081c3d1c35b05d51b3e0948a648d830e5c1fd46979336132c4e6466f89ee1582325c69b091e16a210ac59d0e0d00b60168214816f00b405b414d805a05321e1c02d0785033601680cc8adf00b45f44011805a004200cc02d0031004e01680128aab00b443d4549805a192a00dc02d003514ae0168a8e89e700b456044d9805a2e7a23bc02d1519117e0168476889b00b450c4087805a021a225c02d1459026e016809a88930cd44a9444782f612ca1dbc3b7093110f602f8822883f2d2c57941af843617d462283cf0a9217142c38589124a06bc411440f8a3a14b44924407859233a21fcc0b9017e08fa1e5c5f30bda23ea1d6c8fd05f72afc4cd42e791fa0a2e66589da84fb17cc2f888ee83bf1b8c372892483831a0c33b81c08387178c2c841c18c56178c5f741af875a117c1fc41618bda04420a7c3b3071d04e61918325066225a448d86e717ad04064f089cf12a2345c4e2899d079e014c50f810109e61a7206fc6e70e1902ce4e288df0a62279204bc55f083e158a029c69b079e287c08084eb159900b60168053136e1ae435e89b30d9e2512029c6b3005b014c4db88f3005a172c2ea85e9136626440d7894505f6070445a402d80a626dc01689a30d46058404b88b509b21b1204cc4d50d89025e02989b7005a268c351816105f21b144a284bf0d2d00b602989b7005a26ec47988830132149404b899105f225141848301116a24ac035811d09260b6c07a8b66812f00b44dd809900a626dc2f4809709920f2c4d3409780a626dc0b088f30d8a1a843528097135d026602989b701320c2445a409980a626dc2248099134e317449f409980a626dc4d5816111e613145aa89af016626442f486c50d4a025e571892a80a700b44dd8447089602644d5872100a609f44d14053805a26ec04c89ab0e4223cc64889b300a602644d58097005a29c44dd4097812e22d401689bb11e617e42fe89af1322313453c88d301be2b844954097805a26ec39088f3088e112c04b8a71192215bc4c885f9136613dc29283c7135e268c58e839d097a119c3568cc6813323cc4458053038623ca04bc8f30bfa0702029c02d137623cc224840f0132025c2258407134e287c4d1805305162afc1bb86cb19961b3425b84b113221c844d783bb0b9617cc07b869913561ab41ce89b308aa133c3288c9f179225740c6861d0c56243c1a38bad063a1c343d18139029e07c40308038831b2c3c543866e80a700b44dd89a70d961c844d588b50892112c50f89a311e62afc4c881df0ca2175c6b18d6b00a6324c48782ad031a234c1a78a831ab50afe1a3827e83bf26cc3678d6282c305844db81df12ba0b9c4d986cf128a00b42038c19137623cc04c809706ee0bcc495874b06860afa173c161136e19440ef895d10761dac41e87fd106a281c4198a4911e625c44408449087a112c1738945089a26ac36089a7143e2afc4d18991099e175c22a867306c214ac15b82a30e321c742aa8ca50cf21a2c3b8c39909051b0622689ab05ce25144198a4906c229da226c02d137605844b789b685cf00b44dd8161136e0b9c14589a712de23cc0e189aa85cf05844db8651005a26ec41d876b107a1ff445a82e70e4226ac22686cc8a5700b42038c191376175c22a86730cde1594156861d09ee243c25cc3470e1911360cb88f312e222042e585f90bfa26bc4c884dd08aa2bbc339866f06bb0adc151861f0c522eda173c1610d9626da0efc161136e1b744198a490f2200b44dd88f30892112c226835f17921c6c4d986cf169a17cc4a282070b820b0c173869b01d612e453889a70a8226aa0b0c301125620cc52481df05f225144ae8099012e2f241ba81611365077e0168853137506fe3bb8bf8835f23cc2fa884082c32c5c47940b391e6112422385fb02c100b6016890f055a285c4f689af016626cc065c5cd13cd02ce50b8864805b23cc4c189b71116285c295894511e602cc3a5895d06ba1b5c16189ed135e1a9c31386f3108a1e6c18783111096201c13082c9037e25c444085770b9a344c360858f0e8a00b40d780cb0017002c3b881de9307285c4c149ed91e627b44798ae30165285e47989ed98b20cd419c892b0e96243a479c1bf11e5260e295893f85f22512445cccd136521962958945037e23cc17c8ccd136d21060df88f304362aaa414c2ad0c5e)) (q (ReplayFast.packedGroup 6 0x380468788ff126e2b846ff82d911be273c0c98ca49a1f33fc5708dff13f2343c701c30711e9343e18388e9118a23dc36e835f0326343a700c853126e36ce4298cfe975f38045d740b5823a046c6d980b5013538061648cfe9bff03f46fec11d1bf7046c05a84769a2714c41a888870e19046607e811889670ebc4dd899d08ca0f1c2554119949e11c41e984b30926125427583f30a9a05d408c4ad795ae14c4689888706a22b6a6fcc32315b537de65a8dd79bae211260ccc1911bd1e7e34a879e908f211c37a4df583c608dc15c82bb01351f76233839d0fba2c7a3ecc4670bf236fc4e98811073a1f626dfc5f9163e274a562cac517e125662fc8aad12b236fa6f9ca671b7d31362848c4c976b20543ff882f176a1fba547c173151e0dd26f8c329064a2322622caad126631144e04def97e20f1c42e87c3178137b620189ca9ad707940fa801c80f735ac4eb4065876601ec0324deb8e561dd41084841949221026f4cae11bce37a416d81e503ea20ba6f4c54106de289c42c8bf11bb634ac4b54de785b637960f281f50ffd378e0bb89e49bc32b84552816b13c92b165628b749bbf1ff45294ddd8d461a8457189c09b1f1b446c74ddb96b20de40b548418fc6283c251868b0d1e1c6c42085b4833b01846ea8117033a026a6eccd051339375e5248c129b9b1a7c35289389b8b176c1e38dc49a07351449a4cbb9b9a375c6e4453d90de248c4948927119224bc1e385db032637143628c83106620f432b86590fc61ff4681853d0322025c65d4dd78602249c490892f078e176c6e28bf09bab019c6e9c1a1022d3746180892c9b9f215c2bb874c9b9b15046dc4b818b961b144198a491b9a2f245c04dcd8b961b144198a490ca21c722d7c7f50ff21f8c5248a3f09461c742d786c49b970c0449a4ce999d2208a6e4c935060227826bdcd7b10b9371e47c830713ad321e0c98c869b8b217442c87c3147e128c33e86c49b872a940b54dc18d5a2772569c6e715a52566682895884470c6c1768295044536fe68289929b7b096430d4dbb91ba0f1c4684db9860224ba6dac5310dce0d2456d4db386e20bac14a831a950f010c5434c1d8c7e3072466c8cd124136be19988c69b5b14840ab4da78b1234041ca4da584360bc407a80fd02fa0bb46a582d905b60d0c0f281f506ea367e1ca8d95853e24fa6c9c5411b1f064c19d8c869b1717a43624d6b860224c26b4c7fd162935964978927019e2bbc1de87f9126628fc5aa4b3984360cdc194890312422ce41788d4b005a03d402f88149ac7086c1998331119a231c1788b391a9600b407a805f0fdd356e2a087e306de350607582f09a6f086c5818a80832306446b44d25830a063c39a4cab868e2f5a5e0c541195511062208bc0808300f40208b631111344e4898bf1120d33fe180830711c933a6180881495732ae449c83391205331e472833512012b265648921064e240a5bcc39d150a281c5bc8b04998306242af492b98e224ac49c488391062392652c32302ee0d341a1891b12d20a945358bf0811f023c0b98117006201b2627cd2b05b60dd40188c4e993f1154656414386460e743568343069a0f3448a835f0c562884406880b0f5e1e2439f838504d6050c2444b6185b20d341a183cd06be2d840758c9911ee244c43689ca993315045ef8a290f912d8616c8343069a0b6c17882ef0442087c1ba820302e62d82647c8090b31313e047806c989b2c2c05287f9162925ce2e285c70b0e25ca597c6d1165d25664ca895911a131164e588db12b315044ac4c3591ee23d44628bb58a822dbe35889588c1b23dc0b588f48abb23dc47788f512020d441a488e3079a05845b78bf111f6215c5428a20862f027404d413188ce215c42e8a070f862ed2088c8f711ea119c358854111de219c47588f108aa04446238131079a1b74160832506be2fc442f885710ba1e843a687fd061e0c443068aef0aba057c0cc8d8a826323dc2a08455188e23d435884670e66219c47588f10dce352c028847d11c630d419882ad06b60dc404d809d02620e140c4875519422a0442e885b0ffa1dac2ae86730c9e2f3a088c5cb022236c2098c5410f4a1eb452487fd15021c7457786d90db6195462140878262352c043809b062e08841764c438312299223ec6e7010e01f40d080b70dce2d5c0a985210a6604cc23e87b3176e004261ac6e718d223cc176831b026a319c23e8bb6983324dc4e28ab312b3119c4ac4c058266054a5f5c1e503ea208a5f4c2db03ea353a223c47901fe111c0684be78a3e14bc5c14bcb843616240f28bd0976f1b8c64c4a9d8b122a725d8c6bb1379044e00b8112975b1aec46b4bab8d761ffa5b6c9a316d92e7e09980d0971f018411b495981ca25625afc52d15b909fe321827e95bb004400d8adc93471acc4d14b5d877212525a7cd95104514d62178534969b1af44a94b498d72278a592c121162312540198d4e96131aec4e84af381ee047256ec01910492b4e1a387089583017c15d8add10452aae2988498953b087c2e24837842620da03dc1f900f600e243dca4d10f52a3e04881a6951b2a3425d84cf13292a364de84c313252a2602e812080d301a453c4a8780d2026a53cc1a1024129d61598c8e9347268c53a86bd12a129d652c8ccd19e9296635c86bd129d279e35e86bb1291268e17f89a313ce) (ReplayFast.packedGroup 6 0x2bc2f885f7016a028c2a08a8110be21743d787fd01be064c194838501da0acc47a40ed8976294a06fc8d50ade2372051c0a311ed02d636680fd085a0bbc1fa8a8f023d02be026800710a60f341af86dd15c202bc5e38dff151a037c2a08a8110ba1ff405a8a8d15c223545b088d081bf2a344de8b61132902be1af86dd07a610b46ce8a8d01461504540885d0f861ff405780b58326294c2b18455132502be46a8dbb1781028e1af89cd11ae2f24041c2b303260ca453540518fc610e4420403388e6124a003c04d0d961c9402680a30d9a172c23f86ef023202d4478886711ca23dc2a0800704fa130c22a8c4700a20f3444186dd06be0b045ef885f10ba1e843fe831115de332409184e5030606240cc819309ee1d3c46287b11556055c28b812102aa0d4420d8033015e020a028c04d023223dc2a086cd0b9609f422a8c4709860f2c43388eb11e21b9c02888c503260ccc57787f510021fdc3f18a490f5e2a14027835b05da0bbc2de80eb08221a72027c6af0e3a1c6c1c2864f0d121a2c36d8667056e12942c785910736073453280ed1a11001e02680a3016a046447b88e510ce23ac36685cb05c2367447e85f70ca223ec3578577000e0f3444186dd06be0b045ef885f10ae216c3d08a850e9a1d5c1878d5d08de341c14381b304221dd43bf872b049e0774608400791fa013436681191b3a17dc47d85770d5e23dc2a085cb0dce157430288c50f4a1fd4401881d03260ccc6ae88e3068e013c111835b06e60e1454380df000e163c22786c081bf1874336866f01bd02d602680a302321b342e5855b0b5a2f1c17e892f187e1f3449985410986115405a89ff10ba216c3fe876b15de19d40c9861d0c5623246898902816b16b43668c3f08aa046449784c3178e24cc2e586e700a223240c98aef0ff61dac53a86750c9a18743158903068e037c28e852d1706161c6de40518692352c37386cd0be22f1c2988aab00a2124c56680df016a11cc2188dab077e0ba430a80108ab71b3417e8935125e1f346a285410bee24cc2ce83cd13fe1b741af885f146a1ebc30e862b1206344c4648df10ab5167636689351a8a17dc49986510f9a24bc2e586e70aba23240c9859d0c0a1e9440e83850ce20d6c3158223068e240a302c651141e29246838c6514ed167649a8d450aba232437386cd0bee24cc32887cd125e21c42e58323066e088c481835b06e20dcc53b8a8710b61d5c3b58d070ce219cc103861d089e0bc438683fb01ea2bb41d88ad9071d15766a586e706920144034822306e2026a23ec6e7069214c4555859d0e1904664c8811882230acc69e40a3809a2d1c02686ef0d9a028c47288f508fa17c413e84cf15ce033c61a855d022111f647a86cd11fa11f447b8d9d0bee299c47d447d91fa1b346e1842d079a0f141e98bc90bee216c53188fa8147013436685cb15b616b45e385f1155a0bf44378923125221c44968c3f0f9a24cc1ce84cf10da11544818ae7125e15042338733195a311c28484f911920d4423e83cd13fe0d7c42b885d0eca2a143c587fd0c0a0fbc051856295cf03f42168cf905e1028e0518c4295b71b3417e8935125a2b6c4978d450bee299c4994adb926a1b346e1842d079a0f141e98bc90bee216c4998a638eae2c722b7ca6711b510b607e856e809b01346e3425f86a214c44438ada809b013421689e111fe2ebc6ff89cf183e0b6c16c8323194a279412f896906be2f7c42f88570f5e28446eb891b069632e446f8ae713b9097e6ff89cf05b232944f2832305b634ac19f88df1236064c28682a5190e0e141ad82ef05da03d4110821f104600dc24c8a7d02de298c12f8320990f1e9c5088e04983f37fc4e78541138a307c46f81930a1212ec233855f0fea1f8c52484a517e203ac4b482ef10a60d6c6db89e4983f37845f9cdff139d2ebe2168c1e8c1b1a8c352892c885b013418388fd19fe37fc6a588f70a8213145d789010da21a7c21682db05b20c8c64388c506820d2c47488e317e2215c5088b87154e13dc47d849909260ee40f68475071d10b636888f70a8223d4306850708592ebe6ff88f70a82352c4298ae111d20b6c46286dd06be2fc40c9885d18561f0c27b850911ea1264249803708ca11d41c784a501d633f24ffcbf312410cbe19f891c809b01346e34097812e27fc532404d975e36cc02688ff12d20d7c2d68119139e2fc442f88570f5e28443dd82d905b60c8c65289e51bae246c1a581fd11be2774353832e9baf0a945ba838513ba060c10081ed023603d44114ca595c232940c988de919b0ca4466404d9b662ebc2d68dd7023233fc16c8323060e23a447b890117e21504262869f10ae21646e28a11147e23bc01086c50c3a172c2e7804d11f5375e6d98baf0b5a046467f8ae105b6071c18388e911ee231436e835f17e2150426281931856215c6e284f7150a23bc24c8397075e2a6447d4db39bfe36cc4e785411c02279460f82d91a560c8c19f88df123614346eb8e058c5e0ff26ebc6d11bad37de6fb88de9c0336cc47f88530f7536ce6ff8db3060e23dc4808541098a1b4434f8cff05b234ac1918c871189370e07e856f15f60bc417783d3043a0dcc543811c9a1f0d0c16b4baf975e37fc6878e01126e27144f28dc3139d38067018dff19fe0c1c47b8dc31201343e18089c513ca10dc4e74baf975e))) (q (q (ReplayFast.packedGroup 6 0x1ee0038dff00ca352c665809f01d603e404d8d85079a0d7c36681030b9601ec4e689bd132a0e7422a8bc917720fba04fc4770235025e0038dff00ca352c6658189013e08143658abf19a60484081872503421abc5a1809b08ca085c6c28097079a130c36e82c117e2373c4cd4205957e2a3204fc007031237fc0328d4b1996027c3658abf0232334c09080eb0e4a06845a1809b08ca085c6c28097079a15045158bf0813f001c0328abf000e01946a58dff023a03e407581891996027c53c809a813f085c6c283cd06be025c03dc54117e2326442e89c30f8601ea04bc9cd1bda37d415c8ba30ffd01ee3e4809e80cb01ec04b800700ca226c49b89e50d561b4419a820504360a0c17889cf01f210dc69b89c510ae28441398b8709ee1264566893f049a1f6c06783f3047e1f1c090424d877a2d02102c9e5066a1b4435589e11bfe0f544e785411bee279421b89c50da21aac08c80f5040a130c4ce806b049a053c5a0887904e508164f2811901d6150444d82050242019c035899d09e60f1c1ad84a9145236da102c9e5023203e40758437138a150419a86d10d56226c0c181a114ae026c27b8d85093225a45f8885710ba28443e1827309662d02032c097000e37340328283040a36e42a084c506dd08161fb811901d6081410d8dcd1b7215041e088330d8a0c042e589390da234dc42e87c3094a12a423283c50b8a124c2c38be687ef27e46dc85410b4603ac180892d12721f245148dda80cb025c6ff8065040a36e42a08dcd06df0c044648d8f127101966ff8065040b13146dc4065812e37fc0038d4b023203e4032806700d6026c6c28cba80cb046407c8dcd0242068404d8d85197601944f986c51066292418089fe8233046c6ea84768167176c1e38118812f02cc00380971a960a0c10d836f126e273c46f8d630a82064c10283f70986267403585f505da08fc21cc52b02410fde4e7854104360bc407583c10f4a1fd4176855f09ee086c17880f906b60e1415083f700ce026c5668d9487ef086c11f85f515de26721e0c5410fc62924252868b1a6d0ec610d85ef16962ada1b7c0071a960a0c6dc8541060223240c98b3904360bc40be82ed01ea0dbc0308067102a026c2c48d9486df086c176835b05e203d42628d650bea2adc11f8b4b054224cc1c28a0d16a902ce00380971a960a0c10d86ef027a0dbc17889cf01d603e41d889c5016636d4566893f14ba0bb21d8c5410436119c25d84a5144e21645f88969076200b21b7c21b06de14c4566893f02fa0bb414f809b0763019c53c436f843627e4180892f125a356c2a0846710660dbc5aa893286df086c51e82978c9a32c2141c21b01fa10b45898a9b13da0e4212fc06b049b0ebc2fd83fe829f226c4ee85fb07fe20dc0a7414393b617ec1ff883707661fca091c5db0245027e25483c71325025e04b8dff013e24dc49a892f0d42173c26286c501571814419409f800e025c04f806b028637fc12f8d4b0d5e0c044f089cf11be15dc14b80eb01ea03e4055824d014e1b741608bf110ae216c3a68757093a2c72126c6e70e4e18144018d5d12360d1c569863b116902ae19981930a8215dc44c8989136a1abc1b780a70dba0d7c1608bf11856217c42b885d0a1613f43d7878f0f421d343fe838506221cec2378563024a050414180ab14ca0b543a7824d03ba1caa1b7cd85013631ec302820710062b046ae891a852f01ac08e425f8b1a2ab40cc8541040a372c4fc83010b9e1b1449688c91bbe20f2102c9c5097630620a1c007013e01ac04b858d1a9606246ff81430a622aac12f806919a604842498887159a0ec41d5809b030611cc3d982171b0a13cc00d8bd115920d6c2958297053e071c102861b0b9618741b78937126a24bc35084c517010dbe55583970d5e1664401880d14921ebc56b819d855a0e120a1c06b031216345568143126e24d4497892d13f2173c2a086c510661f8c6ad836f0426085c075819d1029050e18089e1139e299c4e2409f812e0f4c216809f126e24d4493892f13fa1a842e78123878e150408cc1230d89025e0038d4b0232025c6ff83d5028602f603585fb106e10041ff83b3152e03d408f80bd08ed064607e811c812f0f4c21681990782150449b886f124624a449a8927119227f42ed83c71b8a064c29e8c8300a219e432b86590fea1c6c0c88365012d0f061808dd913c106666dc89ce8233001c6a581190286019603581890bf620dc54b8dff07aa01920c4c0f50239050e4ee83011265048e028883282330f4c216809f1a0502d64ce89c51bde25a204fc09f1b923414558409f8602273a026c3c11231001e0268007168d023604f876c800f001c47c804d0d9a02d457080af11b226fc4298963011a2f1c2f88dff13a6265c4e48467097a046452d891482332b8446c82b303a2050c16c408d86520d7c36e82b30b9622344d489d50ca22f242d0885f10ba216c3d787c30eae1dac1c28673031e0614210811907ae17dc22e89d30fa6341c104808c82332754328888d12fa265c1e9842d1392119c25e83c7094632f42d8857d172502d66aa8007809a1b2c003872481470cfc0fd81e91a9e11d43764007809a001c05180af95c2352c3668c7f10a60b6c24c8493006e11d41c981b902fa0bb41ba8a8f012204841fb806c814701340038ae10d9a214c1e686dd06be) (ReplayFast.packedGroup 6 0xacc42983cd0652059c277c6dd127a21cc1c287a50f5a29243fe8bdb0e320da44a7864f178a261c644894086ef001c5a38cf5123e0ddc429816686ef14240c98377129e2f1c366894d0be21ab44a084cf08aa0e74615868b19590dde0c982b30ca21c7442f87af070a0ca46b8431f869e0d44481425585ea13ba0a9c6e7069204cc634831f04b209541bb815302ae020429080188a2f28a438e450b8266361c00c44fd8dce0d245eb85210a6601fc0ff8af9002113be1e080071196001c1818ae1168d0e06368838106f2349a1c0c6d116b230ac42b8381187903b62a080ec87ff29fc01b83fe89c71b744b444c383da080441144b38a3a234a24ec8cb05ea231221cc141090510b647c80071b51100e36e8d70840b07b41024035806a0efa1fbc42909c630b21f9c6a902610f060038225844a0ef617a830712a102d607b80b486ef05cc1bb40e98e621d6407443b3826a36b21d6c3a317250e46054876c86df071c2ca41318a82141c0988db685070a0c4a442bf8c7e2b4a141c94f1a0a2502126c07f02ba054c01c84ef0a6908ce10081ed0fd10816100881a82cf0d841af893a82470e7454c40df9b82271205ec9510d46251a05ac479173d02c66a780370929010e1fa83d2803b113c0b34007800e00740278043157e332c66686cd07a61b2c21687250206324c57080b113aa26fc4cb89c9122a36fc3158811150a2192058c5cb151a0134058854101be37cc4e1899b0d5a119c284839d193d02c64e689bd132a019632884550c560632027c0ab031201ea021c01d000e0194021806100ce02ac0278dff043613cc178817d005a03d404d8bcb1b3d02ae035806100860b6c0f281f70c12353a027c00700ca019c027808b81ea027a027c00700ca01ac1e9842d00960074571804f13ae27544df89971392274c4fc86a10b9e0f1c1ce86c507d61d4441d404f80d6019c0308043151a379c027808b13c202d441182130059022e2a08a8d0d42022c4e180b31325022e54684f306b6022c3f98213153600b40758c9912cd022e2338541151a16bc05980ed0f8a234454d80eb1bd1013e02789da80cb0074003818900f601946a5808b0bea112c55b81e503ea0e42045c21b05da06240558d6b011502ae10d8dff019e112c2e582f101d60bb40c483b100f6307c54680ab078220cc36286a30d422702055cde5011710e411b407b823a0b6c680804503ca2d9c1c78494808f06241ff8a7f0ef220dc1d98047071d019603d8007003a06246a58dff07aa02f403289d313ae27546b585d50ca227e46ee86c5106620ec5078a490ed6341c5e4820712c608dc01682a1057619c4315891480cb0f540c480650a8202c405589e10286270c0458b548163131425d89c4815715040588a67138a37740558b96816327744e08ddd13e6119c3288b97196220cc1038a0f149216cc3448c12811720f451f87fd1a6603b404540978d5a2c1a03dc3d3085a01ec4eb89d5137e265c4e489f90bb61a8c1e386c510661f8c5508b6280f7001c1e9842d003a2a34571810300f615046f989e11386266c3508467073a115465685090a0e022e46e8ae113c501ee4e789cd0b9e15dc54689cf137a2654350839d0d8a20d45428d470b2901960c48de6809f2a344ee89c1139626643518122803b001c0328ccd1a96013c4ea8a2d13920074033806b132e1b341198dbf102621645e4802d12c500760038065199a013c51689c91262332c4e986af13aa352c03d86cb0d9a2afc2e589970e4a36fc201881310b22f244b18549012e022c0c4801c8117334c0454097868e1b9c4c1407b937e01ec55f899680f7333451689c91996274c35789d5097a2a8c36682d10fb1013e027800700ca28b455f8d02809f001c0328d4b1996013c030806700d601ec3668233046a0bc407a80f90136353c6c2869b17a20e4a03dc065000e013c03583d3085a019c030807b1a96332c5468c45012e03ac07a80f9176a026c57e8d8506b60f34366820512b232644e1409785e208cc366404f80f6001c0328d4b1996013c36586cd157e37fc2e581030e4a047435780f501f2025c261899b0806022c12687c4812f332c55f86cd0206172c4e68ded0506022e328857703e204840d380bb0162017c01c8207072e341c4088813150a21642c78bc90c3a0afc1e6404f80f6001c0328d4b199608a404586cb0d9a2afc6ff85cb02061c94357811d01d603d407c80970a82013c1b783ad11ba1fcc22a81930666084c57e85631bea0d6c4008d1f16310dbe6828c7b08061f141038df4809f332c55f86cd0b96040c357811d01ea03e404b854101d61b2c11481210306069c1b78895130a26c41d689a708aa2bbc62387f510021fdc3f18a490f5e2a142528bf1009e11941e6835b09261b9c576870506390dbe63d8403040e017a04bc10311ae26944448979139a26546f6809705071ffc126c2131be9025e22a86510aee064c0f88121034e0274058805f0072081c1cb8d071022205c5078a850ffa20742c78aef1402335c339861f0a860a8c532408b80f6001c0328a2d07aa025c56785fd0115025e0038065199601ec5168c450d9a025c102c8d7137a26540c98c4c812f15044ac89c316de237203dc065000e37fc04b804b00ce01ac1028a8d00f50816035806700c2352c66586cd0232353c119823501ea1a6c1c9802d17a1)) (q (ReplayFast.packedGroup 6 0xb64481431f98b234ac55c42478002011417980f18106001c4a985070d520b6448f8449170e212c05280f11196332c4a68b0b048d03c6003808305b2247c07884cf048f09fc4a040f1800e020c07889530892091c13fc725159d091e00380830d52141c5c3884b014a332c4a68941073a120c23282470a760e02123ca190961068640380a5192a120a0bdc2d9125d03ee16c893881e3254c4a4843702d6247c6958c58808b001c0224077908a21444278a490f5e1ff438c856307090116022895106020b6448f404585b227ba000c077008a0d84041800101e20c8c66689c305e624b41a78343069a23541e68d210326162a078c077008a0b64179892c81db01ac2fe8b3d080210ac05fc463012202fc68883f8808b0004041807706c203c402284cf199a0bcc0bd8343069a0f3436e8abf0d9a332c4cd890d0b96266432882ad00cb18ac3a4404581e20c8c03b836101060004022819305e6333403280ed08060d0c1a68541079a244c4e682ad0b1503b649780ed126901961b0819305e61424191849b157e03ec3668ccb08060d0c1a685cb0a7e150c1e686dd00ca266c4868999031b0ab40b6c62b0b410196284819306c21584484886b02d90116078807706c2020c0008ccd008a0f54179806511ae232446e83430fe20ab468283cd18f2234464c818300d632a2032c34f0692063449783cd00d617f459e8c99080203ac2158dd308c50116041800100ee03c46668abf0d9a332c2e582f3008a234446488dd11b601943f84045869e011449a418d919224bc493831f069227fc42e885b0f861dac5e083c7126a058449981818bc218ac22a88ec81e301dc000808301e2133c17982d902f72afc49340f185b201dc1b08001010603c40c9850905e6333407d40ed94ee29a407640fb957e332c4938aad12662c541ce87f50fee29245038b651b3103c603b83610106000466683b3126a232402283d5125e340c2a08a7700d617f459e885d08021f0c21584630f92068465440458ca224a4491886f10e22afc0a986cd1996249c2e58aad126611540c6839d0aee18ac30f8629120601140bd83cd102a1b741618bc90356215c42e8a8518661d343c5859508d20fbc3e880250e6d01163668a1701e203ec02281530dde0f0c0bd839308262f920bdc1f104fd03c637384b5096e05ec0c088f2800301dc27c807701060d842ce82f915c20b6446f832306860d340c98969123616bc25d84cf133a0ab41c287a50f220002056caf317d500064e782c30dba064c44c8989136a0d84084879b14920cb439d836b0e361c640938245048e155c32685bd040e0d9c078875b0eba1cac3a9807300020aac05687ad070916f66708bc313c116be0c982d906460d842d782d906461e940ce45af8a121b741b0819318560b0c3cd873b048a092c2a1853f1132262415683850f5a1ff44c385648b3b27bc03b45938a8633022b1c565050a2a4a27cc2f9138913be3d687fd1919117e35880d9186d111622284430e390eee27c8c2c87670bcc03b416586920eca03bc083000e251c2b18077123e214c59b83cd02ce0594156856e82cb0ca42848193070a1e94524816506d613ba03bc5630106001c4a38077120a332c4a681d900062afc4a040038c560ab40018a2080ef158c0418007128e332c4a680771196064c2848abf12822c2c52a8c8c82a711e407b86cd142e12d203bc0070106158c665894d128e21d4377815308be09fc40d81ab00ee0f340b382c10dba1ac44a1893d10e62afc36689410b9617cc22a894f0ca22f6c2bb818d10ae30cc30f8629150a1d346be8b9484ff0d44665806100fe334c09080390342026c55f82b904fe0eea22fc1f103c6206a0a9c00701062df40a983cd02ce1b7422f894917aa150425d8c9910ba03ac3fe811d023601ac0c18aef1281117e07b86cd142e117a2b1c007128e020c4a880bd085a247c2b1856f992624122b1c4d1166e14244298167166e064c49d86dd06520ab41c287a50f521eb45248a3f0ffa1c6436286690ac910b6003842c8ac30ab41c28d690f59157e0f281f5103510b618089508107020c21643c18b2619ec2cc43b7819e171a092c47504660b6a041c083168e0f02066c0cd068a1a64239847507260c6c1db82590021020e1e08125000e020c473836119ea23942ae885311ee0f345f8885f0f5e2b84462819306520e141568a5b11c5020e1e080070abe0bd4181894910a60f340b38ae117e2020c465455f8782049400383030abb2824365455b968614c434c872717f914d64a8869f12a5116e16486ab1b9a279212ac72715a504961e0800704aa239c29a8cf511ca2d1c47a850903260d8443388eb024a14ec29f85430a8223dc36685cb10a60f3416186dd065205b4477827d17b223f447d8bdb0d5a15dc42b885b0e9a1d5c2328b1d078a12c20b6c6dd05860d842678455191a1fd440087f90f3629243d787c10e762f0c38c8369070a182c15b877b12162552092c8f50a12064c1b0886711e2100c25d84cf11de1b345e28bd90b9623f447d86510aee1c7442e885b0ffa1d5c2b08b1d1a0e0f243de820f08b60b943aa816d024a35c2201c5090326100c6154535878214d45a3453d995e328438c453584aa231429a8ae111c914d60038cf486ef018c01c425585ea09541e08007128e0ddc29f8543168e14240c98cf5123e) (ReplayFast.packedGroup 6 0x3b6000817f00062aec17f88bb11862af43688507170e21145248bc305fa22fc06dcccd1145000e00180d98002101c45b40038002074c17f800280fb14142298564804b150c657400382fe000445988ad10c2000c1ad836106be0d941b188a9079a305455f837b06fa2e741768d851162081c10d8455117e194468285d7117219cc5d2881d104e026c50787fd013a16cc64687550afa2f3a001c13502fe00040018c15157e22c406d83510002305455f88b108aa133c43088ad11661ac403e88ab0582096442f885710ba21643c78a070f1603b445e839d0bc233bc1f7862901b2117c30f802505a207346078a0481b30e7454284cf0d620b5407380d90b2a0eec5bc40ed83e609b206dc4cf0d62228466680db0326142445f8c8d0fea1fdc5248a07166a2f0a03ec001182a03b403e42598dba0962136c63f0bf2169464b85830a66148456e42599786095666688be80070004452817f182a2afc00188a503b206a2001c8b1000606a666588bc826b05fc000813482cb190c386413586460ccc4508331114a0c941e68135117a1b9c60a8abf06fe03b4458870d099e11542f0861d087504d637386ef07862f5c27e85330a42142c412407d8dce1c34321863b15ba04d40b2815b00fa09b40d481730631074e17f88ba82ff000418082ff118105d63a782a3195e19c2076c6ef07861b9c29985210a162b74412863b04b22dea05fc60d1565011626f8b85116d00060008045000e252c17c8b4713ad02ee3ce873a816b19445078a4915690116000800712960d840418045143233344ea80ed132e175c05a893110a60b645718963069a274c36e818d122902d6003800105e6252a022c001000e252c17c89d6800300040418007008a02d405d8b47154a02fc0ba817f06c20be444d89cf1aa636dc4dd89b710ad05fe34f86a715c627720bac2f913c902fe43a895312a214d44a489f51aa6150424984f7070102ee238849509260a0c21782d902a214dc275831e816b02d436580450e4902d600380bb03a502ae05a81d2808b0004041800702fe01146668a19018e02fc681807b815601ec23a8284808b05fc0008083000e011413f825506c205d442982f90ab6273c46f82d912d2064c1a68bf11236217c3d7819c82eb11c4249851d050605d418fcb77056b02ac03d417582ea1532142c2db03ee2fa2141c0ab024109564a88853166e059c49d81930dba0a0c4a489f517aa150412a885d185601ac08e87c309ee03ac208849285070a0c035811d01ee01ea141c471092613dc429893b0dba2cdc0c981671282136c615853b16ee157c16f834d0ac2241213fc00702fe074a022c32305b20c8c13f88c9119a0cdc37389031bf214742968045170509fe393853114961c3c34c86e50dc6210c16c8b8284ab247c4a4894110a6150459b893b032609366bd8bf082ff000404180070176333450c80c7017e0bcc14140bf80d617f459e8401075602fa063ca19143e293c0bf854d0a3a2b5205dc2f30859011631d825480030114003894700020be45a389c4808b01140008b46808b01140008083000e0c8c05a80bb09761344267895113ca273c49b899d06c2141c354806b170e02b4422885114921ebc5ac8559070a0a8412085cb0bea17ec4f08b4112f502ee05a8323021a031c05d86a90646141c5c3884514920d845ac853f0da21c6442787fd0b26212c0528c2110a21ebc13f836100d61aa41918507170e21443d7824d05f2246c1568c6f070902ee03586a90a0e2e1c4258a3f02d621d44a88949123e1b141c085cb0a762ddc2af8241047a0a3c034812119a602ec0d3406980d2334c04d424785f22522063c10d0a0e1aa41918b87109e1ff42c9884b014a30843688845149221443d7824706c22d6438c853f018e093413fc193070a159417c828511322a4a126c2f913de0d2c46f40c78d520c8c2838b8706c221443d789ef018e064c17c8385055a246a063c6a90646141c5c3884514920d845ac853f109e1ff42c986d10f6e212c052879b05f222644ce891b11be115c1a0896905861cec18882450496031a123c10d0d520c8c2838b87109628fc4a88d8b128106864f78950821b2794078c2f912a502d61808aae808b020c022800101e20d8405a84bb099e0bcc07d817b0da2141c35481a103260cec65a884510a229243d78b59070a14ec1508b77048e043403585fd0ec62b0c68a81f1152d04364938a83021a1f12123cabf026e24320d0c0830342194c13f89268343068407d86d106c20d2418f8b87108a29245ac8559026d02d6000804501e20d8412380fb0da2141c35480b503260cec65a884510a2213c52487af0ffa1c641c2866b0ac902d60418001008a091c07d85070da203c41b081a1016a05ec2a0816b07e630ac62c831f03061d2c49380e980d6048205ac083008a000413f8247010600040228ccb034203a43298933125203ec35485070da203c41b080b5124e0f3462c839d05862e1c59486e1108a212c1c087f710ae1e6c05285430e321cec18882890c1621bc4938457018f1b7c1b680c7184902d666580fb0e9602d405b89271266205403081f1049a060c66682b5126903a604181a104fe03a20d0c2d9119103a61a48ccb01f61aa42838109063e2e1c42582d90a0e1aa40528c2110de249c499839d160a18cc24181a108d600ac0e580e88693))))) (q (q (q (ReplayFast.packedGroup 6 0x1b44354837906c234ac46585130dea21444258789100e0b6c0e3827f86c2059c1de8d2b1196250c439837906f60d941b1835f0d9a172c317897b148e0a9c134894f0c9e1d3c2f6877f0506253201dc03b05b1012e5f588fe8077007c368816b06f20dec1b2836306c20d7c1ad802505b600ec025423391d20d04462414981ea0bac568822f00b3113408b404b8d5209fc16482ef05da03d40dc8059025a012c0a48341190a23a20a4c8c503ea1fba096c1f70465012e354812d0a261bd44258a3f0d8a21143f182ef01fa03ac0e380ff0096052202cc9b500b109fe0e382c90d860f341778d2b061603d407f8795118a219c47882330ea6012e41880710f0d00ee36886a906f20dec1b2836306be0d6c012830712d20d0402588df0a261bd4428884b0f121df440389b505de0bb407a82070372208c100803b13b9012e5ce86a904c20bbc17680eb01fa03d432486cd0b961b2c0dc82070452071c42288510fc61df4116804b024215b4226822104a22f6410087c50ffe1fcc25e8b8a84a3080c2ff803707f503fe5ce80fe8293010447b88fb16c6173c2f28440825b0bbc07e8b9d097e23dc07fc4f300ce06940904059973a226447f830b09e61e5404e87528077316c31980710bc607443128515045a09a4128803b1851007e36886a902d60de41b0835f06b622ac45482d90682228428986f51096201c16d81c7003e01dc46088a303ee22f4319827e803f0b6c0e383790d521b441af88ab02d60b641a088a10a261bd4425880706c222a41bd837d06b60bb410381b9003e228c55f81f71162288445e401f86b60d8445482ef01d6071c35486d10a261bd442580a510a21df442287e304c208a400f8825040603fc5ec88b91162119c25e8483094e0f6c1ee822c803f071c35486d10a261bd442580a510a21df43c48741116622b4430836506c60d7c00f8201117a316c319807104d22fe43a787470ec2016406b872d0af606dc2404059829204b4366848b0b960e7402c822c825b139c235812c85071454128427f900a2c5c45f416b86be05ac16c825912d60d34483425986860cba0bfc16710a6254a0b5c36106be0b6408a816b02ce0cfc482416b86be05ac4b48907060e23a40b8c1ef05b505ae36886a906f20dec1ad8025067e0d0446385130dea212c51f816b12360c1c4718b01122612fc36282db03ee177c48b416b8d521b4428986f510a21df45ce82ef05da03d436682070b960b6c0e380d1037208b43e7804b0402048448b844d1a7a088448c411591560cfc45240d181a207bc0f281f50f9d034647181fb03d21fa2012c025000211fc001893101a2045447c832311760c244eb8abf132e05ac156817113b235cc1a1834f079a2fb466686dd1a5105c637786a90c5e1c940108c9114da212c403886482d7135c48a8c23069a0cfc4ec8725079a29b461d839d13a504d60e382d6825f062c09b4115804a11fc00182d9126103460128001060a22ea002c1ed0009020609981711ace0344040869908f6142a085c35f01db071c069c07d1a1e22ac184896880fb230c18489e480ef0c1418388c0804b11fc03b8025168d01de0128003000201f403b835b06c20d7c1be837901da134c1848305136a262444c89e512a225a447f86d10a0e1aa40858a57170e273c38a88451096213c5d282ed15fa361450780a50ffa1364103821b128a034c2b2809d13c2007c5fc872d0f7215fc2dc85b307c20f22076c8c3118222a428386a9170a0c1c5c388a3109628fc17686c50436175445f407780ee03b40cb830913ca1b44354813681db01dc00088c311821b443548339060e0be40b588a3115222e409b819311420b641a082db01b211e458980ff01a2085c177812f06e901de07684d3032e0c2418289891132279436885070d5230ac29f8543022a01dc4b4411592361d2c47f40ed8002230c46088a50a0e1aa45c283070702228c29f854303de03b40c98b31114103b645186a90a0e1b444528861115a1d2c4558077865601dc5c340dd86820b7a03eca61114d00960768135004a01f406e818b1ae60c1447c8c93199a24544ea82ad066e0e143d28a4917b635c206ec025026a2b8446c407d804a03b401ec30913ad009609a80ed09a6065c0bf834d068600f41e686dd06be01f406e85091856110c29f8305004a238c55f8ccd121a246458a8a69178501f61a183cd06be1b741a78323032e1fc418288c5199a23741568bcc807b04d40bf8343069a0d3c076819709a600f406e850906120c144da817712d2246c36e8c2b0a7e009202dc2db03ea07945f5894501fe11e458980d1053635b201ec30911bd009619486dd09a6065c2848259055a15841c287a50f4e1ea43d68a49091a281c3af87fd06d2052c242807d00e601c41c3802500b600f408a426d8e06239a12cc5430b2630ac3fb8a070369074e222853c839b214c4b441b58cf22cd20bfc2d9026b000c4988ced01db000c00088a701da23046b988bb026a228c5708abf05b222844588323069a064c28484cf0ac2229209ac8530dde06d2076c0010006229c45d8b85060e0be445188a910a60b6416d88ab069e036436e835f1142064c2848c2b0a8235bc45c40d983ca07d441240258e32009438d400381b2000c0bf80ed06b60d8417f8725000222ec46188a90a0e30545368c91117a0bb445f820718bd) (q (ReplayFast.packedGroup 6 0x31427b81b4844700944b789b9131a22745e1885d10b61f0c3ab876b044609266ff89d084470acc25e83c7026a151c65e814a84131b4400f8029004a1b342e586c305920b842a886511786217c42b885b0f5e28443ab876b0a1e088c2d088390ce61884104822b154a1aa437a838509fe02a4394422b87120e342d842238a1e1aa41bf82b30dea1b4c47588f1061613fc3cc87d084131b445e1885b0ed6194436685cb0b4219cc317844f154a21743e188571422217c3d786d10d52009437a838509ee144c0c185710a7604d46ff817f91ae1b1c489413588ce12f438040e5804a1b342e5896f0b5a15442c686ad0bfe0f5c072889d131a26e448082b3036e247436388e105b20c8c09a817f131e07fe1d089d082ff0acc3288d4b026a263c103822b04120bb40be82750c3e18a40bf8bdb0e3a0f345c98371062d05fe42f885b0f5e1dac1c28673030a063c58d41358ca2206450788130f5e207442c83850ce219cc6068bc3031e18a422e86db17ed039636686ad0b9601de69e862706fe25ea014c02900ee23044518301114e03944618c93114a04d445f821b05da05fc45e81f70bde28f414f8d4882ff086c17880eb02fe22c42fa844b078a0f3c45c8ba716aa2da45b1417f8bbe1a8c26a86c5106a2a146a38a20826b039401488c10602229c03b88a31186324c45286a3003e00942a885d50ca20ab407688bd03ee034c16b86dd17b60c9c1a785a110be216c42c88a10c3a18c43d787570ed628fc1c286730d8a063c25f84d5116211742fd87d50b4a1ee42ba83c90b6103b6156862b0b4209d436e80ec81cb00a44608301114e01dc451801f01ca22fc10d82f101d61b4409a88b10bea112c1e283cf11722e9c5b187e3144e20cc42c8b550e3222f43268a3c826b1b4435184d50bd21b14419883514922a1438c864d147a22f43138aeb073a0f04191813481cb1b4401488c10602229c351801f0baa2f0c42b8a110da22a944bd86f50c5e144c0724029804a00a445386b102fe305419a8255157e22c42eb897b0c4e06a2014c6c305c2007c01282c9005208a455f830b11621e4c66688bf02fe22cc4568aa503731b4435485d7178625ec42b862d0c42284401184ff0de900a601288a3005205fe4b788c280531aa45528029117e2f144588bc7117a189c010884b100e351c586416b88ce2e4c25e877080532a9436886a9003e0acc5e185d90ca200a45238857115618bc5088c3101cb229436388a080532a941598ccf0bb222f44bd82b10c5e229200fc02506c2007c01480e5123e254c180896f12a1052625e8aa305a21f72072c029003e0d6c072814905d9027617580f5005e01e42a4809d03e233a20a5c3c70ca2175c60b86730ce216c421084590afa29920a4c35b029200bc5808199173a0094103821b042e03a40a5830113c2267417780eb0ca2175c124414b88fe02fc49b8935124e12fc0a540e9889a03a4017414b8166176c1e3871514761b120a4c02512de24e417e80ff1201039601288a711860c044b788c08053007c1bc837b06c200a448f830119ea254436685f9129a17cc065894e80df039418089e1133a246c03789dc81cb24d44818927126601be5538633101213c2014c01f029200a41ad802f173a00941768213042e11340378ce9014f0184090409d85d603e407a802f00f215242aa8b8f19d101be07a82ee80530d7c03c835b173a1bbc1bd802500520bbc17681c701d603f407a80f90372027401880ff024211340d1806f04420d640ff83251b2d027620a8409082631ac665821b02d61fb203cc0a7124100be3ef864080530d6c5ce837906f60d7c01283cd05de0bb407580fd01ea03e401480ff00de04840bf88e511ee01e409e802f0fd2087c10e822301361ba437580b9144633ca017c13d05de03fc5ce82ed01ea01bc09080f9005e0c7c0ae88e31736288a03cc37906b62bd4462829501ca2cbc54382d280df11340d1829515e900a61af83cd06b60bbc07c80f501fa03ac1768025173a1b44354837906f60df41b1831901fe0c9447188e510ce23c447b834508ce231428980e50dea2cbc428884b05a61d04052814b091601bc1cb8029084e01e404e809b043a0ddc3f44325840e009417e817f125e04842268221126a34f449986cd0b9617dc3288249124d0c661ad82ef01f203d407e80eb05da00945ce86a90dde0de41bd826106b2068c07f812102fe0c7c3f4821f06310c7e354805d0136088418cc8fd0d9a172c128c62f193905fe10382fd125e094440a821f043a24d4543817f124d0946103806300ba249c04d8221126a05fe2ee8651049105ae69e87f28293007c1bd835b114e0c0460a88c105da086c45f8d3d0351007e1b0801f02fe007c0b5826106be0d6c01282db063208c416c835b173a0d7c6f18307029223a464280f505d608bc02cc21700b105265ce8343120207940fa8149105908c65ce82ef05da1b2c4b780fd01ea1b340dc8231105a080401881210ada11341108250863322ac141c8531185092625e83c716c631d42db41b783a200ee3158274803f05ac1bc837b06c2009435486d1003e00ec0b38873128624f414188e705b6071c0fb855f129a030c553863310a21e1c3c4806f04d206dc4658341034630120dbc6d10d520d941b1851300e601d40388bf90e5a15ec12481b714ca11a4415428382ce) (ReplayFast.packedGroup 6 0x212c5248a3f0e32026432685cb0b810c66032847f063237fc1a8836706d7086c6a582ed05e205f407a8da7127e0a7c1ba865f1a32105c6ac436789aa1a8c44a89b1130a276c4e689e3073a1794570809911ba20d41b1ca07150a0c7a1a8c3d71bfe033c03286a30da20d4410d8d4b05e203d46d3893f0b8a19342e587190f0202621a8c6d109aa1a8c4ed89cd073a17942338099064a20d446e8a1116ea082448c431989aa0c1c351886711d623c447d839d0bca026441a8a07150a0c644808ae1118a0c7c1a4cdff11ed0c7e351846714f6120c07180d70a22140416d8c2d06dd0c6635185e5013220d45088a07073a135418383d7004a1b440ff8b75118a0c7c47181a30d1e2cc41a5848301a207ec27b80f516ae01b408b406587ae00940328dff019e0c646658ca2863337fc18c89e113ba086c1ce82ed05e205f407a83491b4a27921a4cbeb139e12f4233889b0da20c9446f8da705be0d0452e893e86331b34666896f0b96276c4f186d1154a0a266a380e480cb0f5c012806505120c644f089e510a60b6c0b584c2863325bc5e389e285130194012847f049223fc4ee89e501be37fc52d891b03a20a9457088df066e179c1ce89b5113226244e78467097a05142ca86250b321a44344863510a625a418c87d70fc21e6c52487af0e761c6438d825d05122e4a18cc5e7073a16545de848301c6035c2808c2c849325bc4f189df04920f5c4b782db038e2404159839d0d5a119c25e82d9036a0c8c47081451442247412c81fb03d220b40b5c0f505de0bc4047822106e90516406880b0f5e1cfc1c28489028a120a032c065063227846ff88ff113226241eb89cf154a0b6c26180f505e20bbc047822106ea34ac0b588de86332f1c47e83191bfe273218cc025178e261444a82db154a07b4100816b0fe6237407a81a30235019636886a9004a019447f89dd073a179c1978bf30d520f5c23384bd064a2a9418c84f718950cbe5ba863303a2323a192c6a9065d01966ff802507ae1bbc36685ff05b6071c2e586d105b22a9403281b501ca0c941e5432f8a2630e40ff43258da20394448898102d6236a0dac2db1a9634ac0d1811b024203d4018806d0dda024410f8c4f05d905ae36886a90a2607fc4228851109629243d780a516b21c6412e864f0caa05aa072c6a9073a189c5058c7280cb1aa44e58047073a189c6978c72808f1aa44e588d7073a07fc4048c72808300a400f847f01ca06d40208047060e019457186a3120237fc47b84bf10a623a4185c6dd036f2f0c3c08b9680cb11fc02383070d4616b41858dff00ca1b740db8d01144a01ac0c489f3064a12fc3628835150a0cbc16d81c701a218ac402432f8fda1f9c4b2432590a625820dbc99f00d6062468082db03ca20b2032c6a30b5a0c9464989f3036e272c48986511a460192155c337031e0aaa192c6a313be27442e781b6861711fc023830712020c5c6ff88f706161b7442988e88617173c35181b7897e1b145df8832808f16b44f2899d14b6246c0db8dff00d6340416c82ad07aa06240238343029e172c4b482658c56300a0dbc8ff036e0cbc52d891b054a2b8446f833705b6130c07a811b03062f320dbca5b123623fc15280df062e048e2e981b6808306d4014801f064a0c2c6ff8ae30d46176c04c8833141e1f8c26a82e10082099405983c702461a24199c7110b61048e2a38545078e119c35185db013220cc3f184d5094e2924222883d0f1620d454287191a72195c1e38d0105b613542ed81c703ca048c4c087ed01860d4407742ab85560e12132c6a30bb6026441987e309aa01045248445106a2a1441f87af13a2214c4e5897915c2324c44789610aee0e7454c8b0f11ae244c36e8c3303b6072c1328d390e5a34941c2430b864a08a40da80e5059200a4170801f13ca26244da830b19261e5c16c891b068625a436e8dff139e12f42eb82ad182e1684311863108090c962d683d707a606d40728029003e00941928333060e24041b1834911ed0d8e351809910660d661e380b486a31d6c3ae80230ea60e643b34333836a0394014801f13ca296c48d8ae111be23fc19285ad07ae0f4c0128333139e0d2607e88530a962e82199c651066e0a944da8899131212f41e38055182e02d43d2881d070a19c40c286310c46299465e832f90a6138a0dac0e5003e06d2192c5db0bba23fa12ec18f04b90c7e1ce83070132238c462883516622a141b7431991be246c0d18b31069607ec0f48b57104601b45b9431791f60c1c4ee42eb8d521bcc4258807147e2c3c04c89dc836b1b443548bc310ae28440ff8105036a0a545718222852b173431381348447236c48b820983de2cc20dac6d11786215c50881b5020b0ce408241ff8d520cec50d41b5836a0c1c47186c7118906d648d86c711bd04d6368897b06fe1682072c2c900520b8400f80250d8625bc07282290ad22afc665830b0f2604d44ef89d1133e351c55141358d9a172c55286a900ee26044d681b91331039601280290d9a172c4b785ad003e0394104890113be19441598bd9133e0f4c11186890dba0f3469582b111c2247409a8337036904d638e885d10b61f0c3ab813503fe16ca0dac6db0db21a2c34486511372263401282e10a762e844e884bd078e151c05a85b1101e1e943eb8817089e11441c287c30046060c253875b0ae2))) (q (q (ReplayFast.packedGroup 6 0x662004c041003a00a400f80250012352c6668059133a0196035821b0bea08fc176829104f9016623f8025199a02fc49b8d4b04360f5c17880fd0332033c23384bd18fa27741ce85e100ca016436e896901cf3614016844d011f019c090406587ae033c63e89dd0bc20e7423389b51132262410d87d71006025c241845f05a2039c58685950aea0fdc14b893e80b3292438c864d127e15d43a282cb17ea0b32004c041003a00a400f802508fe0024032899d00d6009423f80bf13c2226c49b805901fa03d40cc83d5029e119c04786dd12d203166c280e8811f1734328857711362f0c42b885b150a1d343ab8d5d05821c7c48d8969158200b2043c06b13c203f407a83d5052a053a02cc89b00b20bc2032cccb12de352c556856907aa01944cc899f052a266a032cccb0bfa01ac1ff8763047a0a3c13e402393a20a544e5400980820074014801f004a11fc043893713c202fc03289e50336023c0cc8467097a0f1c062868d0d121b6436d86dd037225a43c687a50f7e1f5c401881d0292277401183c7097a226c0128d85001211340a140c5803e12f40a54023859e121c09c4009878e119c4da8899131208a417080250aa20e7c1cc80230fa21d6c3b986510b62206440b8ce30f86151c5b180c501d603bc16a842505e200240f082ab040e0ab43a7817504c60a320dcc689141e0ccc028419b8bae27820a5c3c70ca22f0c42e885b0f861d5c5b185b701d62cca0a4c577073a362404b406588fe007404380bf13c226d444c8989126e01040148025066a023c0cc84bd00c9050e66183ea811f226c046c0fd05e2085c226811a81130d540ae4065878e119c368801f004a1544032408780820074014802508fe332c4b78aad0ad2021c49c89df13c605244e8408788fe00740208ccb155a08a4043893505ce273431384bd136609ca043c6d108fe0074012804119962ab400f8551052a24cc4488981135a272c19a8467097a0f1c032c6510bae04d460b81b9016a2f4c316876f0f4a2074422854703fe31441c286730152066a020c01d0052007c017804100ca021c5e288ee810f019401782fd178a249a032c025005e2f1c4b7840d0d5201944728cc711f620c4010884b19de12f447b8cf70d9501961eb8025005e2f1c4b7840d0d520bf46c68933073a0cbc48180651bfe24ba032c39d0da2119c25e8065064a068c4644065897a0e743688467064a2324494892310de1f340a38ce509ee0c8c638805596ae021c0ab4041803a01044d5893480830074017802512de1034354801f0082015436685f705a6249a02ac05505fa0a5447d4055852a24ca020c01d005e009401486cd0b961b2c1eb83d312de010407e8cfb1741010636886a9003e00942a8804110ce23ac4788cc711ee06e423384bd078e194409a8bc3182e1dbc05a8bd30c5a216c3d2881d108a151c3ab81ff18a2052c1c280890335010636886a905fa21bc491892f08ce12f41e38651026a015465e8bd30c5a18845c9401d8052007c23f804100ca02346ff836b011e1a8c6ff8229112a26c44c2899b07aa273403584bf0312050c2ef86c5106a20ec5038a8514221dac0e889e315c2324c46e89191a3e0c7c315801d0ce9074636881ff020a237448c80d11661023e6ff808f0436352c17682f102fa03d46d3893f053e026c666899d17d617d4678408f85f62782046c01f005201040328025011a023c18388ef11fa352c13e82db04420b74096408f811e352c5e3899d178e09f416d822105ba130a047c9e117b2266a046c01f005201040468dff00ca009404786c30d460c1c18b88ef11fa240447b8467097e352c13e82db05b20884191834d05da0bc4471829f01d603d40e882a7037a0e52153c0630242060c5aa825d855a2c6441f41d18b92170c1e285cb16d5023e032802508fe023c0b58d4b0466119c12e8989113226d406f8317133a279452d891b054a074457082d910a609f446f832312d20a0411086dd05da0bc414f80eb01ea0d4441181ab0b12309c2e483c507ea18ac090813f03061fac406838509561e9c2a285470f0a0a9a1a8c1d1054a018c0908183070a1e943d38a490f0a2a1438d85450a8e0a9c2e185750c56070a153c1d1136a22644c485cb0c561a4c153874e827f0cdc3d787a10f120e141358d25027e01cc39682c7062109765e2896f133d023e4f0896f13c5023600f80290082019401286d1011a1b0c183831711de23f46ff8d4b11ee12fc13e822105da0dc4474832b15d502360148dff003e00a40208065011e0094119816b1a961b44377855105b60b64552825d113226d418b899d04fa0a0411082ed05e20dc407a831912360d5c5ba82a518b604f4422885114921ebc5ac83850a8e023218cc1fb03d2208a13ec44d0236048407c8a8684bb0b6c0e38aa50da21aa437780250d9a2f142e5896d10fa26640da82b30c4e291c327865511a21bcc4228851109629243d7880716b209741d68598846723fc13e86cc82d7273c5e28994811f1b4435488fd13c222544d8898513b6273436685cb0566189c3a4864f0caa0b6c55281c70de62cac4228851109629243d7880716b20e142cc85450a8e02a4603406580ca0c1c18c8ae300ca0f5c47e8dff011e240442982db02d604b2047c6d10b021a8c1eb80cf05b60b6409680f505e20bbc047822106ea0c3411981ff108a) (ReplayFast.packedGroup 6 0x26a064c3d700560be4034810d044a0b641a1896905861b741a6891b06462b8446f89dd113226241de85e1055a18ac3a4864d01320e140c182db0096048408d8235045e03dc1db40998dba1d243d287ab0f3629243b5832d0e3619d4094816908b21144657406980560be411289eb004a1b4404c81350bea01ac03488df03fe0cec42887af024202f60c1844d070a0864668409980561b44377847f05f2037c4ee89b5113226241648225077a009431385e10e46009c32a80970016237c0d18b3105be246c1918341055a25a44ab8ac7089e318a005c5e10c4e0e740ff85130676212c07280a5100e163c347857b0916038c06b800b0e5a349409b40978bc2071c0f780e50672246a034c1a3024100ae11289eb004a01a409a806b00561de402cc219089a0482015c069026a11fc05e8951127a250c4398225004a25344f8802b021a214c59b893b0dba0ca404b80e9097e2d5402c8833107e187c3148a490f5e1c6438d83690cce2e4c0c78384812f01ac2fa83cf1676100453f83ff08c231dc12082df04320d3415e40598dba119c25f8b55106620d43cd8a49140e2a1438c871b00b2193c2a283a3074a0ea41638127062100ae4a889f1129a089403481350bea11fc05e802b0c4e21144258027149228fc3268b590d8a14ec25f897f01d101a623f80bd12a224f44a18873044a16b41eb85e9013220d4508802b021a214c59b893b00d2253403cc1f70bde160468088ae80d317a404c883314921b7438c8369065220f43c58835150a281c41f87af0f3613541ce836300b2199c332838507ce058c0c7890a80b3163c66d86910d1e10e4188402b8da204140ff89050412232a011c005199a008a013c6d10e321d2442b837f10ed008e0128005001225bc5e380bf00b200a43688bc50d9a025c2e58069003e002401182f511d6219c1ce86d10c4e1ab405f8cf51a620084072884b014a201c2c7868f0af6009c4718b31093a144c245802b01ae002a013c6d10c4e1ab4010884514921c6432a884b014a23c44758867073a00942a882ad026e076c4ab816308b21144397876d195e035c0134023873a1b4431386ad017e21cc4a1893d11ce0acc1978749120a19540118069838e2a94072402385660e7436886270d5a02fc6988b310042039424e8851109607240ea85130f5e029440383850b1e3494347872d01ae122a00ec8a9003a0be466688c0800b002400f80790192008c0348005015501a64a782f913c100164f5802508fe03ec09a806b01ce1de40fb85fb04820a3c226822700d2047c00b8cdd0b0a00142d3843104e20af40838461080212b4257869d0ae21bfc276853881cf039c086814305f2277416c85cd0271050e3288951129a27c4429893b17b6216c3b5808d0add04d64a082f9133903ee32885d7028607dc09a810d10a603ec17c8989113226d457082d912d2237c191834d0dba2f6c161891b10be216c15687af0f421dac338838505561cec18886230c62061412286ce826b175c35486d1026a2f0c317885710b2284451f81ff0132237c598891a8287175c073810d01f60be44ee82d902730d3448d82ad0c5616841a184e281f711fc4a880bd10a61354185893a81d3091c4e74023819201e4004801f004603a449a80ef85e6253a074c01f001201e406480231996009423f8aad04760a54062c96f047224e2011c02319962afc4cd8023004a039c4b78abf133d008e074802308ce12f466580c513b61784356839d01f6278c5708c9311ba246468f862b066e051407740fb873a26144d88895097a119c368832511ba2a9467286c71a3d03161e385d70ca202d440e8ccb01ce031436e83cd01f6214c4ef40fb8bae2a8c04681c704b20b5a062c5d7078e12f45e180c510b625343ab8b1e81cf1b4407340e9804a08a40a9896f19961b342e580e913c6276c3548627073a0744425880701df351c2cc40e9804a1b342e58ccb12de0b2432880e90da21b744ef80fb079a0964046862b04f6207a074c651004a1b342e58ccb12de0b245e1885f10ae216c42c87a1150a1d5c3b5822b01ce277c4dc80fb12a61ab42bb808d161e341c191820f04b2187c31482e3041a25ac34a873b08d21ce2073cbc310ae2844354829503fe0414111402385921b0c0bd89cd0bae332c4e580e70d5a20740118a4906862f6c4b440e78ca2272c356808d0046324c48940c980f2002400f8025115222fc17c88c112de332c46188bd0d520a52062cbc31966217417287c316c501e6004801f017e01e411240bf99ea0c0c472409794a2250203cc025008225bc36680290b961aa436881350c5e2f0c42b8a1103fe127416c834b120a0bd44714059929a0bd447d4041929e0bd447e402992020bd44a9401d919e22a2004c01f004a00a400e804100120c04438805900f20194493407984360c0403c80fd162633f44f6881480f313541eb821b060221c435186c3004a0664067846718fa24cc1ce85e5013220cc41a8a07150a025c05f86dd01ce01e205fc92310de292411487190c9a24fc2ba87450b1e1654064862b036200ac005408d855a322a02cc01d00120c040208029003e009402c892700d6023407e811f034a11da046c025060224d443886a30d86066425f81b70dba031403c405980120c0400e893510e21a8c36180410052007c01284d50bb61b144198359011a)) (q (ReplayFast.packedGroup 6 0x38c21a8d2d16562114428884b0c9e19543cd87af100e0c4439d83850a2a057c12780a91851010e34186810cee010c4a98a59077a2f1c5e2894d1b1a25043138a4d01c5010e1598153008628c45e382290d061a040238dff13a205fc21a89ca808f04f4023404392e22c0407e8af705361b2c36683750e4a05cc5c48043023d04564d18115123e37fc5b641158d061a0433b811512a629641de8d2b178a232c3668bc7128207fc2e5894d1096189c1ce8b2c822b04540a9cdff181104566958143146204520a1cdff1759045669582b304520454023caa50d02011c0a183850f4e28440ff8bc5133d050e0c1814302d5011e0238b47178e0922023c68103fe21443d783850306011c0a1c0fd0235011e1eb868108fe033c0b082db038e011a08acdff12e103a603b80050d66268c34186810d0e19dc461886112ba23044538157154a03a409e8d2b079a1b1c4528105026e21143cd83110e76057c12280db0c5e17ac6248a13028503a64508ccd114617ac0ff884b100e2f1c45e8627172101de00286b30d7a1aec35c89a306b60d7c4b48077022a058c074815282c7058c429830282c7214c0b44115918235cc4534077800a1acc1bc835b0d7a1aec35c89a3022a058c074895314b2247c03b895081d32c0417680e911ed058e454895d162e228a08ac0050d660d6c35d81150b9617ac0b1815682d32c045b6416382ba2c0436683bc82bb1b344e7415792ba23045e288b0822b00141af83790e260dec1ad86bd134619dc08a815712a60c0c52c80770779055e35986bb0d72268c33b8b0105de0bb44e889cf125e273407a821f148e01646968bab0c3a244c4e581fb17b9045646188a700b2045403c415390a6247a047c08f0135053e3288b450ce1028e0fe80a282470aa4091414d8d522e6209fc4c9027d052e0f58c1c82931ae465941458b9a09d20a1c43f0721025e1a28096816b1ae405a413f8d7e3712016cd4b005904e635f8c9a8267176465e4015802a37d2093c6a718e50446182826c821f1afc5934071868a01c2086c6ab04e501162a88044821714942594035886600d2083c5491136086c178802d01ea10f207dc91b14b624da079cc93114d03b60c1844f0ae503a610d89cc81cf194469682b3007501d63908a6c807f08a42d6803b06460cd419d8ab9114e23240a681a30242025c0308075102900ee2e686510c4e1b440108d1b0196315442282b7054610fc5078a49131e1c6401f81ad06c200ea072c7770421038e3138c590de501a6552806881bf230c5528b2080d30b6c0e3806881af2f0c5228b1e81930bd445440bd92720d6c1af8361079a254c16d8231015b0cfc16c4055868a0152055c387071a163a052c9170d8e236a04bc0b702ba055c03f8133102901e616c88a680ef0d843688bc70d9a2f144a685cb0512250203ac51b0a5201c628586e90031016619c8828807706fc108400b918622fc08888bc800b00ec002830900e2267418288ff05fe24dc17b89510016324c48d89b511322624012847f055a01644f0821b0bea112c0d782ed05e205f41e289cf06b603ac42982d905b6119c260896906ea0d3c0e381f716c61b7414088df13ba037c3f587e50c560b1409f405986120c1447f82ff126e324c48d82ad0dde042402c82ad13ba037c31585cd04ea042c0764071800a00ec0058309060a23fc17f89371926246c37782ad05b20b6c1918de3069e071c0fb88df13ba062c50a8a2080b307dc06982d7069e237c0c5802786be0ca42c5401d95fa2512005c00500760c2417f8937060a23fc571803b000a0c24005899d021201f435482f712a20bfc49b830511fe00944ee8b41003a278410d85f5035e0bc422589cf01d60f142608b630fca28445ba802112360c8c329401d8b9a0a541bc897a80170014184803b05fe24dc18288ff15c6001417b83090076254400e89e105fe24dc18288ff04360bb41ad84d7021201f436886a9136a22644c489dd1682025c2f080270caa002c46f82df06460d2c02c891b021e04da00ec005021200ec03e86d10d520c2417f8937060a23fc2eb807103ee2a9416b897b0c5e246c158834b12d2007446f40718bae0014084803b00fa1b44354830913ba2d0414a837905d500ee0028025007601c44b78d4c80e300ec002830505fe23946668005007634fc35482ff060a239417b826d00e2332c499403b804a25bc002830505ee09b40118abf199a00ec4cd899f041601c4665899880e3173403b403b800a008c66580050046333416d82d9038e07bc191807113c6277c48e85d70d5a0ab401d40718d521b4403489db1a3a245c2eb825080d3178407240598d52189c1ce86f3109602944038cda80470c1448086d1154a008c5e2802b978e23bc47d8db10511008e18288fd154a1aa4011897b1b22175c5ec88ee80471b44418862f11c6314c15888c5079a00760ff835f145d0026110821f089a080c0188120800b007c0048005003a008c055822513d6009423f802b00f201643bc402b80560be444c8989044a0ef44f5802508fe277406f8069021a2b8416c88df06460d0c1a6896912361b7416180c9026a17d40358059047a08fc0e3804b07fe02b415083c501ae0474090816b050203ac05e84670f4a1e9c31587e30e8a1e1413584ab0af201d40388b9280b301ac02c40d7889a048408d806701e6) (ReplayFast.packedGroup 6 0x189c5e286f31282214467287af12920e1423881831649029655286d102ce0d8460586a70c4e0b6416d86f3067e071c428884b120a1e24403827e8117002c003808b014a1b4417a82b30bb2168465c8d0c814b001c17a82b3199e2532045caa502ce0d8416c82db05661764328833f019624144a6862f040a19c450e8d51103d002e0158007128e0d8400588f505b2332c66683231382270c2e68091138e0d0c1a6896912223484132400b85ea251a004c007005622dc46080c91146333445f8009118625bc45d80c711722afc045400981920292003c02b001602e400389c5009e23fa003c0b9001600ac0048007009e24044b780ae800f23d44e38ccd12de270c35c80068013352c01580b900161bbc3688aa5017a1b2c36682d905b637fc323804f0b96071c47d86a710621c943798091109623f440385f10b22028c067857511c600245c68058817b23d466689c3199602444e040b9801600ac45b88c111462afc45880a5118625bc66680ad9176031c45f8d05117102964518aa5199622f404fc25501231a9c35c803a80170b2401582290016029404889c51136279452d80fb05b20b6c429817712d21b7404f89e11bfe30240008525143a126456684c3006e00245a7817d06ea0a7c2e485c307e2033a04fc2a50d7200042928a1d098627742e9816c81230294114802b012225bc04180af1bfe2ec2048c2c90056002c05280911a9608a44e389e30d961b34323899105b20b6c39285cb0be2277c1598b09019e028c05880bd123a002434d862b0b9219340468749103e19e43448a8517dd02466a582290b5a1ae4000896f0d9a271c2e5864705660b6c4ef86c904fa024404f80f516b6247411881230c560d6c33c85a0814b00ac00588b71182230c159855d12de22ec45c8d3505b1028642988aa81173414458400b815a1bbc114800b01061c943658152801702b4005802b0116028405282da8143352c5e386471385022e6a580ad00161b443778229005602e44c489c51132278404589dd0566246c35385e3154a0b6c6ff8435154e316c02c8c490012273c6048579108a108c050865505da29245c98cb68173352c36886ef04522a9436685cb01be0b6416d8dff0172276c4e582b3178a1aec05880a3019e1a6c48b80090c5e0bb42e4835b0c9a1d2205ccdff05b60b646a586d10dde08a435380e3178a06d405880a3019e1a6c239800906ae0bb40be85c906b60dc404d854f0c9a113409080b90ae213dc37a88451096292440387190d76070448940e38d4e0b6c0e38dff0d9a172c6a586d10dde08a436482b30c4e09f46968b2b0de60244326844f1096027c40380f50782070c1cb857507f6125424c816f00c611cc29187f30376006c0f486450c35037e36685cb0da227040ac89c3056634b43138bc50c9a2cac379899305b6214442581c70efa201c09381c307ca15d41168207183502b6005802b116e230445f82b3154a22b443086d10dde2f144588bc70bd622f43538d2d12ae037c327865508a21164422884b0fc6201c16d80b1038e11942388127117226bc1f183d91726128a052c4c301ea37ec0c4408b9a960b6c16c80a30632022c13e400b815a1ae400580010056029416d81ed03fa080407188c70f9e331448840a5815a038c1598d3d014902b600585ad045200ac6a580ad05b607b41008afb01ea1ecc1c7816f105d02b60058d4b067616b437782291b22038c05689690ca20acc6968027122e060c16d81fb023607a407a86ec8117024404540ad8b5a08a46c88651056634b4056891681c70a942ec80da801716b4377800b0bb20acc06d8cb91149036e32886b90da20164317867b0ce21d2440e835b177500ae0218309008e00ac0218ced05fe33ac4b78936808f010c184804680d30bdc4a8404780d2011c4a882f70085011e023800501531af40544069808e00ac03488ff000a3024429805a80ef0d7c0e64069808e00ac02180050cee1a1435c8d7312de2b845f68069178a333447788f9118a135c22a8be30a1229ca034cbed11fa275446e8c93157e134c284891913360cdc2b0402b800a268c35c86b3005624dc49a8047199a2392015c0430056001435e86b302222542015c0050d661ae434286830d0219dc021802b13ca30244f0804711fe086c58982ed02fa2fac034896917960dd41958823053e0a4451e8ce10df627745a0899d0b9621ea034c21b005a33c42f785f513ba267426b81470a26037446f402b800a1a040238069199a24045e28aa5005501a602380050d721a045a488fd157e266c034828a808f0c14021c0050d661af435d86b900ee010c06d8047181237fc4a84047808e038c054885301d20ab452d8919199a238a023c96f1346011c48f89350b7e2db2023c2b3045225bc429896901d229644a58bc51282011c570849c81d325a44b78ae1028637fc4e689c9008e262c0ae40db800a1acc4ae88c101b6001402186b3118225bc45d81571346229c03b82b310a625a40238ae11141011e1948509032613bc1c24043800a1acc35e86bb0d7203a4021804681c7268c6c08936808f011c60489e112a228e447f4047808e02a652c8ccd11cd011e0238ccd0691011e4b888fd0ad22d1a021c0e900ee001435986bd0d761ae44d186830d021a1c33b82b3022a25a402189390fbe24d4494886f12562f1c49986270bc6)))) (q (q (q (ReplayFast.packedGroup 6 0x140c21484f7017e25a4160859f0f1a0b5406a80e10282124c54a831108ca1e7a05fc03b1182001c49b89a3017e000205cc03b012623040038937134603fc000409d8da23102037c03b000e068401d8007126e279403780b9007623040458007126e268c04980bd019e273c17089dd015a08a44ce89e50da20cd422d89b511322624422884b14921f0440387190c9a03144b4809d13c2086c2e385cb00ad031601d88c1000e24dc4d18001012602fe44d808f86e60dc4226808e817b317407e85a307a501be01d89e5000e24dc03780b996820432037c03b1182024c17089dd015a08a44ce89e50da2001c49b833508b6268c045847f113226244228a4916b214ec05c806f12d2027458b89e0813b174405e406f800e00ec460808b08fe24dc4d189e5015a29245ac853b0172283c04989dd133a0cd422d830d162e2784037810f040e027205cc1991a2e3362056c093015300ec460836112a2027e1af896906b6001c49b89a30002022c44d8afd013e0bb2053c6510bae16c204fc217089a004c0538822812700ec003802e806f00dc1c7408b807601c601589c4807f1c542d8403b8076332c01d808b000e01c4049803f178e26aa049c00700e2022c01d803f134600044b78007081a001c038808b007600fc04f80bf11d623c443486ab0b5a268c0008bd90d9a0f4c47785cb18ba194447b8059078e238c05488e90126146429186070dd2212431c84751902192a054c6ab0ca20164368833506be0b045e480b50292217c42287a1021a1b4c5c38311061e18b427281b3050e1ce204fc00700e2022c01d82fd007d024e50e809f017202a432e80930c3202b417740b9813e02a434d80b90c7236f205cc473076a1262054c4910b361a7204fc6990dd21bac02ac3b5092100fe01f8bc7126900fe02a80010152239436885ad00aa0004491886f0ca20acc17a85d9123e2f641e9892718ba24bc1e38133007e16dc2d882070cf61a3c2be80591206027c523862d1606366405a885d103a1f0c339845917263504255403f8ca21b445078813103a21643388673182618843168459172500ee05c800700e2022c01f89a3000200ec4b789de817300ec0038071011600fc4d18001017203144d18001199a2afc2b48d4b12de267c4e889e3163e09bc409891d10b22f244b48d850a92113400980a7105902e60038071011600fc01d89a300021b2c390840c8077001c038808b007e02e401d823b199a276c4d180010ca226b44c082290d561b4419a82e1157e15a436689991396172c1e38059122e03245e180b50292217c42d8845040e1e843ab810d170e1b4c2d8862d09ee1a442bf8a1d01be25a4188830f09ca0a1c071c0e50f95037e2a4802d00be1fb201dc00700e2022c01f80b9199a00ec0778071199a268c0008627021a212c40387c1108a29244c289b1112a08a455f85690d9a266c4e685cb00ae03261ad80fe8077268c11486ab066a00ea05ec2c10aee268c422884b0f36283c5248745100e0c3c0878d3908de35f40d98dea8173001c038808b007e368c0038071011602e401f80c9106223f40868845109629243e08807017e23ac43388f110d2268c0008991178a1b3447b88ef0b96015c1ad82ef05da03e407a821f044202f43f440578da20cd44d18b590e3233942a385450caa19ac15b81d30e6a0e6c3a3812703ba015c1f4849f07dd032617e803e817b1134544809a8173001c038808b0b5a00fc35583351346364407340ad8d361a640668320807f24cc02a8001007e02a64b7893880ab1ae435e8b6d126a264448f403f8d4e1bbc02a82291afe1ae401d803f18e1015602a80be813f31c419d88c90346149c04b40558dde1b343e685cb1a7a24d461f899116da24bc04f8c5915720cec46481a30a4e015204fc6270d4e1b44494892310de34b43798b2b19ca193c38a884508a211641ad87e3197e11b417780eb09560f7c252408b80e2022c4d1800501522704665809e8153268c00280a9199a027a054c9a3000a00044b7890f138e270c0548229012102a64d18005013f0bf447a408b800e0206015892c80e3001c45389a3000a22dc6ab88a300e2230c55f8ccd12de02b445840719aae228c0d488a7066a355c04f88a280530204297851f00e1002e195833911560ac4452400983f62092003c02b000e002400589c51136254435e80010052279429284931aa60892014c0090056002c4e2800712a20d8401488ff15c6226c47f8d5313ba02bc09081830d4e23fc041c6d1026e01060b8891a8053002c00383bc80170024003800b0052010404180a90001020e4b7889f1202354c57180b880831bbc5a38aa50da201045e3808315c623f462081251972124c47184f71c09020e1b08ae311cd01065528041010602f404588fa817b333444b8d530173124c05781210ad62b3c03d40af80d601846a7408b81062a94377886911fa08cc5e2808b014b028c471408b91d6219c35386d10c4e1bcc4228a49088a0ab409b8ce5030623dc09084711621020e55286d101222f0c47d889310ae354c508849309ee0ff43178171122d01061b08c0b11ce02446bb40298012002c0038229008200a404189e70aba2d32014c22912de00a2020c009001608a4003808b014a2f1c02040a5814a2a9415982f5015d028e16c80a305b502be3688943127a21cc4a6894f0d4e) (ReplayFast.packedGroup 6 0x279435386d1133a26d44c489cf1812033c3a5891b0c662dd4422884b141e29244038b590e32151432680a313c2086c41085c6814715dc2e88d39021e13c432b858f03960e6c0714051804627944ce835b162e278401f8051138a345c14240518d72001201fc35b162e27842e885770d72001c26583c70e96246c5ba8845141e00fc02840338046024c47f40238066332c0118c61000d00ee01d89970076131c4ca409791f223dc0cb85410499008e0198ccb000e02740038d75004600cc3668d4b178e172c04980a3012d027617b8110812f23f447182ad01b5008e01980071996008a03fc02b11e9008e1828d75004623d2024c2ff000d00ce00382ff000e00cc03f8049127211c41828285120101fe0248939012624044e8899f13be33342f089e3078e194458e8a0f1026207442c808d179224743a589688093012449980070066024c47d8d61199a276c4cc85d71126028c48b8d1d01b50126019804906460cac19d896901262a944728ab911922d1c05b88710a4e297c23a80cd102a07c403f809702b614ac18a40498092024c003870305ee239a024c0930066001c024809d11de0244666899a809302445a384710d4e1b440548ccd11ca02ac1ad804914be04dc0c588c4809311c402480a481571b2c366847105da33e42b38a1e815311c447e82851269027604986a70066001c048809d007602a4055803b0d4e189c39280211922213c47c88f70ffa065c6bc40ab926a273446e89d505b20d041a58969158a2462054c0ab199a23e405488f68157273405489d4813b0424055818b017633344728869013a231205dc8fd126a225c46e80ad9aa6297a055c0ad199a2394434886711ee1aec26580ab014902b634b893512e2225444b89cd0156028c48c40ab8bc21a9c31380211096201c05588450fc61b441568059026e255c1ad83650e2a114422c82ef195e03ac05640b99aa60a12056c46d094902a63688d92813f071412b8bd0813b044c2938a5f05b6126423a8ce681270c14003408f88e234ea01dc4dd09962722019c00705fe00cc01d86b90056022e66689c2807700ec01940898d4e18cc59f40578056270a01dc005125a264c4e085e1000a271c3538ccd154a039c4e14033800e00ac18288f4805b00d41df843104f1001e01681c700762304003893713460004045803300ae149450e888b1046024c47f808f13ba02240d04093926e12840e783af0296246a02bc033005a071c01d88c1000e24dc04589e5066a015c47f806b011e277404889e113de17d455b8950811f17ec5454033807623040038937134600040458033011e149404e858500ae23fc04f803b00ae23fc01988c10116001c49b89a30002023c292802d038e01cc48d81d7055a024c0d0852500e6246c04e86e70b0a06ac4ce89a3113626d444c80bd0426273c06781c518fa096c4f0844d0ca2175c1e380b5103a053c33986710626113c228862301522a42049c03b00ae23fc01988c10116001c49b89a30002023c292809d06b60d8457e8950811f022c019802d038e001c01d89371346230400089e508b60cd4049808f12d202b427b85190a462e1c49288450b0629245e489e10bde169c2d2848f0c262bc2056c08f0126001c01d808b006602742c2809f834200b40e3821317a1023e01d8007011e068204ec087143a208a02bc00700761eea019c02d038e00ec4608007126e268c000808b13ba12840ec88ff1236015c2928a1d0066027c4b4835f034225a436e899d113602f44e780cf01ae278410d82f101f20274030805f159a08dc04d8293127d027e37384b88067190c31d80331249015e01d8007126e00b44ee81d91236128447f899d0bc2230404589b5113226244f28b41066a024408689e1108a212c52487c1100e27bc4a880bd020e273c4b4835f00ad01ce3738caa805b00b401d8007034100b601d88c10116001c49b89a3000200b42928a1d012601cc445806b104602244ee85fb106d022601d88c100d6022c0038937134600042928a1d1116208c1098089002a246c44d826f00ca2782044c19f19a901ce049803b1182022c0038937134600040168525143a11fc05e80cf013e22040438c7d1046278410981e70b0a0714121808900e625a416080bb179101ce01d8093005a001c49b89a31182000404f808b0a4a2874043882303ce267405e89cf019e31f44f083c70bae11fc44082130b0a071404480b5103a1e0c32882430356226c4da88990dce152412d891b089a3524156826904ce053c23e86730c62188c18988df089e2a4403980a98ae203ac1c5853b0a2e12aa04fc02d0126022401d89dd1182022c00389371346000405e80cf139e26742928a1d1136023c4b486dd01ae278410d82f101f202740308acd02421724226829f162d02764118b4f0b120dd414f85c8811f00ec4608093000e24dc4d180011136023c07f40898076027c460408787721262016c0070076068404980a900762304049802d00d62794003893708b6268c000889b023a0194043406f86b62c5c04889e0805b001c01d808b1182024c03788df034224dc4d180010a4e126456681a3023203fc09080f505d201840338823005a2f440f381e3006a0222037c03b000e068401d806f012623040458007126e268c05e80cf18fa278405689e50da20cd422d89b5113202e404e810d0dea)) (q (ReplayFast.packedGroup 6 0x124a004c075114e000c42a88bb000a13dc03b808306720cac19d88a5115622846d0802900120372041c6d100061a7c45886b3108e01242f28ae3117901de27b800500061acc461853100e222840c9828311561b741af8c2b0a8222e42388bb680eb0c0400140718a3a2d7a00ec6c3003901be00186a10d662d4a028c475146e0142034c5df024d01965428835100629245078b1d1826127c362405b8d4218ac0a240558a1a211a00ac2130029014622384cc809b08040f6839280930c2418388a2804b13344e78025118101060d28000807f1adc1e385db0b6900a61a28028804b131c4eb4023804636bc4814023866e0cc4464401f8c320a64331400b9186002c6af4007800600ac01f88d5000e2b846e840078056008c47a803f11aa271c003890f067224b41048910800f00ac01188f5007e23540018007122208246e84007805627040038025003d00fe01588b7000e007c011803f138223d400182f90602251c4968c931a02244416c834312be1b7402089c30006173c0c640418b462f2c07a882e807f27044e3833b000623d417c89471bfe26f436886b301222bac4e184c91a9601944c9403b8d42179426486c4804b271c00186b3154e21145248b590a7621343b586330da21a8436187230bbe04dc15680ed0ce9008e1838002800f000c1af80070056257c4298dd0803f000c3598001004a22da002c0030d66001445b400780060d841ad86b3060e007c1bc88f51382251c4e38b170075000e00e800312a20bdc0034003803a001c051801d007e000c57088de8007001c0208023007e00cc00e87270006246c1a689770a5a103c0ef8d8280070cdc16c801d13ae00fc026800703160b84019847f00060f5c1a1804912d2009c0804049807e00740bb8343070a2ffc4b44041803a001c0518003006600fc29280070316007423f8049009a0c1416c88ff06460d0c1c289690f4a1b740138a49008227843268acd043606bc49f404d85660ab447f8c931235012e37383430e19012603b803f800e00fc01180330006012400e804a8093001c00e803f13ba008c00e800700d2012400e891b000e0c140b888fe809300744f286a7000e00fc4eb81970da204dc00e800713ca0c1447f833900dd00fe00e8049126e007401f80030066012e00380510bf607dc545403f803a001c051801d007e2772020c7190e3a1ae435d8c090a76278468b8b7e807f0074003830511fe010400e889b0066001c18288ff015a0b641308357003a2794003803f0d4e1b44695812f11bd00fe00e800705ee254416c8323060a23fc03789e4806701c400ec003157e001c6ba82d900062afc00e80330046001a00ec01d068625a40198007069e2fb41a680030d9a17c418288e3118a00fc47e403b8122270a019c96f003b000c5ec83230006001c1828abf178a23ec480883111fa3644353897a8007001c00180a305b200741a180330006001c17b830512a2016c47f4033807625a400e8033019e000c00382f7060a0bfc4a888ff126e31f46498ae113c2246c46f818b007f0ab4013403b8006007400382ff10a624da019c003000e028c019896905b2000c1af899d13ba178400e8c09113226240038323069a0d3c48d88df055a18ac0c5838501321e9c33f8691150a1da2019c8530039000e0018007007e008e08482ff15ca33aa001c003007600744b780c70076332c00e803b12de008c003885312d200cc4ca899717e2065c42f87af19262434193819c806725bc38180cf192600cc2f9844a80671b7408180330bc20c9c31582ad02da31b44ea4003803a000c01d801d000e012c03a8a6d03ee343c4b4802b137e01344e18a3317b9013657088d5032e009c6498d20809700ec011801d000e00fc025885312d21b7401589c1110a25d44df819709ba022c2f084550ca22f0c42e885b0ffa1dac57783ed06ba19ca01fc96f003900ee01d804d003a024c01588f5007e001c02a809c807f1c845388525194e00fc10a4055811e2f1c1e9404d8126001c00e803b12de00ac47a8471013a1b34365808f0bfe16ec34e86fd0925012e0158992807f1a6437186e500a900ee00e8007007e25a4521896f00760c1404b403f90a635d2011c01d0046001a001c081134625bc0014033809a2452011c10905fe35cc572896f12610076019801d0046001c17f8ae3126d0076011800700d200cc00e803f0046001c17f805b126d00fe01189e5003a25a41af8033000e267402589d709ba2774353889b139e302417f8131126e02e44e2401d8046012c4eb89e513ba007400381970d4e1b4417f893705b20cfc052401d8066008c1ad803f000e0bfc00e8d01126d00fe0198007004626744f289dd139e00fc0514051860a23fa025c02300a200cc00382f705fe254449b805b1812008c4f289dd000e01444b4835f065600cc01589c505ee254417f893700b605c448d863316ea212c40382d906ae149c44d8d53092e0e5c35382db038e165c34881f5077e106c114804b018621443c4884514921e6c4e789b511322624041818b030e06541c18b5904d215140954083804600cc4ee805112d2001c17f893713ca0d7c3538082814b04dc48d40518046001c034802313ba00cc003802300a2028e17f893680a3008c4f286a70da2001c02880a3093600ac4e28d1714be1d2c46f812f1235028e17082290046) (ReplayFast.packedGroup 6 0x1c009800100ce004404d80f90256046a008c00100c201ac0098025002a0044011881508ea02ba011c09500a2085c0f18253038a00b453e401580c201ac08c811f0236126401a83bf02aa3614205813a8023240c00080030292126c5b6806b124e00944998013004600440888938802301840358115110e12646c283bf06a610c4386400180260094499814909360474669812101ea0464000809b042e004440a80151206008c5b6800300b601dc01c8939022a12645668397013a36145e8829f1242071c06e86dd0087019454c4039800608a40888927012202f2008c01319a60484000809b042e046408e80f5004a24cc0a4849b001e00e40e3803703e229f424c89030046361427b81150246049409389211272004436586d7013218cc49b86f91096201c40280c701b900e60098cd30242000404d8217046e03fc04e40258026009403081f9005624b45ae8087024200e4239864b0246047c00080110c720212012c02501d6023c001814909360424021892d0116033c49380ef09920f1c05a8833172e19ec33e8d43014d0096001858d0026052424d81090452037c0558043125a036c26483c7016a20cc5cb86790cf6373405381431026205442c8ba880270204009808b0292126c0678d4501dd004e0a4801d126e131400980f901d624cc059809b00ce03ec02f80c3047e03b45aa83c5004903ee0a48541003a24dc03b84c50d6e004c07585cb0d8a20cc3f18a49094a1a2c62b871b06b603ea059c1490a8224cc00e893700ee131435b801301f203d407580b30b961b1441987e3149212945f8868b1242315c1b880fb8ca203ea059c1490936016c0358061019e249c40a80b301c1016e10b823d047e071c15080510522240c02d80fa80bf24cc00e893700ee052426286b70102004c07a849b0156173c36288331076283c3b58117124e043c103805f0302240a08bc067153e100440a821307f1017e07c80f500ce017c00a88148027004c1774039877207e401c40138292051c06186bf042e020400980030292051c06186bf0426085c40a813f00c20dcc0a08116828f27b454d82dd1029004e537817901360dd40208012827f05242a0892106ea2fc40b9813f16e2051a0a4cdff021201d44978ae3009e001a0a3c1470f8a340456f41478602249c0f282da81471b143c08bde807f13241e385db0d6a028c41986c50cf619f46a1803e81d30004095809a811701ac045825f015603a20a1c1151439009641987e30049036e49688a711ca249c12f893281b3030c071806f017e036c0be84750526014406c8d4880e70afc03984e902290506020809a81d3037c07a80e8806700cc6e8413d82320482059c4c90a8202ca09cc6a10b2201fe2ba869c806701fc01989c515c6380a019c6c3006501fe0018309000d00a6239812513ed006e56680288033006c00c800300ea0c1c04081f700fd011e0238a6481cb011c43f406f8186039200dc00305b600640158dd080331b8c37283b50d3204e437186e5076a04f400c801b00dd04f637286e30d32004409cc52d092d04de31e81338032006c008806e826302b40fb80bf0b49011e02380751251011e001804713420c24459830705f223c4027894281671ae405940b58d7202d2032c5cd00c9009635d8024814f1ae405340998dde0262097c551034d00060d280008257067c00041278ad60002092c5190001048e2918000823f149c00041198346000208ac5250001042e34c86e30215044e0f9805680a30aec15c809a807b10741d3805108b9000600088bb003a00f2000c01d13ae1acc0004111940600ea085c10b0925036e06180e308ea036a086c63707a102d650786510baa0f1c4ad80b481471f8c50786f6809b028c0264037814600da083c0a31aa5040e05183948203028c20a40ff814614aa04ec0a309e5026e051809a80df028c07f88250812104c20a808f000201bc04e40ff8612000a037c551021601ba05ac3c70bb6194409c80eb0f4602d2047c6b30005005e2d68016803f16b400f4057811e015a049c09300ad03ee58b805681df31f402b40ed92e6015a074c3b100ad039e67e805681cb28f402b40e395e2015a070ca9d00ad037e2d1805681bb24fc02b40db883e015a06ccb4b00ad035e613805681ab088402b40cd8432015a064c21f00ad031e32d8056818b162402b40c38436015a05fc5ef00ad02f62fa80568177172402b40b98b5a197205bc5ad0cc102b62c08056815716b41ea40a98b5a0f4a052c5ad0c01028e00186c313d2352c43a409d805620ba04cc6ab1b9a24da02bc05700ea24d202bc00300ae0be44a740978daa13ec378405780ae00744f08097117e013c18388fc812f007418489e0802f005c5f0409380d617d411e408f8b022bfa045c06b0321020e6858db68013002445f40778d4a1a84499406f8832006c0088019071e0e4c248405388ca2d4417840518f6a1f52004c009000a000c431830100920be445388a9015a0b645718d0105b6354c6a781ef01b2124c24a83ab00a2146456e83570b0e366a014c4710d3900260018009159500962a084a88013002445d80030d661b0c002802500920be42fa88a90436168c02980eb11722b8c2a088bd00520f1425487e3106601ba014c5f5089500960128471079e2aa46008a1e801300240028075114e000c43180491aa6))) (q (q (ReplayFast.packedGroup 6 0x1a2003c00d0d8600bc1128049002e008447d85770b9e1a846ff88f70026048435a80110612001c02082db05b2071c0688323011224045708343025e23a408a86dd09320e5c0214013801a1b0c112804900220c240098015003202a424d802b0069006602486c3044a0044009801511de081c00688f71bfa03ac01f401580c62a1c10e87e880271b0c112802f009200341768021002a018c00987e9037a0b6a00ac00d11f60124361822515ee23dc35a830911de0f1c264800700762c4441987e300a5004e47d86a10d86089401780490022018c54387e919be071c06882ad0e7a0512007c4c501450036361822500920044011800d001e2a1c06a82dd05da01343f4829f01ae0fd405d400f8d860894024800d005e06243f480c9009a003c0688014801f1b0c01782250092062401088fb024200343f480e701fa23dc35b80c905da0d6c0078011008204bc16c8ae10646020c480400f8d8600bc112804903120084090800d0fd20324176804d00460c2409e80e906e20a7c06b80bb000e0fc416c8499022a0062006c0230d860894017804900220c24006800f00c637fc010812111ee1adc020800701360b6c16c888b01aa03440a882ed025e0dc4009801880471b0c112802f009200441848023024206246ff802111ee1adc6ff80cf0082001c04d82db01aa02c4176869b053e02ea011c6c3005e008c036803105b5008e3618225005e012402e8dfd1bfe03d406787e901c2180c010c12d05b5007e08f801d803a237c01588d505f20c04184830711962324450804f1189002e00582da803700ac4e04015813e005200cc26106ad002e0f7801480130d3400a4005800a01d403c4005801201d4453800b118600141a788a10102006445e400b80061bbc002800b009100160018005002a0c040248171114d001600288c30672000c3688009011e0c0402488a715c62bac45e40058036042c002401b80062b2c002801f117a000c00d86790042187431b863f0c7a005409982ad08e600a445885e901c616841af80a08043006c33f8679000a045400f88bd0006023c43088ad00be012c191834d069e22ac00a88a106be0ab418380651146217c42d81f70f5e1e843b58057070a0aac188830f0ca217540c281290496091433987490842011a00dc005022a007c45e80090006006c02588ab0dba0d7c18381b700c1006e0028115003e22f40048003011e187431b863f0c7a005409982ad00a222c42f486c510761dac33886510042006c0674021800a007c45e80030d861d0c05680ef0d3a00942398637026d007e00f862b0012023c00186a10bbe1b1441a8a85000a0c0402488a7020e351c09c401f8006005400f834d1595007e002801500be18ec08a8165026611cc004808f00061a842ef86c5106a2a1403f802c8013002400180211186009c45e8301114e008c114801f0121009e001804900ea2b8c45340218012001401088ab06be2f6c42d876b004e22f400c8076804f000c2ea8651011a005418080f30091008600480030d8600143738055117a009c01084e9006e1c2c01c8708804f0d0c1a388a704de0052010c0270012000c02a88bd004222a40028059055a0acc00a88a319262b2a02cc6e700be18742bb86a10baa194433885a1103e0d6c542831b0c2a00b463382ec80ab000c361800500e600541568019004e002402a83431595015608a86e70baa017c5fd861d0c7a1684099835b00a20c7427080a909ea287a01cc61100e100b608a805f02ca187431d81330b1e0e5c57440278dba22ac36888c300060c0442988a680430be4001400b8452000c04788c30da2002c45e8301114e007c048800915d5007e19c832b002a1d2c455400b8006230c34f86d1011e0084005864d004e00b42ea801f016e02e40db805900aa0a4c307835f002a228445581f3068a09da016c021000602fc18082f90072229c454861703ee030c0604019804600640168039800a000c17c80d9115100b601680190dde008c010800500061b0c27480b90c6e1c1c1e884f70a6222c44508455032615943fa83011492229c5e481f701a500b60118021000a000c00484db0172043445840238092000a010c003011e218445680231186002c368869f004e00b44198835107600e45248a110ed62e1c01081050c3a005408986510baa06dc60983650aa60394339402d80061a7c5cb806e804f000c34f80050012136c32885d5116201641d785fb002a07cc2d5861d12f5008e00186c309d200140138023005a01c2013c003004e22841a78aca804f000c565819300060d341a1801511560ab4013806f80de1d0a040c003011e1a845a980030602229c1a188ab06be0d3400a81930646097203bc003022a012400280030602229c033c1070925019604780030e32194418380618262228a02fc1150e19016e00e89370612229c00e893705f233fc000891e80a311cc4fb404d818a040a022c01d13dd00e641e87fd106a28444198a4909f61c5c04b4037808a27ec2388a40806b23dc4518c5d11e9009634d847108ea11cc02685a50b520ed41d783b90202033c05280c9004a2eca016c6e305390056001801505f22412012c6190175008e00c870a802b000c18080030056244400a830911490056481804f00060c1c47140138286045401b8498802303e4177817301f2046a000c0250212) (ReplayFast.packedGroup 3 0x3c591884b100e1a9c31586510aee173461780cb18aa163c0ed82af0079004608380ae8003000400840158bbe003e00f800300360be40038021009e2532004c003002a005c0018023000e0be418482d9000a0d0c083800900d6013c249811d02ce24ec4a681150d420ad407b894913e2003a004c0170006001c16c801900120d0c1918309000a1b0c01284f7022a064c027813502ce136c2b040258006001c03380168047000c00b86c300fa03c4027800680430c2445e401f802a000a00ec01f092500661a7801c801f1adc0074007860e001a00bc02b00250056180805a802700cc0014011808a247a006c397038e)) (q (ReplayFast.packedGroup 2 0xa004c003000a007c009800d00121b4400186c3001e005c23f81070022013c090801d092a03a419e83971646006442580cd100e01a40e380930269000618080008027001c001400586120012006c01f05b2003c315800900061acc00a86d1029a004c00f810706462c8c4258807092a003416d40198da2) (ReplayFast.packedGroup 1 0x6007c0038ae300260004005801e8003000c0098009000a005c1eb807b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2468359 : (runProg 6 (evenMask 217) (s2468359,get4 s2468359 0) p2468359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h56 h63 h74 h89 h108 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2468359 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R u1 Z3 1),(R u1 Z3 1)⟩,Z910,(R Z1869 u108 108),(R Z2698 u120 120)⟩,⟨⟨Z293,Z3918,Z293,Z293⟩,Z1129,Z2126,(R u57 Z2919 57)⟩,⟨⟨Z538,Z3997,Z538,Z538⟩,(R u32 (R u28 Z1407 28) 32),Z2336,Z3198⟩,⟨⟨(R u71 Z751 71),Z4091,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u32 (R u28 Z1618 28) 32),(R u121 Z2516 121),Z3525⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3828,(R u1 Z36 1),(R u1 Z36 1)⟩,Z961,(R u37 Z1908 37),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z338 7),Z3939,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1182,Z2179,(R u57 Z2948 57)⟩,⟨⟨(R (R (R Z598 u74 74) u92 92) u108 108),Z4018,(R (R (R Z598 u74 74) u92 92) u108 108),(R (R (R Z598 u74 74) u92 92) u108 108)⟩,(R Z1499 u89 89),Z2365,Z3302⟩,⟨⟨Z795,Z4114,Z795,Z795⟩,Z1728,Z2583,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1022 u92 92),(R u37 (R u7 Z1971 7) 37),Z2798⟩,⟨⟨Z386,Z3957,Z386,Z386⟩,(R u57 Z1242 57),Z2227,(R u57 Z3014 57)⟩,⟨⟨Z659,Z4038,Z659,Z659⟩,Z1532,(R u63 Z2388 63),Z3339⟩,⟨⟨(R u65 Z853 65),Z4134,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1762,(R Z2641 u123 123),Z3654⟩⟩,⟨⟨⟨Z181,Z3895,Z181,Z181⟩,Z1076,Z2055,(R (R Z2857 u120 120) u127 127)⟩,⟨⟨Z457,Z3978,Z457,Z457⟩,Z1341,Z2243,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z710 7),Z4057,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u63 (R u32 Z1560 32) 63),(R Z2459 u64 64),Z3443⟩,⟨⟨Z887,Z4159,Z887,Z887⟩,Z1824,(R u56 Z2659 56),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,Z924,(R u101 Z1890 101),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z305 7),Z3923,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1145 7),Z2141,(R u57 Z2923 57)⟩,⟨⟨Z546,Z4003,Z546,Z546⟩,(R u32 (R u28 Z1413 28) 32),Z2342,(R Z3206 u122 122)⟩,⟨⟨(R u32 Z768 32),Z4097,(R u32 Z768 32),(R u32 Z768 32)⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2529 121),Z3534⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3832,(R u1 Z42 1),(R u1 Z42 1)⟩,Z970,(R u37 Z1913 37),(R u56 Z2765 56)⟩,⟨⟨(R u7 Z343 7),Z3943,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u56 Z1195 56),Z2195,(R u57 Z2952 57)⟩,⟨⟨Z609,Z4023,Z609,Z609⟩,(R u32 Z1503 32),Z2370,Z3318⟩,⟨⟨(R Z809 u96 96),Z4118,(R Z809 u96 96),(R Z809 u96 96)⟩,Z1735,(R Z2592 u122 122),Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3875,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1030,(R u101 (R u71 Z1997 71) 101),(R Z2803 u120 120)⟩,⟨⟨(R u1 Z395 1),Z3962,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1288,Z2231,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z675,Z4042,Z675,Z675⟩,Z1536,Z2409,Z3372⟩,⟨⟨Z868,Z4140,Z868,Z868⟩,Z1787,(R Z2646 u123 123),Z3663⟩⟩,⟨⟨⟨Z185,Z3900,Z185,Z185⟩,Z1098,(R u57 Z2070 57),(R u56 Z2865 56)⟩,⟨⟨Z461,Z3983,Z461,Z461⟩,Z1384,Z2299,(R u121 Z3149 121)⟩,⟨⟨(R u7 Z720 7),Z4062,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u63 Z1568 63),Z2471,Z3458⟩,⟨Z895,Z1841,(R u56 Z2664 56),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,Z938,(R u101 Z1896 101),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z321 71),Z3927,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1163 71),(R (R Z2164 u108 108) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u28 Z560 28),Z4008,(R u28 Z560 28),(R u28 Z560 28)⟩,Z1470,Z2347,(R u63 Z3225 63)⟩,⟨⟨Z773,Z4104,Z773,Z773⟩,(R u101 (R u65 Z1698 65) 101),Z2563,Z3572⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1000,(R u101 Z1937 101),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z362 71),Z3948,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u32 Z1199 32),(R (R Z2217 u108 108) u123 123),(R u57 Z2956 57)⟩,⟨⟨Z628,Z4027,Z628,Z628⟩,(R u32 Z1511 32),Z2374,Z3323⟩,⟨⟨(R u1 Z819 1),Z4122,(R u1 Z819 1),(R u1 Z819 1)⟩,Z1753,Z2615,Z3620⟩⟩,⟨⟨⟨Z154,Z3879,Z154,Z154⟩,(R Z1049 u5 5),(R u56 Z2023 56),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z3968,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,(R u28 Z1302 28),Z2235,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z694,Z4047,Z694,Z694⟩,Z1546,Z2435,Z3385⟩,⟨⟨Z877,Z4145,Z877,Z877⟩,Z1813,Z2650,Z3670⟩⟩,⟨⟨⟨Z261,Z3904,Z261,Z261⟩,Z1117,(R u121 Z2093 121),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z515,Z3988,Z515,Z515⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u101 Z2313 101),(R Z3179 u64 64)⟩,⟨⟨(R u71 Z736 71),Z4082,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1590,(R Z2483 u108 108),Z3495⟩,⟨Z902,Z1847,Z2681,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3792,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z332 71),Z3933,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1171 71),(R (R (R Z2169 u74 74) u108 108) u122 122),(R u121 Z2940 121)⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4012,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,(R Z1494 u89 89),Z2356,(R (R u63 Z3233 63) u64 64)⟩,⟨⟨(R u32 Z778 32),Z4108,(R u32 Z778 32),(R u32 Z778 32)⟩,Z1723,Z2567,Z3587⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3861,(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z1018 u92 92),(R u101 Z1941 101),Z2786⟩,⟨⟨(R u71 Z367 71),Z3952,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1209,(R Z2222 u123 123),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z647 u69 69),Z4032,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u32 Z1515 32),Z2380,Z3328⟩,⟨⟨(R u65 Z840 65),Z4128,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1758,Z2620,Z3645⟩⟩,⟨⟨⟨Z163,Z3883,Z163,Z163⟩,Z1058,(R u56 Z2030 56),(R u63 Z2824 63)⟩,⟨⟨Z450,Z3973,Z450,Z450⟩,(R (R (R (R Z1337 u74 74) u89 89) u92 92) u122 122),Z2239,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z702,Z4053,Z702,Z702⟩,(R Z1552 u96 96),Z2442,Z3417⟩,⟨⟨Z882,Z4151,Z882,Z882⟩,Z1819,(R u56 Z2654 56),Z3708⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3908,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1125,(R u121 Z2106 121),(R u57 Z2915 57)⟩,⟨⟨Z525,Z3992,Z525,Z525⟩,(R u32 (R u28 Z1401 28) 32),Z2330,Z3183⟩,⟨⟨(R u71 Z745 71),Z4087,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u32 (R u28 Z1607 28) 32),(R u57 Z2493 57),Z3503⟩,⟨Z906,(R Z1865 u108 108),Z2688,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,(R u1 Z5 1),(R u1 Z5 1)⟩,Z913,(R Z1870 u108 108),(R Z2699 u120 120)⟩,⟨⟨(R Z296 u69 69),Z3920,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1132 7),Z2138,(R u57 Z2920 57)⟩,⟨⟨Z540,Z3999,Z540,Z540⟩,(R u28 Z1409 28),Z2339,Z3199⟩,⟨⟨Z758,Z4092,Z758,Z758⟩,(R u32 (R u28 Z1623 28) 32),(R u121 Z2519 121),Z3527⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R u1 Z37 1),(R u1 Z37 1)⟩,Z966,(R u37 Z1909 37),(R u56 Z2757 56)⟩,⟨⟨(R u7 Z339 7),Z3940,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u56 (R u32 Z1191 32) 56),Z2191,(R u57 Z2949 57)⟩,⟨⟨Z599,Z4020,Z599,Z599⟩,Z1500,Z2366,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨Z797,Z4115,Z797,Z797⟩,Z1729,(R Z2588 u122 122),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1023,(R u37 (R u7 Z1973 7) 37),Z2799⟩,⟨⟨Z387,Z3958,Z387,Z387⟩,(R u57 Z1248 57),Z2228,Z3052⟩,⟨⟨Z663,Z4039,Z663,Z663⟩,Z1533,(R u63 Z2392 63),Z3341⟩,⟨⟨(R u65 Z856 65),Z4135,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1763,(R Z2642 u123 123),Z3656⟩⟩,⟨⟨⟨Z182,Z3896,Z182,Z182⟩,Z1083,(R Z2061 u120 120),(R Z2858 u127 127)⟩,⟨⟨Z458,Z3980,Z458,Z458⟩,(R u28 Z1343 28),(R u37 Z2278 37),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z713 7),Z4058,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u63 (R u32 Z1562 32) 63),(R Z2460 u64 64),Z3446⟩,⟨⟨Z891,Z4160,Z891,Z891⟩,Z1829,(R u56 Z2660 56),Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3782,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,(R u101 Z1891 101),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z306 7),Z3924,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1149 7),Z2142,(R u57 Z2924 57)⟩,⟨⟨(R u28 Z549 28),Z4004,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u28 Z1418 28),Z2344,(R Z3207 u122 122)⟩,⟨⟨(R u32 Z770 32),Z4098,(R u32 Z770 32),(R u32 Z770 32)⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2532 121),Z3543⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u28 Z972 28),(R u101 Z1932 101),(R u56 Z2766 56)⟩,⟨⟨(R u7 Z344 7),Z3944,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u32 Z1196 32),Z2196,(R u57 Z2953 57)⟩,⟨⟨(R Z621 u5 5),Z4024,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u32 Z1504 32),Z2371,Z3319⟩,⟨⟨Z811,Z4119,Z811,Z811⟩,Z1749,(R Z2593 u122 122),Z3617⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,Z1032,(R u101 (R u71 Z1999 71) 101),(R Z2805 u120 120)⟩,⟨⟨(R u1 Z405 1),Z3963,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u28 Z1290 28),Z2232,(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z678,Z4043,Z678,Z678⟩,Z1543,Z2415,Z3373⟩,⟨⟨Z871,Z4141,Z871,Z871⟩,Z1788,Z2647,Z3665⟩⟩,⟨⟨⟨Z187,Z3901,Z187,Z187⟩,Z1102,(R u57 Z2074 57),(R u56 Z2869 56)⟩,⟨⟨Z493,Z3985,Z493,Z493⟩,(R (R Z1388 u89 89) u92 92),(R u101 Z2304 101),(R u121 Z3150 121)⟩,⟨⟨(R u7 Z722 7),Z4063,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u63 Z1569 63),Z2477,Z3465⟩,⟨Z897,Z1842,(R u56 Z2666 56),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,Z945,(R u101 Z1898 101),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z327 71),Z3928,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1165 71),(R (R (R Z2166 u74 74) u108 108) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R u28 Z563 28),Z4009,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1475,Z2348,(R u63 Z3229 63)⟩,⟨⟨(R u32 Z774 32),Z4105,(R u32 Z774 32),(R u32 Z774 32)⟩,(R u101 (R u65 Z1703 65) 101),Z2564,Z3582⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1006,(R u101 Z1938 101),Z2771⟩,⟨⟨(R u71 Z363 71),Z3949,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u56 (R u32 Z1200 32) 56),(R (R Z2219 u108 108) u123 123),(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z631,Z4028,Z631,Z631⟩,(R u32 Z1512 32),Z2375,Z3324⟩,⟨⟨(R u1 Z823 1),Z4123,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1754,Z2616,Z3632⟩⟩,⟨⟨⟨Z159,Z3880,Z159,Z159⟩,Z1050,(R u56 Z2025 56),(R u56 Z2813 56)⟩,⟨⟨Z444,Z3970,Z444,Z444⟩,(R u28 Z1304 28),Z2236,(R u57 Z3110 57)⟩,⟨⟨(R Z699 u74 74),Z4048,(R Z699 u74 74),(R Z699 u74 74)⟩,(R Z1547 u96 96),Z2437,Z3386⟩,⟨⟨Z879,Z4147,Z879,Z879⟩,Z1814,Z2651,Z3689⟩⟩,⟨⟨⟨Z264,Z3905,Z264,Z264⟩,Z1121,(R u121 Z2096 121),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z520,Z3989,Z520,Z520⟩,(R u32 (R u28 Z1395 28) 32),(R u101 Z2316 101),(R Z3180 u64 64)⟩,⟨⟨(R u71 Z739 71),Z4084,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1591,(R Z2486 u108 108),Z3496⟩,⟨Z903,Z1848,Z2682,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3823,(R u65 Z33 65),(R u65 Z33 65)⟩,Z952,Z1905,Z2748⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3934,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1172 71),Z2170,(R u121 Z2942 121)⟩,⟨⟨(R (R (R Z595 u74 74) u92 92) u108 108),Z4014,(R (R (R Z595 u74 74) u92 92) u108 108),(R (R (R Z595 u74 74) u92 92) u108 108)⟩,(R Z1495 u89 89),Z2359,(R (R u63 Z3234 63) u64 64)⟩,⟨⟨Z780,Z4109,Z780,Z780⟩,Z1724,Z2570,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1019,Z1957,Z2788⟩,⟨⟨(R u71 Z368 71),Z3953,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1220,Z2224,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R Z651 u69 69),Z4034,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u32 Z1516 32),Z2382,Z3331⟩,⟨⟨(R u65 Z843 65),Z4129,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1759,Z2623,Z3647⟩⟩,⟨⟨⟨Z164,Z3884,Z164,Z164⟩,Z1060,(R u56 Z2031 56),Z2845⟩,⟨⟨Z452,Z3974,Z452,Z452⟩,(R (R (R (R Z1338 u74 74) u89 89) u92 92) u122 122),Z2240,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z703 u74 74),Z4054,(R Z703 u74 74),(R Z703 u74 74)⟩,Z1553,Z2453,Z3424⟩,⟨⟨Z883,Z4153,Z883,Z883⟩,Z1821,Z2655,Z3710⟩⟩,⟨⟨⟨Z284,Z3914,Z284,Z284⟩,Z1126,(R u121 Z2109 121),(R u57 Z2916 57)⟩,⟨⟨Z526,Z3993,Z526,Z526⟩,(R u28 Z1404 28),Z2332,(R Z3184 u64 64)⟩,⟨⟨(R u71 Z746 71),Z4088,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u32 (R u28 Z1611 28) 32),(R u57 Z2497 57),Z3506⟩,⟨Z907,(R Z1866 u108 108),Z2689,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,(R u1 Z6 1),(R u1 Z6 1)⟩,Z915,(R u37 (R Z1888 u5 5) 37),(R u37 Z2703 37)⟩,⟨⟨(R Z297 u69 69),Z3921,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u7 Z1139 7),Z2139,(R u57 Z2921 57)⟩,⟨⟨Z541,Z4000,Z541,Z541⟩,(R u32 (R u28 Z1411 28) 32),Z2340,Z3200⟩,⟨⟨(R u32 Z761 32),Z4093,(R u32 Z761 32),(R u32 Z761 32)⟩,(R (R u32 Z1630 32) u64 64),(R u121 Z2523 121),Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R u1 Z38 1),(R u1 Z38 1)⟩,Z968,(R u37 Z1910 37),Z2760⟩,⟨⟨(R u7 Z340 7),Z3941,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u32 Z1193 32),Z2193,(R u57 Z2950 57)⟩,⟨⟨Z602,Z4021,Z602,Z602⟩,(R u32 Z1501 32),Z2367,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z802,Z4116,Z802,Z802⟩,Z1732,(R Z2589 u122 122),Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3873,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1025,(R u37 (R u7 Z1974 7) 37),(R Z2801 u120 120)⟩,⟨⟨(R u1 Z389 1),Z3960,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1253 57),Z2229,(R Z3073 u64 64)⟩,⟨⟨Z665,Z4040,Z665,Z665⟩,Z1534,(R u63 Z2394 63),Z3351⟩,⟨⟨(R Z859 u89 89),Z4137,(R Z859 u89 89),(R Z859 u89 89)⟩,Z1765,(R Z2644 u123 123),Z3658⟩⟩,⟨⟨⟨Z183,Z3898,Z183,Z183⟩,Z1089,Z2064,(R u56 Z2862 56)⟩,⟨⟨Z459,Z3981,Z459,Z459⟩,(R u28 Z1349 28),(R u37 Z2285 37),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z714 7),Z4059,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u63 (R u32 Z1563 32) 63),(R Z2461 u64 64),Z3451⟩,⟨⟨Z892,Z4165,Z892,Z892⟩,Z1831,Z2661,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,Z932,(R u101 Z1892 101),(R u37 Z2719 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3925,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1151,Z2143,(R u57 Z2925 57)⟩,⟨⟨(R u28 Z552 28),Z4005,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1447,Z2345,(R Z3209 u122 122)⟩,⟨⟨Z771,Z4099,Z771,Z771⟩,(R u37 (R u1 Z1678 1) 37),Z2541,Z3563⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,(R u1 Z45 1),(R u1 Z45 1)⟩,Z993,(R u101 Z1934 101),(R u56 Z2767 56)⟩,⟨⟨Z360,Z3946,Z360,Z360⟩,(R u56 (R u32 Z1197 32) 56),Z2211,(R u57 Z2954 57)⟩,⟨⟨(R Z625 u5 5),Z4025,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1508,Z2372,Z3321⟩,⟨⟨(R u1 Z814 1),Z4120,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1751,Z2594,Z3618⟩⟩,⟨⟨⟨Z152,Z3877,Z152,Z152⟩,Z1041,(R u101 (R u71 Z2000 71) 101),Z2806⟩,⟨⟨(R u65 Z424 65),Z3964,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u28 Z1291 28),Z2233,(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z682,Z4044,Z682,Z682⟩,Z1544,(R Z2432 u127 127),Z3382⟩,⟨⟨Z873,Z4142,Z873,Z873⟩,Z1791,(R u56 Z2648 56),Z3666⟩⟩,⟨⟨⟨Z190,Z3902,Z190,Z190⟩,Z1112,(R u57 Z2076 57),(R u56 Z2875 56)⟩,⟨⟨Z506,Z3986,Z506,Z506⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u101 Z2310 101),(R Z3155 u127 127)⟩,⟨⟨Z728,Z4079,Z728,Z728⟩,(R u63 Z1571 63),Z2481,Z3469⟩,⟨Z899,Z1843,Z2675,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,Z947,(R u101 Z1899 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z330 71),Z3929,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1167 71),(R (R (R Z2167 u74 74) u108 108) u122 122),(R u57 Z2929 57)⟩,⟨⟨Z568,Z4010,Z568,Z568⟩,Z1487,Z2353,(R u63 Z3231 63)⟩,⟨⟨(R u32 Z775 32),Z4106,(R u32 Z775 32),(R u32 Z775 32)⟩,(R u101 (R u65 Z1704 65) 101),Z2565,Z3585⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1012,(R u101 Z1939 101),Z2772⟩,⟨⟨(R u71 Z365 71),Z3950,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u56 Z1201 56),(R (R Z2220 u108 108) u123 123),(R u57 Z3001 57)⟩,⟨⟨Z635,Z4029,Z635,Z635⟩,(R u32 Z1513 32),Z2376,Z3325⟩,⟨⟨(R u1 Z825 1),Z4126,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1755,Z2618,Z3635⟩⟩,⟨⟨⟨Z160,Z3881,Z160,Z160⟩,Z1051,(R u56 Z2028 56),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z446,Z3971,Z446,Z446⟩,Z1313,Z2237,(R u57 Z3111 57)⟩,⟨⟨(R Z700 u74 74),Z4051,(R Z700 u74 74),(R Z700 u74 74)⟩,(R Z1548 u96 96),Z2439,Z3390⟩,⟨⟨Z880,Z4148,Z880,Z880⟩,Z1817,(R u56 Z2652 56),Z3691⟩⟩,⟨⟨⟨Z267,Z3906,Z267,Z267⟩,Z1123,(R u121 Z2100 121),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z522,Z3990,Z522,Z522⟩,(R u32 (R u28 Z1399 28) 32),(R u101 Z2317 101),(R Z3181 u64 64)⟩,⟨⟨(R u71 Z740 71),Z4085,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1603 u96 96) u127 127),Z2488,Z3500⟩,⟨Z904,Z1854,Z2683,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3826,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z954,(R u37 Z1906 37),Z2753⟩,⟨⟨Z334,Z3935,Z334,Z334⟩,(R u71 Z1174 71),Z2172,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R (R (R Z596 u74 74) u92 92) u108 108),Z4015,(R (R (R Z596 u74 74) u92 92) u108 108),(R (R (R Z596 u74 74) u92 92) u108 108)⟩,(R Z1496 u89 89),Z2361,(R (R u63 Z3235 63) u64 64)⟩,⟨⟨Z785,Z4111,Z785,Z785⟩,Z1726,Z2579,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1020 u92 92),Z1958,Z2796⟩,⟨⟨(R u71 Z369 71),Z3954,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1232 u96 96) u120 120),Z2225,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z652,Z4036,Z652,Z652⟩,Z1520,Z2383,Z3333⟩,⟨⟨(R u65 Z847 65),Z4132,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1760,Z2624,Z3651⟩⟩,⟨⟨⟨Z178,Z3885,Z178,Z178⟩,Z1067,Z2033,(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z453,Z3975,Z453,Z453⟩,(R (R (R Z1339 u74 74) u89 89) u122 122),Z2241,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R Z704 u74 74),Z4055,(R Z704 u74 74),(R Z704 u74 74)⟩,(R u32 Z1554 32),(R Z2456 u64 64),Z3427⟩,⟨⟨Z884,Z4155,Z884,Z884⟩,Z1822,Z2657,Z3712⟩⟩,⟨⟨⟨Z287,Z3915,Z287,Z287⟩,Z1127,Z2112,(R u57 Z2917 57)⟩,⟨⟨Z529,Z3994,Z529,Z529⟩,(R u32 (R u28 Z1405 28) 32),Z2333,Z3187⟩,⟨⟨(R u71 Z748 71),Z4089,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u32 (R u28 Z1612 28) 32),(R u57 Z2499 57),Z3515⟩,⟨Z908,Z1867,Z2693,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3778,(R u1 Z7 1),(R u1 Z7 1)⟩,Z917,(R u101 Z1889 101),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z304 7),Z3922,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1141 7),Z2140,(R u57 Z2922 57)⟩,⟨⟨Z545,Z4001,Z545,Z545⟩,(R u32 (R u28 Z1412 28) 32),Z2341,(R Z3205 u122 122)⟩,⟨⟨(R u32 Z764 32),Z4094,(R u32 Z764 32),(R u32 Z764 32)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2525 121),Z3531⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,(R u37 Z1912 37),(R u56 Z2764 56)⟩,⟨⟨(R u7 Z341 7),Z3942,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1194,Z2194,(R u57 Z2951 57)⟩,⟨⟨Z605,Z4022,Z605,Z605⟩,(R u32 Z1502 32),Z2368,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨(R Z808 u96 96),Z4117,(R Z808 u96 96),(R Z808 u96 96)⟩,Z1734,(R Z2591 u122 122),Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3874,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1028,(R u101 (R u71 Z1988 71) 101),(R Z2802 u120 120)⟩,⟨⟨(R u1 Z392 1),Z3961,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u57 Z1254 57),Z2230,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z673,Z4041,Z673,Z673⟩,Z1535,(R u63 Z2401 63),Z3353⟩,⟨⟨Z864,Z4138,Z864,Z864⟩,Z1773,(R Z2645 u123 123),Z3661⟩⟩,⟨⟨⟨Z184,Z3899,Z184,Z184⟩,Z1097,(R u57 Z2067 57),(R u56 Z2863 56)⟩,⟨⟨Z460,Z3982,Z460,Z460⟩,Z1367,(R u37 Z2294 37),(R u121 Z3138 121)⟩,⟨⟨(R u7 Z719 7),Z4060,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u63 Z1566 63),Z2464,Z3452⟩,⟨Z894,Z1839,Z2663,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,Z935,(R u101 Z1895 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z320 71),Z3926,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1161 71),Z2148,(R u57 Z2926 57)⟩,⟨⟨(R u28 Z558 28),Z4007,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1469,Z2346,(R Z3210 u122 122)⟩,⟨⟨(R u32 Z772 32),Z4100,(R u32 Z772 32),(R u32 Z772 32)⟩,(R u101 (R u65 Z1692 65) 101),Z2562,Z3570⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,(R u65 Z62 65),(R u65 Z62 65)⟩,Z999,(R u101 Z1936 101),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z361 71),Z3947,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u56 Z1198 56),Z2214,(R u57 Z2955 57)⟩,⟨⟨Z626,Z4026,Z626,Z626⟩,Z1510,Z2373,Z3322⟩,⟨⟨(R u1 Z817 1),Z4121,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1752,Z2600,Z3619⟩⟩,⟨⟨⟨Z153,Z3878,Z153,Z153⟩,(R Z1046 u5 5),Z2011,(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u65 Z428 65),Z3967,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u28 Z1300 28),Z2234,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z687,Z4045,Z687,Z687⟩,Z1545,(R Z2434 u127 127),Z3384⟩,⟨⟨Z875,Z4144,Z875,Z875⟩,Z1799,Z2649,Z3668⟩⟩,⟨⟨⟨Z247,Z3903,Z247,Z247⟩,Z1115,(R u57 Z2080 57),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z514,Z3987,Z514,Z514⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u101 Z2311 101),Z3158⟩,⟨⟨(R u71 Z733 71),Z4080,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u63 Z1572 63),(R Z2482 u108 108),Z3470⟩,⟨Z901,Z1844,Z2677,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3791,(R u65 Z31 65),(R u65 Z31 65)⟩,Z948,(R u101 Z1901 101),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z331 71),Z3930,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1169 71),(R (R Z2168 u74 74) u122 122),(R u121 Z2939 121)⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z4011,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,Z1489,Z2354,(R (R u63 Z3232 63) u64 64)⟩,⟨⟨(R u32 Z777 32),Z4107,(R u32 Z777 32),(R u32 Z777 32)⟩,Z1712,Z2566,Z3586⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3860,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1017 u92 92),(R u101 Z1940 101),Z2784⟩,⟨⟨(R u71 Z366 71),Z3951,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u56 (R u32 Z1202 32) 56),(R (R Z2221 u108 108) u123 123),(R u57 Z3002 57)⟩,⟨⟨Z637,Z4031,Z637,Z637⟩,(R u32 Z1514 32),Z2379,Z3327⟩,⟨⟨(R u1 Z828 1),Z4127,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1756,Z2619,Z3644⟩⟩,⟨⟨⟨Z162,Z3882,Z162,Z162⟩,Z1054,Z2029,(R u63 Z2817 63)⟩,⟨⟨Z447,Z3972,Z447,Z447⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2238,(R u57 Z3112 57)⟩,⟨⟨(R Z701 u74 74),Z4052,(R Z701 u74 74),(R Z701 u74 74)⟩,(R Z1550 u96 96),Z2440,Z3397⟩,⟨⟨Z881,Z4150,Z881,Z881⟩,Z1818,(R u56 Z2653 56),Z3707⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3907,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1124,(R u121 Z2102 121),(R u57 Z2914 57)⟩,⟨⟨Z523,Z3991,Z523,Z523⟩,(R u32 (R u28 Z1400 28) 32),Z2329,(R Z3182 u64 64)⟩,⟨⟨(R u71 Z742 71),Z4086,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1604 u96 96) u127 127),(R u57 Z2490 57),Z3501⟩,⟨Z905,Z1860,Z2687,Z3759⟩⟩⟩,⟨⟨⟨⟨Z35,Z3827,Z35,Z35⟩,Z958,(R u37 Z1907 37),(R u56 Z2754 56)⟩,⟨⟨(R u7 Z336 7),Z3936,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1175 71),Z2175,(R u57 Z2947 57)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4017,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R Z1498 u89 89),Z2362,(R (R u63 Z3236 63) u64 64)⟩,⟨⟨Z791,Z4112,Z791,Z791⟩,Z1727,Z2580,Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1021 u92 92),(R u37 (R u7 Z1962 7) 37),Z2797⟩,⟨⟨(R u71 Z370 71),Z3955,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1233 u96 96) u120 120),Z2226,(R u57 Z3013 57)⟩,⟨⟨Z654,Z4037,Z654,Z654⟩,Z1531,(R u63 Z2385 63),Z3337⟩,⟨⟨(R u65 Z849 65),Z4133,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1761,Z2630,Z3652⟩⟩,⟨⟨⟨Z179,Z3886,Z179,Z179⟩,(R Z1072 u69 69),Z2048,(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z456,Z3977,Z456,Z456⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),Z2242,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z707 7),Z4056,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u63 (R u32 Z1557 32) 63),(R Z2458 u64 64),Z3434⟩,⟨⟨Z885,Z4156,Z885,Z885⟩,Z1823,(R u56 Z2658 56),Z3713⟩⟩,⟨⟨⟨Z290,Z3916,Z290,Z290⟩,Z1128,Z2117,(R u57 Z2918 57)⟩,⟨⟨Z535,Z3996,Z535,Z535⟩,(R u32 (R u28 Z1406 28) 32),Z2335,Z3193⟩,⟨⟨(R u71 Z749 71),Z4090,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u32 (R u28 Z1617 28) 32),(R u57 Z2503 57),Z3519⟩,⟨Z909,(R Z1868 u108 108),(R Z2696 u120 120),Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2468359 ok2468359)
