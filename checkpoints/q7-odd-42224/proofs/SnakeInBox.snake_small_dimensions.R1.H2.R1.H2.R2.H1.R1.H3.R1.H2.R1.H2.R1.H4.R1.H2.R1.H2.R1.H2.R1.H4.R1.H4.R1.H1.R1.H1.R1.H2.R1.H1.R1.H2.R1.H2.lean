import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 97318390276241) (lf 69826438291503) (lf 12080070708)) (node (lf 1543675923) (lf 69823216672799) (lf 3195163) (lf 2031811)) (node (lf 87971467575444) (lf 5704933395) (lf 3375461) (lf 87971467575444)) (node (lf 8412490009117514285188) (lf 6778806307) (lf 85772107743256) (lf 8412490009117514285188))) (node (node (lf 13221601413) (lf 93091568025196665124454420) (lf 7852564565) (lf 12214362166)) (node (lf 99516071190675) (lf 1614019) (lf 3359031) (lf 14227783764)) (node (lf 53328528793629) (lf 14295793812) (lf 3457393) (lf 53328528793629)) (node (lf 1384489) (lf 108203214782563847118569510) (lf 16644243480) (lf 1384489))) (node (node (lf 2751602697) (lf 3691421721) (lf 2040049) (lf 704570)) (node (lf 7822230218758660702340) (lf 113263053914246) (lf 3342663) (lf 16644833376)) (node (lf 106113677893777) (lf 136904298930389) (lf 3473791) (lf 106113677893777)) (node (lf 11678343330) (lf 7047258153) (lf 16644276252) (lf 11678343330))) (node (node (lf 1302673) (lf 33539064504349) (lf 3514795) (lf 131954281152576)) (node (lf 720660063086346376) (lf 13758931085) (lf 3539285) (lf 720660063086346376)) (node (lf 55528894341157) (lf 51132995575837) (lf 1597575) (lf 55528894341157)) (node (lf 16040452263) (lf 7449960547) (lf 131952670539816) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 132503030800529) (lf 13577312605488510992432) (lf 12080242740)) (node (lf 84672462880915) (lf 1581121) (lf 3211559) (lf 704591)) (node (lf 2214846491) (lf 46734814781461) (lf 3506533) (lf 2214846491)) (node (lf 56628003282983) (lf 107598678076773038304280612) (lf 100065759117336) (lf 56628003282983))) (node (node (lf 7231862348606289805445) (lf 12148048020) (lf 8523800663) (lf 116560447045686)) (node (lf 117110136283283) (lf 6778626117) (lf 3359035) (lf 131955623329876)) (node (lf 35736342732817) (lf 103367511432038939215052822) (lf 3359091) (lf 35736342732817)) (node (lf 92919941079177) (lf 1071984270166769830) (lf 98966515908636) (lf 92919941079177))) (node (node (lf 92919001325701) (lf 4362510377) (lf 1974465) (lf 16107044922)) (node (lf 100615582834835) (lf 12101532535098593296392) (lf 3457353) (lf 16644866148)) (node (lf 1335331) (lf 136354476007636) (lf 10201653272) (lf 1335331)) (node (lf 96768634470540) (lf 128108608659625) (lf 100066832859176) (lf 96768634470540))) (node (node (lf 1695903) (lf 35738221912093) (lf 3227913) (lf 14227767363)) (node (lf 972865490711117960) (lf 909391) (lf 3473751) (lf 972865490711117960)) (node (lf 125905424130211) (lf 69825498701855) (lf 704519) (lf 125905424130211)) (node (lf 35737416605737) (lf 62129722712165) (lf 100067101294636) (lf 35737416605737)))) (node (node (node (lf 1597603) (lf 3557187619) (lf 958563) (lf 123157382692916)) (node (lf 46732801122323) (lf 12953575601) (lf 3506473) (lf 15435874383)) (node (lf 6375596055) (lf 102762974708232082422267924) (lf 3424615) (lf 6375596055)) (node (lf 127004935774371) (lf 15571132612) (lf 13087473688) (lf 127004935774371))) (node (node (lf 581639) (lf 105015642742935) (lf 7986667575) (lf 126456051843126)) (node (lf 99516071190661) (lf 125908377247941) (lf 3350935) (lf 15301640278)) (node (lf 53330676293649) (lf 48934106603545) (lf 3449251) (lf 53330676293649)) (node (lf 1044931881915957412) (lf 1908841) (lf 13087506460) (lf 1044931881915957412))) (node (node (lf 24740957921293) (lf 1405152774043533336) (lf 136355549806784) (lf 13087801408)) (node (lf 1253401) (lf 1679555) (lf 3293515) (lf 15436071014)) (node (lf 11476983971) (lf 6376087579) (lf 11543830572) (lf 11476983971)) (node (lf 3288719399) (lf 132506789388457) (lf 13087604776) (lf 3288719399))) (node (node (lf 2214731785) (lf 69823350956091) (lf 3260687) (lf 15033172035)) (node (lf 50031738724379) (lf 62128917192781) (lf 3318163) (lf 50031738724379)) (node (lf 95119098552453) (lf 53332690051153) (lf 15301927012) (lf 95119098552453)) (node (lf 35737416572945) (lf 62129722662957) (lf 116559775957036) (lf 35737416572945)))) (node (node (node (lf 78582687194285503361908741) (lf 3959840787) (lf 811091) (lf 16644472884)) (node (lf 46731190509573) (lf 565315) (lf 3424565) (lf 2031695)) (node (lf 12819095707) (lf 14497259716) (lf 3285391) (lf 12819095707)) (node (lf 127005875364007) (lf 1892455) (lf 123155503644696) (lf 127005875364007))) (node (node (lf 1630343) (lf 12282282134) (lf 1720444884563640382) (lf 12885426234)) (node (lf 117108525670533) (lf 1026932878448541828) (lf 3506497) (lf 1032278)) (node (lf 123705863954585) (lf 6510288981) (lf 3359103) (lf 123705863954585)) (node (lf 1400875) (lf 7584161895) (lf 123155772080156) (lf 1400875))) (node (node (lf 112711552868493) (lf 35738222026805) (lf 3350935) (lf 12885606464)) (node (lf 84122774184073) (lf 7315529805) (lf 3391829) (lf 84122774184073)) (node (lf 29140078370853) (lf 51133398294557) (lf 12214919222) (lf 29140078370853)) (node (lf 16040468655) (lf 1117024664621465768) (lf 11274993704) (lf 16040468655))) (node (node (lf 11879456905) (lf 69823216705591) (lf 3227927) (lf 15436636262)) (node (lf 1286173) (lf 62128917192721) (lf 3473761) (lf 1286173)) (node (lf 125905424130181) (lf 12986944728738332016672) (lf 16107233392) (lf 125905424130181)) (node (lf 97318524526761) (lf 69826572574827) (lf 131952938975276) (lf 97318524526761))))) (node (node (node (node (lf 1106053) (lf 132503030833321) (lf 131957436039342) (lf 105565196386356)) (node (lf 1812127763) (lf 106115691372719) (lf 3326235) (lf 1597566)) (node (lf 87971467575436) (lf 6107619411) (lf 3391845) (lf 87971467575436)) (node (lf 8412526040113556504708) (lf 7181492323) (lf 92369177608216) (lf 8412526040113556504708))) (node (node (lf 11074183301) (lf 12148048020) (lf 7852564533) (lf 13087719478)) (node (lf 117108257235091) (lf 1630403) (lf 3211577) (lf 123159530176596)) (node (lf 53330676293663) (lf 103367511432038939215151174) (lf 3482023) (lf 53330676293663)) (node (lf 2751766537) (lf 108203214782563297027211302) (lf 10201579544) (lf 2751766537))) (node (node (lf 2751668233) (lf 4362526761) (lf 2040033) (lf 15033172026)) (node (lf 1237015) (lf 5436399685) (lf 3375433) (lf 15033417824)) (node (lf 106113677861009) (lf 123709622493337) (lf 3506559) (lf 106113677861009)) (node (lf 1417261) (lf 7584161833) (lf 10470015004) (lf 1417261))) (node (node (lf 1433745) (lf 33539064438813) (lf 3547567) (lf 16644571200)) (node (lf 972865490711134356) (lf 663631) (lf 3359063) (lf 972865490711134356)) (node (lf 55528894275589) (lf 53332690034775) (lf 1695879) (lf 55528894275589)) (node (lf 16040583343) (lf 7449960491) (lf 16644374568) (lf 16040583343)))) (node (node (node (lf 1335431) (lf 8855301943827497320592) (lf 13577312605488242360368) (lf 13893009460)) (node (lf 1220629) (lf 4362592305) (lf 3260711) (lf 1695830)) (node (lf 6375612447) (lf 102762974726248130400632900) (lf 3539301) (lf 6375612447)) (node (lf 56628540153895) (lf 107598382910851810972958756) (lf 10201022488) (lf 56628540153895))) (node (node (lf 73735) (lf 12148048020) (lf 8523800631) (lf 12214517814)) (node (lf 86321931657349) (lf 6778691653) (lf 3391803) (lf 16644735060)) (node (lf 53328528777233) (lf 1777753) (lf 3391859) (lf 53328528777233)) (node (lf 128104447402149) (lf 127558852591782) (lf 100066027552796) (lf 128104447402149))) (node (node (lf 92919001391241) (lf 4362510361) (lf 1843393) (lf 2031674)) (node (lf 100615985504407) (lf 12101532535098593280008) (lf 3490121) (lf 15301853284)) (node (lf 6644129827) (lf 123159866671256) (lf 10470088732) (lf 6644129827)) (node (lf 95119165653132) (lf 136905372803303) (lf 11274764328) (lf 95119165653132))) (node (node (lf 1695919) (lf 33538661785629) (lf 3162383) (lf 14228676692)) (node (lf 1269787) (lf 1695943) (lf 3490135) (lf 1269787)) (node (lf 99517413499043) (lf 69825364451415) (lf 1106006) (lf 99517413499043)) (node (lf 62125695672361) (lf 62129722712109) (lf 11543199788) (lf 62125695672361)))) (node (node (node (lf 873787397950718084) (lf 3557187603) (lf 958547) (lf 125356405981236)) (node (lf 46731190542357) (lf 12953575585) (lf 3522857) (lf 15436734566)) (node (lf 10805829783) (lf 102762974726246480931749908) (lf 3457383) (lf 10805829783)) (node (lf 100617059377319) (lf 15571132580) (lf 10201194520) (lf 100617059377319))) (node (node (lf 1122439) (lf 104465886920854) (lf 16712016089) (lf 131953610063926)) (node (lf 117108257235077) (lf 117111747289221) (lf 3375425) (lf 15435874390)) (node (lf 87045020344130017658339344) (lf 6510288983) (lf 3187075) (lf 87045020344130017658339344)) (node (lf 1044928033423917192) (lf 62129454243941) (lf 13892812828) (lf 1044928033423917192))) (node (node (lf 24740957888517) (lf 11584834534455804051498) (lf 3195139) (lf 12885549120)) (node (lf 2214797321) (lf 13826097346) (lf 3342667) (lf 16644964464)) (node (lf 93469629776035) (lf 12765570287955625000986) (lf 12080021511) (lf 93469629776035)) (node (lf 7449485359) (lf 136904835899561) (lf 11274936360) (lf 7449485359))) (node (node (lf 5435957257) (lf 69823350956087) (lf 3326223) (lf 15033983072)) (node (lf 10404368998033204142098) (lf 7584096337) (lf 3375457) (lf 10404368998033204142098)) (node (lf 125905692598437) (lf 53332690051105) (lf 15435874311) (lf 125905692598437)) (node (lf 62126769446953) (lf 62129722466349) (lf 11543429164) (lf 62126769446953)))) (node (node (node (lf 11074084997) (lf 1482805) (lf 811059) (lf 12080627764)) (node (lf 46732801187861) (lf 581699) (lf 3473717) (lf 2031823)) (node (lf 12819095703) (lf 118761551593620) (lf 3375473) (lf 12819095703)) (node (lf 6715398561535624495238) (lf 108203214782563847118798918) (lf 125354526933016) (lf 6715398561535624495238))) (node (node (lf 1122313) (lf 104465886920854) (lf 1720444884563509310) (lf 1597498)) (node (lf 117110136348821) (lf 1630279) (lf 3522881) (lf 125359358771296)) (node (lf 88521223381137) (lf 53332287332377) (lf 3383707) (lf 88521223381137)) (node (lf 32438747504683) (lf 7047274537) (lf 125354795368476) (lf 32438747504683))) (node (node (lf 95118293049477) (lf 35738222026797) (lf 3391749) (lf 123158187999296)) (node (lf 119307280507029) (lf 5436448781) (lf 3424597) (lf 119307280507029)) (node (lf 24741763391493) (lf 53332555767885) (lf 1105978) (lf 24741763391493)) (node (lf 11745452199) (lf 1117024664621449384) (lf 123156577386536) (lf 11745452199))) (node (node (lf 11879587985) (lf 69823216705583) (lf 3277079) (lf 16107044931)) (node (lf 51129505521691) (lf 101553901350691461298487312) (lf 3490145) (lf 51129505521691)) (node (lf 99517413499013) (lf 12986944727638820388896) (lf 2031623) (lf 99517413499013)) (node (lf 106114751783081) (lf 69826572574823) (lf 16644407340) (lf 106114751783081))))) (node (node (node (node (lf 1204357) (lf 106114751733905) (lf 1974385) (lf 12080144436)) (node (lf 10134659219) (lf 106115691372703) (lf 3522845) (lf 14227767375)) (node (lf 87971467526284) (lf 5839151123) (lf 3424613) (lf 87971467526284)) (node (lf 1368103) (lf 6913024035) (lf 94568200896536) (lf 1368103))) (node (node (lf 13221666949) (lf 1482916) (lf 7852433461) (lf 12214460470)) (node (lf 99516339626131) (lf 1613893) (lf 3277113) (lf 125358553464916)) (node (lf 35736342732825) (lf 103367511432038939215151126) (lf 3506545) (lf 35736342732825)) (node (lf 3288670217) (lf 130857454854342) (lf 92369446043676) (lf 3288670217))) (node (node (lf 79790579942186610048679940) (lf 4362526745) (lf 2040001) (lf 15301640250)) (node (lf 84022336846697872777953286) (lf 12101532535098593296452) (lf 3408201) (lf 126459138850916)) (node (lf 123705863905425) (lf 136903762026649) (lf 3539327) (lf 123705863905425)) (node (lf 59926672416811) (lf 132506789404901) (lf 94569274638376) (lf 59926672416811))) (node (node (lf 1302663) (lf 35738221977645) (lf 3383707) (lf 12885934144)) (node (lf 972861642219094152) (lf 647239) (lf 3408215) (lf 972861642219094152)) (node (lf 95119098552483) (lf 69825498701915) (lf 14227767303) (lf 95119098552483)) (node (lf 1450033) (lf 7181459499) (lf 11275321384) (lf 1450033)))) (node (node (node (lf 1335443) (lf 3691421747) (lf 13577312604388730732592) (lf 116560312827956)) (node (lf 29139004465171) (lf 4362592289) (lf 3375401) (lf 15034081376)) (node (lf 2080595991) (lf 102762089264516544363790356) (lf 3359079) (lf 2080595991)) (node (lf 88858040197222780681601030) (lf 107598678058756990325784612) (lf 105563317338136) (lf 88858040197222780681601030))) (node (node (lf 188423) (lf 1499191) (lf 7986798679) (lf 123157516910646)) (node (lf 99516339658901) (lf 5704818693) (lf 3473723) (lf 14228111444)) (node (lf 53330676293661) (lf 53332287348821) (lf 3424627) (lf 53330676293661)) (node (lf 128104447402121) (lf 1071984270166769830) (lf 10469457948) (lf 128104447402121))) (node (node (lf 756683911430455428) (lf 3557105689) (lf 16712081601) (lf 1032250)) (node (lf 711652314142883974) (lf 12175328519692063703106) (lf 3195211) (lf 131956831289446)) (node (lf 11208532131) (lf 136354476007576) (lf 11274616839) (lf 11208532131)) (node (lf 96768634421388) (lf 132506789404841) (lf 105564391079976) (lf 96768634421388))) (node (node (lf 927837191354318982) (lf 1564735) (lf 3211535) (lf 704579)) (node (lf 32437673631771) (lf 1958095) (lf 3539287) (lf 32437673631771)) (node (lf 125906229436579) (lf 69825364418591) (lf 15033171975) (lf 125906229436579)) (node (lf 35737416605713) (lf 59930565189677) (lf 105564659515436) (lf 35737416605713)))) (node (node (node (lf 1089541) (lf 3959873587) (lf 958515) (lf 126455917625396)) (node (lf 46732801155093) (lf 12953460897) (lf 3522861) (lf 16107044943)) (node (lf 12819112095) (lf 102762974726248130400518164) (lf 3506535) (lf 12819112095)) (node (lf 127005875314855) (lf 127558718357668) (lf 116558433779736) (lf 127005875314855))) (node (node (lf 1237127) (lf 12752183462) (lf 16712007896) (lf 16644489270)) (node (lf 117110136316053) (lf 125907840311429) (lf 3440961) (lf 16107044950)) (node (lf 88521357631641) (lf 53332287348761) (lf 3219847) (lf 88521357631641)) (node (lf 1044931881915957384) (lf 7047274597) (lf 116558702215196) (lf 1044931881915957384))) (node (node (lf 86321394720901) (lf 11584834534455804051482) (lf 3227907) (lf 13893107776)) (node (lf 84628054144109948558278664) (lf 1679437) (lf 3244369) (lf 16107159664)) (node (lf 1351717) (lf 53332555817045) (lf 12080701492) (lf 1351717)) (node (lf 7449468971) (lf 136905372803241) (lf 13892911144) (lf 7449468971))) (node (node (lf 82209907429036952849055752) (lf 69823350956079) (lf 3490065) (lf 15302418532)) (node (lf 87421711769747) (lf 6510223377) (lf 3408225) (lf 87421711769747)) (node (lf 99517145063557) (lf 12986944728738600517712) (lf 15436144742) (lf 99517145063557)) (node (lf 62125695639569) (lf 59930162339885) (lf 123156845821996) (lf 62125695639569)))) (node (node (node (lf 13221568645) (lf 3557187605) (lf 679987) (lf 12214288438)) (node (lf 46732801122309) (lf 680003) (lf 3506485) (lf 1032271)) (node (lf 1318945) (lf 14497259668) (lf 3408241) (lf 1318945)) (node (lf 8486285992611741450374) (lf 108203214782563847118798886) (lf 126454038577176) (lf 8486285992611741450374))) (node (node (lf 1140924421) (lf 4362526773) (lf 1720444884026638398) (lf 1695802)) (node (lf 117110136283269) (lf 6912925767) (lf 3547567) (lf 126458870415456)) (node (lf 106113677893785) (lf 5973385241) (lf 3408255) (lf 106113677893785)) (node (lf 32438613270563) (lf 7584161893) (lf 126454307012636) (lf 32438613270563))) (node (node (lf 918828891648401540) (lf 35738222026781) (lf 3416479) (lf 125357211287616)) (node (lf 119307817394327) (lf 7315628109) (lf 3473749) (lf 119307817394327)) (node (lf 55528357437477) (lf 53332555767837) (lf 12885426183) (lf 55528357437477)) (node (lf 12819226795) (lf 7449976939) (lf 125355600674856) (lf 12819226795))) (node (node (lf 7674638256168252833928) (lf 69823216705567) (lf 3326231) (lf 16107724912)) (node (lf 51129505521685) (lf 5839167571) (lf 3514795) (lf 51129505521685)) (node (lf 125906229502117) (lf 6913040483) (lf 2031751) (lf 125906229502117)) (node (lf 132503030849705) (lf 69826572574767) (lf 11543756844) (lf 132503030849705))))) (node (node (node (node (lf 1597573) (lf 132504104607913) (lf 13577312605488510992464) (lf 13087703092)) (node (lf 10403111059) (lf 105565935485086) (lf 3178785) (lf 14228774996)) (node (lf 1302559) (lf 1744981) (lf 3457381) (lf 1302559)) (node (lf 56627600613411) (lf 107598678076773038304280644) (lf 98966247473176) (lf 56627600613411))) (node (node (lf 13221798021) (lf 1482900) (lf 8523800679) (lf 13893025846)) (node (lf 117108525670547) (lf 5704884293) (lf 3309881) (lf 126458065109076)) (node (lf 53328528777241) (lf 103367511405016791359471638) (lf 3539313) (lf 53328528777241)) (node (lf 89464347790445215167578120) (lf 130857454854310) (lf 94568469331996) (lf 89464347790445215167578120))) (node (node (lf 92918464454789) (lf 3691323417) (lf 1974497) (lf 15435874362)) (node (lf 84023517438318590189256710) (lf 12101532535097922191368) (lf 3424585) (lf 131956697071716)) (node (lf 8265006124671624773776) (lf 136904298930329) (lf 10200743943) (lf 8265006124671624773776)) (node (lf 90673421238059478307602444) (lf 136904835916005) (lf 98967321215016) (lf 90673421238059478307602444))) (node (node (lf 1433735) (lf 35738221977629) (lf 3211529) (lf 1695939)) (node (lf 972865490711134344) (lf 778319) (lf 3424599) (lf 972865490711134344)) (node (lf 99517145063587) (lf 69825498701911) (lf 14228185172) (lf 99517145063587)) (node (lf 62126769446959) (lf 13355938164705535475754) (lf 98967589650476) (lf 62126769446959)))) (node (node (node (lf 1597587) (lf 3959857203) (lf 974965) (lf 12080300084)) (node (lf 46731190509587) (lf 11806208975238779502624) (lf 3408169) (lf 15302516836)) (node (lf 6375596059) (lf 102762974726248130400632852) (lf 3408231) (lf 6375596059)) (node (lf 100616656707747) (lf 107598678076773038304034852) (lf 10201096216) (lf 100616656707747))) (node (node (lf 319495) (lf 93696104730988573316399126) (lf 7986798647) (lf 125356540198966)) (node (lf 117108525703317) (lf 6778560517) (lf 3522875) (lf 15033172054)) (node (lf 53330676293657) (lf 5973401685) (lf 3252619) (lf 53330676293657)) (node (lf 792726454291169416) (lf 130857387475110) (lf 105563585773596) (lf 792726454291169416))) (node (node (lf 1155085) (lf 4362412057) (lf 16175079617) (lf 12885450816)) (node (lf 819742003734659206) (lf 1695949) (lf 3244363) (lf 16644882534)) (node (lf 11476967587) (lf 6376104027) (lf 11275395112) (lf 11476967587)) (node (lf 3288719403) (lf 136904835915945) (lf 11274838056) (lf 3288719403))) (node (node (lf 1187857) (lf 35738356244535) (lf 3244303) (lf 1597526)) (node (lf 32437539397651) (lf 7583965261) (lf 3359067) (lf 32437539397651)) (node (lf 99517413531813) (lf 1843297) (lf 15033491552) (lf 99517413531813)) (node (lf 62126769446957) (lf 62129722662989) (lf 13087637548) (lf 62126769446957)))) (node (node (node (lf 2483101701) (lf 3959840803) (lf 974899) (lf 131953475846196)) (node (lf 29139004465157) (lf 106115624206496) (lf 3375413) (lf 16107823216)) (node (lf 10671579287) (lf 119311307415701) (lf 3539307) (lf 10671579287)) (node (lf 127005875298467) (lf 15369535652) (lf 10201251864) (lf 127005875298467))) (node (node (lf 1368199) (lf 12752183446) (lf 1720444884563640414) (lf 12214845494)) (node (lf 99516339626117) (lf 125908377182341) (lf 3473729) (lf 2031702)) (node (lf 106113677910169) (lf 5973401625) (lf 3416479) (lf 106113677910169)) (node (lf 1044931881915941000) (lf 57731273498665) (lf 10469687324) (lf 1044931881915941000))) (node (node (lf 112710479126669) (lf 11584834533905444192282) (lf 3252619) (lf 116561118134336)) (node (lf 88520954929301) (lf 6241787981) (lf 3375445) (lf 2031742)) (node (lf 55528894275619) (lf 53332555816989) (lf 12214255623) (lf 55528894275619)) (node (lf 12819243183) (lf 1117024664621465828) (lf 116559507521576) (lf 12819243183))) (node (node (lf 10805715085) (lf 69823350956063) (lf 3211543) (lf 15435874371)) (node (lf 10604470418) (lf 7583965201) (lf 3440993) (lf 10604470418)) (node (lf 125906229469349) (lf 12986944728738600517664) (lf 16107044871) (lf 125906229469349)) (node (lf 62126769446929) (lf 1957999) (lf 126455380754476) (lf 62126769446929)))) (node (node (node (lf 11074117765) (lf 3557072917) (lf 13651122103079349665842) (lf 105565330604086)) (node (lf 86321931657363) (lf 811075) (lf 3522869) (lf 1695870)) (node (lf 35736342749213) (lf 118761551593620) (lf 3441009) (lf 35736342749213)) (node (lf 8486322024707295297670) (lf 108203214755541699262988326) (lf 131951596797976) (lf 8486322024707295297670))) (node (node (lf 2751537157) (lf 3691421737) (lf 14093884494345342271550) (lf 14227767354)) (node (lf 7822122132367603810436) (lf 98531217821735768159698950) (lf 3227975) (lf 131956428636256)) (node (lf 123705863938201) (lf 6510288921) (lf 3441023) (lf 123705863938201)) (node (lf 58827831877675) (lf 62129454227497) (lf 131951865233436) (lf 58827831877675))) (node (node (lf 9961593105864873607174) (lf 33539064504365) (lf 3449251) (lf 126456722931776)) (node (lf 119307280507017) (lf 14027432133) (lf 3490133) (lf 119307280507017)) (node (lf 55528894308389) (lf 53332555702301) (lf 12886007872) (lf 55528894308389)) (node (lf 12819226791) (lf 7315742763) (lf 126455112319016) (lf 12819226791))) (node (node (lf 1204243) (lf 69823216672815) (lf 3522841) (lf 2031683)) (node (lf 85837127663781805736230924) (lf 6107603027) (lf 3539297) (lf 85837127663781805736230924)) (node (lf 125906229436549) (lf 7181475939) (lf 1106046) (lf 125906229436549)) (node (lf 106114751766697) (lf 69826438324327) (lf 100067638165556) (lf 106114751766697))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4cc2358533090d11c628c84708ef3190c32683670c810c2620c830907191d8617e830e8e9b08dc11a80cb0ec11d16061823a850b0a14141806c8e7708143a2407d809601f2383c2fd064d087620e821d06210d8e1818363064511a6297846889cf0ddc39d84e6885f1b44217863688631ae421886368dff0c7435644d389a60b3237dc1db0d59140e11c823703be1d32232c383070a1b9222ec2ab08c90f2e0c7872485670af41cf40d78afe1a0c0ed80d70d5a02d42d186d7088a1994383824f0bc9035e30d86d708861b0c06b83330d71035e23f86cb03b61ab4341869f05a61bec22086d5077a110c36182f3088a199418b82df05c20acc15284230afe0924125823d086a17942d18637079e028c3688013031e1bfc35c8239057a035c06c82c500fa13143bc845d0a060f2a37dc1db0d5a0c6436b8445068a1be6332824b0b4511fe34f868303b61ab437d86f908661b5a231c46308fd11b6236805e8f530af41be839a8f4f09242f2479d8176089a3c4c24f0b451e1e25d828e8dff063c11c82350196075c14346ed832a08d21b8c00d010a1bb411c81df046d076e0ed857f0d060dc436582250dfe05dc2d185e5049e1cce33284450dad1b8e170839686e30dc41de86d70a53110436a43718dae14a41b8833908861b0a294c1db0116089a26cc2f306f50dc636b83710556076c2208443044a1b54361815505e6136422e84c50f120b1436882bd0d710dc61b886d689c7055411444cf899e0b3226cc42109b2140c3d0437183b6193422286650882110c11382250daa1b0c04582f306720dc42f2824f0b4602b42e1812d06ba1cdc3cf437186720ec4210857f0d061b8c1e781ab010a1b4411c86370d7208541b8446586fa0e1a0edc61b0dae076c2d1824b0f35076e3d386d70d061a7c2bf82c103b61b4422fc43304df0e941d584410f0d076e36b87a70d720bf41a386c30656186c326879d084a083c15e842d0a52111422081db0cca1b5412482f30772179416283710986131426386cb08ca117422f839309c6136425a8173064e0c8c18585fd01860dcc0f7826f051d14a636b84330f4d068e0d1822086e310b415e82fd05560df439985290a56119422e84c309ae1394162830b06e20c8a3d3c61b0dae19341078435088a110422183b10cca1b54361824905e60ce42f283d3079e1b2c36882ab06fa1ae415e842d058a1ccc261853b0a511e9615583bd071d09be136826f046e18da0a2c08702891e8e04d879186ba1e7a1e5c5fd02c20ec43c8838d07e20df436a83cb0da11e861c6841906211e7e19c879e8e730aac39c479f85560c323cec2590f371114332479984da08d23cbc13d02091e2634f81db058a0aec3c441db854a0aac0ed479587920e4a3c9c0570205076e1c886ca8383063c11a415183b605440e04145822e03da09cc13902891e461d88387071e0df40b0815f0bee0f3c2e2478f885a0fec1b3840b0646146c3c6c53b09c51e2e1e9817903651be637c83188f130e941d5878783c2100a3c2c0cb00d914e629c853b092d16ce2d985b105a507f60fe806c8f070fec1b3843c8f0314d422943e187ba0f841c3477f85fa0c923bec2c700e60b1220bc41708751dee30c815f0d91136e29884da8edf07fc3b74779806a0324065801300da063c0b281f9035d1dde0ef81b48eeb0fec20347738e821032266c4cd05991dc622e84d906211dbe0b281ae8edb0d9c21d476b815a089a3b4c2590b951d9e0528226862b1a042be83148ecb099412c85ea8b5b09642d64763836a05340db4761832601b23afc0af06391bbe37782208ebb186421286aa8eab1d5430684210c251d6e0b481b28eb305ac1124757840606da3aac423084a1a923a9c16f04491d461fd86648dd71bac1c645078a0e148c26e474783261d1a3a7c1d70e9b0454036474b8886196a3a4c18f04711d1e1418232890b118c242474583f601b23a1c40d071e1d0628e873f8a6e140a18ac3150e7b059c112473b88be13da39cc2fd06211bfe112822701421bfa240c4770a6a120239bc37b0e3b1c7426c47358142089a335c66b00251cce17e8421083d141629885048c7718ec2ad80128e6305dc112472f8c06111430c448b8a32122a396c6f1051d1cae38484f28e5309e421d472780be0b34236853509991c9611a823902360332391c34106391c8625c84fb89fa13ea38fc34508691c7629b84f48e371c2428d47198152089a38bc17707251bc637885388a2314c42884715816a089a389c34306391c460b9870f87a60e4a386c35d025a0dda385c12d051d1c2629d85388e0f089411380a90dc51c1621c87038a2214c429f470187920e9a37fc16d02fe004a37ec19507551bee1c886f985620b4a37bc3250deb14fc379c53109cd1bc629d84b2893f118c24f46ef8392127226fc0a3063913060aa81b6828b051403644738a52107a115c0bb04551186260845980be116423941c988c2137a0a7c1cd0392053c0e0450d8a761432250c53b09411bb6009819d010a08e222bc00100be114c29a846c88ab000422b84548dd7126c374c5230a0d12ee23184ba8dcf14dc26c46e580020b3422a852f099d126622f84988dc7059c0ba80128dc30f340ca81b4862b089411381750142004a186c30d08260c5236fc2f106be0dea36ec35706c60dda36dc23d0c311b6611e82450b0d) (q (ReplayFast.packedGroup 6 0xe4a25bc28f081a11d425b42098c4617b20fec20903f91ece21382bd06ce0e6c1bc84fb0a291ec60c287988f0b0a1411a823703321e120efc3ed03bd0c1618183050dc919462148367086d120e214878d0e1219420f0c339061a053c153872683370eac1d281e103350f7e129825507be03cc24184d28f5f1c6c20545a78b4e1d9c25847938b7a02dc3c947ad8b5602dc29147ab88ca13723d2c247049e187a311c225044e008c0b586228f43022c18846f181e21bc23c9c5bd014a13c2180c3010621077e1bf81de84330864180845a899f0dfc1c3445587fe0e6a13fc4cf0702115208bc4bd04fe045c393476d84f210e2140c2e305d2101a13fc28104fe11b23a5c12b06f51d160a682348e87029405b852c85e30bc41ad837486a7053411c42ff85fe03c41ac835305fe0d3c18746f185fe0d541b283528a6b0ba41738436828b0da40a2427b84f6045e1fe8438803f007c2f185350b92111408b85cc883f107c29f46758882178229ac5350b8e175c2c185cb088a110c2e685db0bca04bc19d86750bb11a0e11282270b8a169401180a50eb21332340c3ef099d19d617e856706ce10a42a184cb09f60c941bb80c306ba08e42d28225044e053401180a5099914d62c1844504961732292c2710ac10166292840a803f14d400f80590ce919f612685a08cf30fec21384368ceb1684339c24d0c3112461f4837f0711053e17f8355061d051613e843a80b318d434d85a10d5619cc331844b0892089c11286c10da60554011833b00b217ec0f58007028a170405f812706ba021411c81850786010c17981a706f613ec24841458afa1a6c29d814d046a08e414281450f2501661138225004615f434d87590a5602141b88239046e001c0cc8291050a01640a74673849e1682337c4290d6d19ae1fd85610e361022083c1e30581007e00f8595088a093c32b401f8a6a041c126801e8ccf09b40c287448ca30c8c21b82bb07ee0e92303c7090ac1017e13a827700bd17461be83b70711159e138856283bf05741c440cd846a08e408d80850199007e29a8107088a110400f824f0cc1007e2228535020e174430f84610f361cbc19d801f0cbe109c1fd865906ce10dc2a184cb0efe030c11b823903be159a2f7c7410811149627d8524803f11843cd84450cb217bc32e8421003e158c1368237046a065c112822700460214290401f8f3611841b3842905fa0cec222853d0a861b9c265877f018608dc11c81df050e065c08c86070b5e040c1128227003e188e05285208c0f0cec049835d061d17be22183c7069610d22e8c24f020d16c62b1862a88f30e941d581e10581041e23c81068b23024404e86e48af310dc37a83228aeb07ac1f882f30e8515c61aa835b09a515ae378856088f31114124858c820f161c2c4858b088a110c220858d0b32168c2cf82710b2e10a41968367087615142a18541095e132c27d84750efe030c11b823903be0a1c08384790732159e0ce814d044911e60f982710b12164c2a3859d032e159c016847907860bcc1bc840b02620ff402f456780fe0864041852d04aa096c112817b0b09158e214876c8ac3109c1fd84388abf131c28f455186fa0e7a201c3c10556100a2a4c4c70a7d14d62a4854e800f001c29a454f848e16822a5c36506d21c9a2a4c117048e11142c6453b816e0294295453787e203120adc7670a5d014e1788726807f055411240198132014c156803f02b6006229ac011001e14aa230c4450e95115e0dd845685cb0b94230829a822f090c1228582819f0f1c1c94075837a094a028c05105ea01d2043c117010e033a298c2e106410dc60048370802715e4009452f8ade14ba296c5490a5914ae2be852a8a47156429145218abe148228bc5550a2d144e2b3866a89fb15ac28944f18aea13f2277c54b09e113ae2b884ee89a315fc27544cd8a9e1342258c55109990b4e2b182d285470bac15142bf8ac612c214dc2e505360afa169c56105a5004600882d2800f001c169400f801e0b4a009c67d002514be33980128a5b1644009452b8d02004a291c6230025148632880128a2f181c00945138cde004a27ec679002513c62d8801289df19d400944eb8d06004a268c5d1002513362f780128963199c00942d185a2004a150c2a10025120e258848288fb12c423e42cd89e20b3223cc52f08f112fe29784be897b14d426644538a6a114a249c4bd0925125625e8494883f14c420f44c78a62131a22dc53708b5006629b801880eb13f403a44cb89fa13aa264c4fd099511d6291852088df148c28944658a4613221a9c53b06a5107e296841e88b714ac20f43e78a2e0f9a1a9c4ef06a50b3626882cc80eb11d403a405f88de017a00cc45b00310b0e19982c286e3003c1b8440388421e8210ec29f08c9063620a821c818b10843d24045805e0632016c02d018900ae0158044857f00c415f42fb85c60bea063c02d018d0136019804c819b00d406640cf806a033a0cec0370339066e01b819a833f00dc0cf42b985420ae2160c2ed08050a8e15182c08f030df41ce447188e2017a000c0010f0211da229c45300011d3e02381ae895712ac29b853c8a67101c20683f903ea1c9a257c4bd095d12a629d84a880f701ec3a744738a7611ca28cc171035d121e17f86e488d70db41b5872686130c2418542c386ea0b0c191413380be) (ReplayFast.packedGroup 6 0xb2c15586ab05920aec15281270b82092c33184050642029c41480b90a5520a60ca81c105060b041d74827904e09b42b186b6904f19e437686ce8e9f05c43a748238aaa1862408c3c9075515562aa881101a2208a06ac0c301a920463f783a70aaa092c22286590af22042392c20b0e49208e22287da807300e415145558fde208c2e385550c1e0a8c2bc87d30c29208e126824f0e5d207e2bc860e8fd7108c0b083f10fd51fbe3f7881b8c32090431a47ef81a2111436c457987720fec2bc45078db2141c0ba82248fbf02f41114737824e0d7439b80930f21141e22086d90fbe1d4c2f685070e7a1482283c4411052118436c87ef103e0fc411382250ece1c640458155104e206c3c8850701891fbe36c844307a605dc114843501520d2a3efc225048a20a40bb816f103e1f7c2f483bd07e2208c3f7844310391fbe41487ef100a12da414c633048a1982413c5ab048a16ba2a8c3b50aa10f2e00683ca904b1e3419142f585ea0de2159c3b506fa0aca411c2690f59208615482af0dc91f8615584210719046e11c811b04691b663f086d90b19207e32e82450c5d207631682450cb51bde15582f30dee1e7a40dc629048a195a40cc4cb0a1112de09782f3096d1f361de82ab09b614143e6821f01891176210845c841700d401b823880f306c403c820a89c70ed41be82ab09b614143cf838d0116138a40bc1b1003606d2023c201008e05c40db48158c22092c32d481387ee1f522adc3f70ab51fb63f6860c90231854125865e901f046c38d455b8852156a406c42704ea100421c4649825a0d74324480b82ce05d426840b7816e200a404c2790ac515ae2b5828e900f09b43d4480584e20a32401c17504451eb62d58767044a089c0b387ac9003110435447ff88821afa3fec65903de17ca3fdc2fd085a0d9c3d883fb030a156a2f8c65703de17c23fcc65f03de17da3d8c4290f611fde22284410cc11fd622285208fe7111432b47f184f215823efc2450fbd1fbe33282450c6d1fb612586568fd70df41d983888c9319241bb46d98db216223f4c6610496185a3f3c35d0f511f8e32c824b0c1d1f863f087e30c3d1f8612587e08f630fec3d887e586fa0ecc1ce43358fca1f9c35183350d411f9e19d83310d5d1f962ca8599065a165a3f1c603048216323f0c6d90bfd1f7e2f481ef0c650c4e14e829906251f760cb82388fb71f6c2e6824b0b051f6e124824d0b191f663eb85cd047a17223ebc249047e187a03cc1b100f206ca1d3c3cf032a0e9c0ca8441020f041c11a47d5832a0f3c1d347d3832a0f3c1d547d18f8a0dd23dac3cf086915e615e842906660d9c3da84190af11f3e13182548f9b0c4420c83868f970d5c1b283768f930bcc1ba427f86fe09fa3e3c3fb073907ee10281fb050a01b411dc0cb04751ee61ab836506e9044e074811301c9192e146864a8f6705dc311407380e601c41bc47ab857a0ca23d4c43b0e560dda2afc55f05951e3e1e984348ef30f1c21a436b88de1372181c30306d610a41fd82bd0af10ff61fe83f90e4d007600e802703651dd617983b90ee90eb61e783ac8e37078c14346f78f560b2a326c4c9059519263dc84f48c8b0a9c162463f80820bdc31f855f081506261fd82750312158438183a08c830204016463f87720af416442c389f60b0c185463d88520fec3d445eb8f6e0ca221ec2f306f1103e21e871b0f7d0a362208649088a18e4221840f0c8e17ac1d886410c9a109c32187c706660a322f5c64d081e191c21384410c92111431c8443086a0cac1dc8779051b0a341dc864305e6193421383fb0c821de415e87b3051610643c7455b846a08e413680c30dee10f2207c63d081e10cc137855b0545172e0ca8238881f110432484450c72110c321840f086a0ec41e383cf0c8a172c12782490b1618043e485eb02ba15d415282ab0c7e02d418d47c9844a05ec3ac87350c751f1e320864306661de23d7c27507fa079c3d7843c85e30d6c15382f10f8b1c7418547c385fa0c8a340c3e90d011e0e17983fb0816181c28d47798c9a0fec32186410ef21e0c15e85430a82132c23783230f8310641cd405385f2014a260c4c1071917460af85d08b230d541ad85908f7f0bcc1e1840a8f770ce41bd47b98dce0c3a3dac39b0f63144429f86508e470d7417e830f06461c5e37384e48dfb141c185440f8c96103c391858a881f103c37e87170c02109431f80b3014618ea38bc40f0dfa02c4050863a881f192c3df863f0c9a111431c84430c86110432487b90e2e172c37e82f3081e191c1e386450846180405a87b4881f1c5c2e581f30f720ec4208840f07f6102c28d850d0e12090c1ce84390f6218723dcc7b90b161eec31c87c10dfa1c5c2e580b5049218023e0c63f084a1084300864502da0e4a3dfc4250842180432287bd82da08923ddc4450c951ee632587238e2e172c12784450c711c5e32586fd0e2e0f4c322842308421804391863e8e2f1c5c32284210c7e108c30086fd0e4702a439182248e2f1bf438b8601084a18fc22286390726008c0b4863b0146092c2c547b7899614523dac24f0b151bf637e863f084a089c300472382ea059c31d46fd863a1c8c2ad82a30c960d142c58445086618e4122861d0dfa093c2e547238c961c8c3218413081e191c3208333057a19343bc857907f61104324462387a2))) (q (ReplayFast.packedGroup 6 0x4ac17a463b86ce1f0a2f3c21300590e06155873f0dce057c1c045918eca180412d85e689d718ec28b4381871a0c24201837f07021642184c2ab0e7e1b9c184879e86ef1da42e342cf859e0dda228c45109d6217642d87150d55216e1838348809b018408a80e100360132330c0a1016214aa275c4410ed60d1401c832b08b213ac33286590cb6195c2d7865d0cc20d9c3e2c2fd06ba108415582f30fa113ae3b584eb044e028405880db0fba14ba275c039068a116419584eb0d721ab42e186cb0daa0bf4096835d08420aac3e284d889d70d1419584eb0d421aa42da8367025a216621e885789e61c2442ac567051913ae01c845909d6089a429c5f30d6a174435846f586ce158c37a877e89d70cac05080b101b608e411b819704da13ac27784fd0842117e1ae83670586158a228c45f074e00e44298450859f13cc38482ce90a706541e683aa90a3136c27b84d8909f0c8c3a5c6f30a7e0b3a22fc45f0e952136220845890871ac42dd83671085212e1b38849884a210a423c2490bb511e630885db0492196a22fc03908bd0b0e17e853d0a861b9c26582c288b30f1c23c41098bb2175c17e842506ce15342e785d30882178417988470f5e0a34107825904e2159c2a2853d0a8612bc22d84fb04a609541f2843d06ea04240988458908f0ec423c412382461c9a422c09f015613f2421c2fd0c911d2e3a58618908304ec105483f82ce05d429548398e7a089c41c82248f7b1ef43ac859b0ba2161234fc6ad08521a82006c00d0d3d20f62e184290b6d1d0e34987430c35192604d86489077015c08241fb832a07ea41cc0230a5520de21386d68faf1f5c29546938d2619ba09bc143026e01b241ac6d508521ad2349c4450d2520ce0bc81690a5520be055809f0a551fbe0fe86e0827f04fc2e047eb832e0eaa3adc18f0eb51e9e0bc805500511e1603181468ee70ce419986a08d271a4c218442f885e109c2158630886310c421584290c551a4e349874d0cdf19bc36b474d874e1a2a18cc2b106311d2e33187418492178a39dc5a30852165a392c66508521962349c69308521e9c33246938bb2092432c468b8d26109c34546ff80720eba2d6c6ff04ce16b231dc2590c751bfe31c82610b5d0ac615b82b105a70b4c007801105411a7e0cb8724806f00d401b82328d371aec22e86bc8d271a4c3684697830a09b41194693885a1ae206bc1db01ae1bfa034c0690e7507ee03481fa88bf01a422f468f80d21e120fec06903f9003e034800e802301a4008428580d20a1203dc06900f51a36034874c84df01a4137420b80d2082a09cc069027101b6034806c804b0c64012831c8d1710a435946878436034a32ac293046d182e1df8388866b095432542ed86ee0b5c1bc42eb8d9e0f5436640698d3601a4221868c80d301a417582ed0c160cd2313c3cf0e3d182e345869f0af21a5a2eac45d0e82101a2d9c1f703ce0fa41f7854a866b1a4c1e783a485f30be43a5406980d2175215fc2bd064501a6034869a80d71c2433c406980d2182c22282490ca901a60d0806b00d21fbc41782250f7a089c0bf877280d30afc2228655034201a431342cf8ace192a034c06b00d208941138023030205343f542bf888a195416784430d1a1a7c1128227057e05f404580a90142029434786870d160cd42d9842110630bf41b38648905f111432a86278486189a3b9c19d0ee520b60588222905709c432547ef878e1fba410c2590c951ff606183288d2f1a6c22086968ff70a1c0e042bf82d605ec15f41f183e20a3a3f7c2eb05da0e923f5c28704691dce11c8085057d1b161de82f30ee50ece1fd86c50c2217d40f783b28d8b0fec40f86c5076615e42f946c5851215e43fe45ef8d8a1fbc35d43b387e21fac1d985ee80f305a41e980788a0b03141de85050a3e0bcc20347d7832e08d23e6c23f0c691d3e29e84388e8710a430747378fae180c12185fe8c3b0efc30e831283b307641604641812a1682000c0010c811bde30b81f30b8d18fe32d86610cca15e432f45df8bb6176431f85de8b6316c4316463f8bc215e42f2461d87f617ba2e8c421055611aa2bac27304e218720eec11b046a054c0ee82868a6b012c07041178856045a299c32d0ff507d60fa857488d7057423543fd86720ff2189c4230ba1045e29a811685030a0429941e186260782271c42109c5062621381888aeb0f0c31f446b878615d2193c42d064d0a6614c882087fb0ef437b42e988461f32171c2e907f9014e171805285e30ce417842e785ce11aa2a5c2e70a950a8e21682a2860b0cf439b429d853a0c12281c1a1003d014609580508417082c28143cb80160f2a31ec3b30c790dc600283708a0f08043a7445d876a1172172c0d10a0d00c601882e48ce719cc2f14571815a1d0a003c69b000d116622c857086d70df421082fd057a0cbc155839f06d60c42193c32f057a0bf4210837d076a0aac1c685010a121e3426481c9064e0b1c18880c30076022c07248038162200a414c21f0719209e17983b90589208e21182af02c60e323f7c5790d611f0612c828c81ab089c11c808b01a9155619986b685471e3428687c1064d034e2aa88230fde19cc2f180d30d921adc2be82a30af21b3c408c1951021034e06983670d6d034e41380d30d9e0b262bc86b681a70cfc1de854309920bcc27d843d01a6) (q (ReplayFast.packedGroup 6 0x9b438283a0822b0bf41e9805f0d76143c155877081eb1abc15e83450d4615bc2b686710656030c06480cb01be1c1c27486f308de11d429f805f01ea07940fe86bf07720fec1cd840b07060bdc177880d05ce19e207ac763036a06dc297818502f20acc35d405f87a60f5435d863d0d7d011e11c819301e90056079835308a20054023805f108e197a02fc367068a0cac08a822900be059c0ba86a709e21dac06485bd046e04b41ae8806822b0d1419580a1015a02c406d82370e9209b428987e709dd017e1a2822902ee1dac16d8441051a12242b385330a7e16fc1ae84e2808f011c05080b101b61d2427e404784520d8c0648237047206a4070827502290056079834506a61144195801501b61d2402386030cbe196432b836700f60af404485ae808f0d1419580470c2a1a9c35982fd06ce19242de80ab013e13c2023c3450656011c03d84e700be0b6a03dc0ab013e15e42208012808f0cac43088450b6e04b41ae84410d6a0ee417983fb09b213cc27c870908ea102c1458560802b03cc1a2835308a20cac03d80c3006a032406580df002a197c32c863f0cae0d9c15e83d503fa1dfc3b181b5036e13a4290818502f211bc2a8865c802b01ec079834506a6114419580150cee030c1a2832b09ce011c02f86850aca19a408685b480bf110402f40ff87aa152c02fc36705fa192402cc5790b7d011e06f80cb019200d419588610b6e04b41ae805f00f2070427e8047036e07940fe86b507720bcc1fd805909b1017e2db812d068a0cac1e983d5090a0f9200ac07b018603cc1a2845106560054353886f0d6501563a58324802b01ec06f80cb019200d406180f3068a0d4c195801506ce01542bc82bd0d520ca41ea81fd09d21d8c0da81b708de144c0c2817905661a9202ac36701860cac37d401581be032c0648035065610cc03c81c1002a13f2023c1710231005600a85690d120684068868d00de011c02a8119036e00a40f281fd01fe0a9435a805f07720bcc1fd8469081600ac2af411982f2110424040ff83ca07f435a83b90f0501e601a8231036a075c0fe806d0402120403c878b09f901ee079845100f621b432f4089884a026c391407b81e60d141a98451065604d411b826d0d2201ec35386b30b2216f203dc691046e0d1419584e700f609b411680d102961a142b286690b6a00b4146407b86560d1434884e7046e09b400485b7025a0224070820b00f601bc07f4089846e08e40c98009009601b408c808889cf183c30685a906ce139a07fc345065603fc0db83d307aa0f9424285390a9715e4354453986ce14cc3f385be890b0cac43085b70d6a10761ae88510f4503fe1a2832b02aa03fc0a582db8af220020a5c3670fce15e42b940ff865621842b4866d0b6e052c21287e701360d7407f830d061e0a9c20e82210a72152a07fc4d709c2136c384848509ee03fc1bd82db0a951a4611c8193001221c407ac06d01ea0222323c81f0c2d04d61a980f30e920d1419581350a2e012432346778c2a1a9c359884b0b79145e28b84fd0a26212c2774647826a038411b8115822a1e14143425984ba09642d4459186ce1f9a2b9c4410b7d0f963aa861310861a920a5c60f04ce16da09ac35301e61d241a2845106560a3413881350b2218542b986770d221a9c35984f1084a083c17e86f506ce159c00a86470a8a14f41ad8355095e116c12a825307ca052c04186e48b2303cc1a9828d0e920d141958275009213f42898567057a150c265863a89d715e400944898bde1b1a240c6b107661ad209ac4eb0b22000c024813503f205c40c981ae88ef07f40db40f381e61b02229c453091201120e8c70903a111c60b381750a410ffe1b182288747059c0ba851286c7059c0ba84fc81e721740794277814202c427e427590820382079c0f30cc507463c6850d0646106421d8697073d04d602480ab10e2038409a806c81e7216c0798618821b0af41b383290de614fc08640f390c2114436782bd0af619fc34c832b045a034407988630c9600b6133812d06ce0af41388567041e1ea42a285430a820d7c1ab84bb095e132c27d846f051e09541948323025603b40418419005a11dc23d84bd08e20ffc0e883a2821b04b41b382bd06521e3427987cb02560bb421d827704ea1c9c1ff865081e70d9c195822d01a203e432582710ace083c12c85450a8612bc265825506520d8c041810d01e612040164871809604ec070486f86ce1bee3a5877e836705540d9454b887220341ff854a8c8f191c278804904e2038408e87a886a70d4c37d86d706a711441a9865b0cbe198c436c659108f15e43fb4353908e21b41a946fd86fa0aac37e838c86a7089411380a10162036c1a9852e90db211c228886f10d9139e15e812d06ba139c31d486f86561dac325827110de0d9c2b38543099618ec42f87e7825a1f9a437c227044a028405880db06a613f2436c227044a028405880b501b60d4c289486b88421b22423c451108e198c434c65910cf110431f484790ce211c308474f87060ffc22d874e90cf114443386190c36185440f84410c2d219e22882490bc6219622085de8df70d1437d484f86ce0bf415e884e90c717041a285b48c93109432448618d6e0d14350485f857a16f23e1c195023608d43b4c2870ecb078c37f476186ba026c3b042f58e1206543cc85628257) (ReplayFast.packedGroup 6 0xcb43c786130c2a075c273832707aa0b3c0aa80cb08ed00a6039802d002a00a4033871f035a08e406c831c80cf0054016807300520124033878f0ee60f9403b80c30192145c0e0844104da10d411a80ff0dea1a9a03bc239035a10d2014c06700e600b401b801500521dcc38f83d504ee032406583330f1e1c7c1ea84890d66120435a807707f602cc07481470a0e06143f285110a7e1494146402980ce01cc0168037002a1e3c105871f07620f54244842304ee030c06480cb00520d9c0f3810d05d616f427882f3025a099c0c781c106f203cc13684ff0ff21e1a086c5790219079e3c7871f07620f54244842304ee0324065802906ce030c05980e9023a051c0f3885905d5079e08687b107660614283410d8b7e15dc33d8695021900a624485b70d1215a433686b309021ad4014807789fa063c079402985e60fec1be812d016605c4074814700de01dc2838029030a0a943f2850f0a2a143439f84fb0a360e1c21e86df0f72102c1f4836903ce1c9a13bc0e50e92028c05984fd09d613c2105c073005a00543c7806707ca110421a820b046b16dc35086b5025a1072105c36701fe1a9c42485bc80cf01cc00a806700760124025875f0ee601e600a8073005a1e3c03c80c3051a09c4220843509120ec417686b30d421ad415582f30a4a152416540798e9201e403dc20b01c501e604f823480cf0054033875f0ee5019e00a875f002a01cc0168037059e032c06182770f1e0b64036813b01d202ac03c80670ff613c2033c36701161d5403d87ab031e070407984ed0de6019c1368135093e14fc244826502c20a2a16cc193051a09c403382d905db0d9c2b386f50a861a9c26587aa85b31acc24080f303f2146427e406787aa019a03cc0cb0d6621140c781c101e601e41ea8480859f09dc0728749015608d6422807b09e100b601686c080ab1494321402d8cc60154039802d006e1adc2e0812d066608d2145c417044108d635b8367032a0bd42798235032a08e4065828b0fde10f4369428b809609663b2806c80ab0054039802d032a08e435b80c300aa1d7c355405586ce0bf4196805480cf07f40da4065816614aa016c2590d6e186411680d10d3219fc2bd86cf0c9617042aa802c806f01940338287006d09de064809f01c9096600a875f0d9e1adc3b981d1909e1aaa09ac1350bed01ce039865b0bb6011c00a84350ffe07443b582010b721a8c32182590ef21aec35782fd065e09dc2fa8759044a089c01180a10a5d09de155842102ba14dc284822703921e8212cc25d04e207cc1d886bd07f6149433585450a86150425d84cb08de11d4147840b02520b6435e83fb0ada19c435782fd065e0af4191818907360e0c17341d188f201ce023801500e61dac220820103a21fdc2d7865706ba042419c82f30ef2197432c842105560d9c17e87d0840302d418e41e5865a1c320a5c5b50b7a052c2df41d1808e0054039828d04e211043b581d10ef21dcc0f283670ac614f42a186e709f609643b9876b0b6a16ec17e8421044e0aac3d041e58bb20804113875904ed074613885df0ee607441b385630a86132c27d81e504b304b4386837905e620020f2c5b510be18ea0e8c2710d661ad42db852503e604b412e872c82471e343fe81d080e701cc30185cd008e00543fb81230cb20d9c0f287790cba108c0af83330c72083c3af85af0b5a09642a28543093e13ec11087c904eb03f421e42598ac609b411b82350192065c012852083cb01cc43480468247011c00a8435076201cc3fb86030b9a1574327865301a2195c212863910d21de432e82ab06720bcc1c084c509ea14f432c82cb028a09ec1b38041087a0dd41ae8132821318fc32c40f585660ccc15e85ea80e7011c039844101ea171c2ec85e106ce0ccc146837704e2083c2b185450a8612bc27d8255087a03ac08e812d0b4a02bc08040f5802a011c039844104921bdc14680f504e2151425d875f0b520964385405980b216f2039c04700e6171c2eb8865067200e40844073808e005421a83b1088207943bc87550492154c30286090c1a1bdc30b861305560ce4179860f06ce0bf417887d10f5e0d5414680f504e214f42a1840f0e7e132427d83e105960de403981228403214c35041e5888209240ebc6470c2906ce2bc86a0829714cc2dd41358be615e42fc41198d6e0d9c355876b0b8204b41ae832d059d03d630085670c1d011e36080470cc502c617686dd0e4d011e02385e301ea02d405840f5844e02c2023c0470bc61aac32586b706ce0cb42b3854309f61c342e080ad0161037e2f180b184921862023c741044e186200ac45106a6005436186d10d7203d408c861b008e028405880db01bd011e08c861b068a1ab417e832b045205540bb86cb08420ed437e804706ba170a08cc665068a1ab419584250232170c02380db0156027c06fc74909a1011e15e83450d5a0cac02380c301be1c1c27284e90e7e1194237813502961b2c1be83b505560acc1c681850365052e06580c90afe1d6c26881790f1606dc11881fd0d1a1b543d382a5104d04d61e983d50d961b5415588268233109417e812d01360d7418784db09ee136429440478e9215fc43882750092011c26840f5802a1b5a079c165035e07e4100806c802b03cc00a835308a21af432d80f50d5e0af422086bf07720fec11c8237030a)))) (q (q (ReplayFast.packedGroup 6 0x166200bc24b00a6201408b8053026200543ed84410b3e0bcc19c821b0db2151c2c78593084a162c10781470a8a14f42a1853f093e1b9c26487110b360aac1de82e905960fbc02d805f07d2005c10f8157029e1b9202dc2ab0e7e0ce42128221013a02441c6805b061104c600a8053022e16142a38593084a162c10782490b0611042cf813b026208840aa81610e1e166a0a3c5610872204c2ce413183de125c24e849909521c240e484b504a6051421d827b051e06fc1b9813103c104ee00a82490b06014c220859f043e019c2cd834b0f1d045e3e08053802a092c2d0401580a6005430d811703b601e4356411780a61b5a00ac01500a618dc11e8664822312ac1294079868a0802029c05300aa01e4308873d10061cd42974079802a014c32d823d0c59014e03c805300aa1964088862710cd0446331807980a6015403c8111068a189c220820103ad044602a83150221044e31a83150db5044630c807980a6015400a80790c4e110411e863101ff18cc2bc862a80f308f403c405380a6044432b805501fe08f43064111822e015408880390cb21104089863e823b0fc4335411988821ad202cc0590b6d045e19c805304e6015408b873d0e6a200c3b584ef0fce0d9c27e411780a601540888273007208f430785630a86132c31d82bd0c2a044e1e7826e8223198c02a83150db6014a07fc73d0e6a144c1d1882c81cb1984113408183de1364390828e80bf1094048830080b70d5413f405380aa005430f862900f2016c2ff87ad051a15d4220863300a607bc02f405384ba0d74096828f09661c24378814500a5016e03c8055002a187c314805b0bd2020422086330f1e18bc0b08066810318a419580390c560394317816101010396314884d0c620af431d86f30a7e2152040c10d00cf0fc40f786c50a6d016e03c8055002a18a430f8067088218cc3c7862f00b616ac096835d0f461c7408a405b802a015403c80670f1e18bc22086330c52187c2ac808101ca016c2918149051a15d410784250c4a18842ab843507620f3c179863107f615841be85d50a7a08641f483ef0e7e116c411848680b70124055805b022603a409d806d03f20732072c17102ca148a040c015088218cc30f809f0aea18ac2d88367065a1bd42a180c309f6038c08e843c80cf18a4212861f0c4a18842ab832b0c560d9c17e87110c5e0a3410785670a7a0b0c373845b06b60d54016809d012209fa02fc7530bd10156040805500ce017c08c82010c0502c61c58411071d01de1b383330f91019e072805500be005403b85c904e61f642e380b50bb20a341b38567042a15142a184bb095e13ec3af85a5025a0974147825304aa03b405885c50eb2088c38c80668163073c096854d0b9e174c0df81ed066602c203bc0e5002a090c39b862b051a15d43b585670b561514096825d09760a3c0f9810c80ab005403b861f00aa039403b865701fe1fdc08883670cb104461ae843b0a8613ec19c87c881ff01dc2d781190ed6180a03bc0e500be005407f85c900ee175c1ae812d0a9a173c22085e102220d941b48367086a0ec4146825d042a09cc19c82f3022a13cc27f84f709521c2425d84c704a6158421c827b051e0f8c0fb811700621912088c5d704e6044203bc0ff0b4a01dc08cc0150fb1045619c84d880a718842ab828f096612e438484fb087209ec1fc80530f7504461ae812d06721ea2086c4410c65042619c838081cb03942f140f382da05fc2954079802a18d202fc05f068a178c00a805f068a01ca02fc08100f20cac00a80f30c3e173432b85af01ca00e432c81090822108432e805f0cbe062c15e83bb0c761edc1cf410980aa117a079c0790656005407f85c90bae1694139835d025a03cc2ec40ff80f2005407282430c5216ac315836710ae0792079c3670f51039600a807281b30bcc14040d780420ae2040c65b002a18b412185da80f70b741a7827e80f300543ec80770ed61cda03bc76b0b8d017e1e3805e80e7198c121863480cf05ec266405f83360eac0a680ce80ab09e431c403582fe05b4266403390d61aaa00ac0150002035a014c0010d5a076c000c01500e6000410080290f1e1ed421a83d5021212243a9876b00661af435186af0bea1ffc02f83f10a1e1cfc34d403387aa0ec43b9813500660d9c0a580350d4e1f14175403585b60d9c1ae81e509c613da019c6b30d421ad41fd82f307e21752014c663000201cc00a80290066012c1008035032a1a3408d8258806b01cc014804b0002005401a80a1019201ea01ac073005200043608773006a07443674035809213f43a480d907fd00a60008073002a1b040148119016a03941148803006a059c150831e805b108439c402981420324072400180e60054116802d0f1e1ed4014865f0c9e1574301865d00ce195c02a803b00021962033c7b50e3e0f5408440558f6a196432b878f0cba197c084832702aa058403385ec80030af41da842301a20bf419782ab064e0b1c0ab8163098613143c686e70e0e0c8c188811101020002014c01500e600b43da80290d5e184435e80770e3e0f5435f805f0a2214fc02a40778d461ed4357878f0d76108c35e832f064e10d410f811480cf0f543ab4029805a01cc014861500ee1834033803b0092012c19c807909cd01de38f83d503ad019e0148073005a00dc00a860d0c1e) (q (ReplayFast.packedGroup 6 0x18a42158124801b000408a85950b4201cc2c1800d00371ed4091859c801b01cc2c1832b068216642cb836701221604096858b0ace02fc0224001822a0a24006801b0d5608041a1866f0001006e006801b022a0a2403c85d7074e110c35384270051006e08a82890342003409486ab0afa02d4072822902721b3c023866f002a137c18d80f3004e006c3eb811b0ed1011e1a18046827302d4144842702631c4c00a4129801a068408a82890886015403c869e824b110c00a400d822a16542d081230b3a003411380bd015214b2091c0450886166408cc5790b2d045601a866f006a10a408c803f807e10c401a403f807e19bc01a403f807e00d4214874d0bb100fe12780350e8600d43378035024610a43258271007e07cc08a41238e7600d201fc11503de00fa08ac64b08861dac41e86af04ba0d74096828f0e42045208fc5e30b420c5430c403f807e0892084c42102110226349808882270cb408940d987860362084c3c10211045e14f827e81130cb404440f5885a03d2089c4250ec103e621680f881fb1e940ab40d7885a04ea04ec42d056502660a18534811f0b8406b402d865e00b2041c5610e0618f2039c2430b1100d60158117006a051c1258619044e093c2f1824b0c32091431a8073049e178c1258619048a18d43a985fb03de063c0ca853b0d9e1704092864b00f709c412e856a80e708e40428838803706640cb81390302006c07440458882167a01fc735007d00ae01580450262045c089404d8db618d2022c02b0512045c03985e2806f012c074402b811e0134098882b00560c1c1448035008a1d7430c8037032a08e406480cb0d6e00e4197807b079a1fbc3f580490a5501ee36980830072204436483bd05560bf434c857b0cfe065426b8501005a0c2c02f821f013a03141c6807b0ab61bfa041c70908720fdc37f4045868e1ed2015c035022e1b3c091802b0d6e0cbc183804d0eba186404781311056011436482bd065e0bf401a80fd0986135c4108083058e0c4401d808b013604fc0744045811e068402284d70a02047a022c37d057a0bf4116850d0e1211cc04c8551101a084423d848b0089048e36783b9028d00ae02680350d6e0af417e832b060e1d7434c867f0c32023c0d0882b06de03f426184d70a02047c364882101060b143be82c7031a0c44185874f013a0b5c015846708d212f426a830305f5020e15e86990af60a9415682a702461b4c181808282470f441c8408387f615842a285430a8212bc265846f0e0e0e6c20d821d01060cd208fc37d055620a401640fd8c0e051a04cc2fd045a1e3409184730e0e0db42f3408f809a00d422180de809b20ac098811f006a013414484430f861b3a026c0350512023c22186cf013208a407980c90472013411b409981421984079819703b9023e01a83070886178c364803301ca17ec0ae81e90ed6170413483c105561a642bd867f0d6e0bf419780fd071a077c1c7841b07ea192c04784d709c212a438484bb04a610e421d812903aa0b9a047c3c105560e34201830b0132023c1ac827e809b01340cc828681fb142c28484bb03920a3c18880fd0615047e08f81a1022e086c098822d105619fc34c82510ed61d4c25184a5094e17042fd848b0d6e0cbc0ad814b077207bc181866b07d60fcc166415b8d920aac1da837d060e00cc34c867f05fa0cbc15e815b045205541c686fd0a020d841ac850d08aa12f20adc32f0116198401680f90292135c02287091019047e08b8131105600d408f8147888e1b4a08fc0e50bf61dac2e085e3028e1adc1fd826903d21a642bd867f065e0af40fa83030c0e12cc28d828f0812047c1f983eb03121c9a072c75901c9052e3d986d2828f0eec2f14129825207c209dc2fd065e0afa098c1170b41041e08383ac822f110c01a40f9876a0daa040c83f0bc500fe01f816f02ce05d4258403f8b8a05ec0b584cc806b02041448307002e184401f803481030a241838017002a0204052c0a50c3102fe395843c810300fc04040a5828e161a049c53b0b8102061448307006b045c09d80350102024c0928805103a093c2ed84410ea60e9c35f85f50d7a07bc134856a812700d409d81170b72024c12785da81271cf405b815a81031b0401ac117067604ec00a8093048a093c0ab8227044a008c01a80f9017e021411b826d0fce0d9c14680a50232097419d812f06ba0202052c131014a19d2098c7530be502962e2817d0bba019e1798304806b093c11382250046052c1468035026219d201ac25b04e209141278157044a089c09781ef051e12cc3848525006a1cf41d38792806b093c2d280a5006a019c2ee415785ca17220a5c14b0d0504c639e84410262004a0a5c2270e7a08943a980230b4d04c605285be8127045c19d813b02621704049824f0bc608940bb803310621ada098c13b02621d9c41c41318262178a09dc0170c22045c09d81478882034c30b413b802e1862098c24f022f005c00a85870b321684113808b022e160c22080910b3e1604096835d0672045427a86e7061a1e44152859b02ee0f4c1ca4117802a166419c8015002e161c2d08227100a166408b85810fce0d9c2cb41178b3215c422087bd0b3d0246113873d0ae1016e1718436802f005400b865b00a7163410d80d30fd2110433140178436005400b87ed0b29005e00a80170496) (ReplayFast.packedGroup 6 0xce4179829503b206e40a88103022a03ac15d8257058a1194256405f800e0e5c1c983b1054a1b8c16a80db0436003c3ae80b90bc611fc00086630af619fc355864b08921b4c06e818b00be022c04a809b0b4201e63cb85c080bf014c19c8693024a017c107814f061a0c441ae82fd00fa130c26384a90e12147c03c827b07be036203ec2f3041e1a4c03e82cb0a8a127c0d1412589ae137438484650ac601f205cc47f0c46049422286d301720b240c5412588fe0004387866281b7089423f80a980021cba03ec27b028a0bcc16282cb008200c2008c07d00d9003e1588397056206ac00783210022036c0b680a901ad036e092847f0c32000406d866280230c6421981d6801f0ac40d5847f001e00440008521088a001a0ebc2b1072106ae0118320824b0ac41c882b1072e0f4409083d302f205a40d58177024a0ac419085a10a56021411c881a824b0ac423f8319064206b405184eb09f9036e1588391024a077406d415b8ce6168206dc1d70bc60ac42d087cd06320c8406d815b0019077610d8672824b0f4c09281d7888a005415880dd0721066600085a281230664048400984c60022084c199021100be0178452817f04f405f407b885201ea01fc3f1007d01f60a1807c83ab10ac3b641d188561ca200ac4490029073e1b7834883830dbc1a640c5889e03120d6c3430189067e1a380c4833b0d04062419b8886031200ac4470029066634c8197888a110c00a418b88960312029c053088a1a62029c65300021a7200ac0530d26005400086f880a70314349801500a5058e01c816281fb062c07e4037828600da0cac099014a08da0c8c0a5029506360ae85368013004c004406d814a01b20c5c14b00960292062c0c50d810626148823b00d1002e065800a82eb098411040c58d860004230407d840a01f2001c0030189009e001802682af000c0ab4137800604da034c00300d104be001812e82e3000c0fe40d780060b42052c003050901b6001868c8017000c036400984c60292001c00b000600242be80d70fe902e63ca80b882cf204405c4059873201620b1c4590171056e3ee80b882af07ec05c41538e0202e20a5c6ed0171051e1cc868a827f1f5c05c413b8b9602e209cc6ff017104d631380b88263120c05c412f8d1e02e2096c39906e104ae0c880b88253065405c4125878e02e2091c3cd017104861e480b8823b0f3c05c41198732067208bc399033d04561d780b882230ea405c410f874a02e2083c39907ad03f637080b881bf0f1405c40dd87320f6206bc0010afd033e290800109a1016e17987b900ee0d9c1af83790256048402d40c5826e03743a340b98d9e111405c865e817f02bc08240b980021b4205bc167045502d61de80b38fee198a052c25504a603b407784568123108c0b0826b0122088415482af092e0a74412409188461bac110408f8106163417287a50b99020e2218725002901ee1b3832880f309f412a810f0875005e22180170f3500d600080350d5901d603a84430cc501d603a86030d26196c00a80750c06014e029866480eb02d403a85cd0b1a1e9401180a90a42053405a80cc80eb02a423840738172029c2904065800217ec22285ec80ab130c163403f82c2031201ac00103b500ae016871701ad00a608b838c8037011c2f14013842e01d2000c0130002006c1258618804b011c355401b804a006c0098046804b004c33780350d55006e0098001049e178a009c0130002110c06882890496029440a401380ca009401584410002019401284430036034401f88350d6a1b1c35f83670c96159c014853d0a860f2c39f84cb002608a41908155054a0e9c366837d076a0af41c68413064500fe032882b0002192c221828905ca00e43a987d30bde01541de825b07e207bc08e84b70d790096012800105121d0c01a87ec804b0194000803f088605dc220864b004a1a8c3548073019e1a9a039c0790b6a04bc144807b0ea617c201fc0651056000414484430882009435285650cd21a8c354812f067e00fc353807305c901e605b87670e7a144a01fc3bd05e60fec2b085430a8213ec23a843d0eea16cc2054025851200fc01a8025084e1b34039c7d50dda203c2e540658002192c22084430036093c2ec85e10bb60d9c2b3812f017d015609a85f4809b02f4054852a808f1c6441c4045811e0c82015c3d3086a05dc1148317072900a6144824501f9005e3498016804b00fc01a842b0c65004e05e80a90025006e19f83370d5d003605180648003006c00680010099006e015800d0b42006c00086190d260a2400a834309be00e401288210052204429586cf031e05a431181530da606e4415864b041e04442924025801a16840008289008a009436940458c321a4c2238014804b00ac415800d0d92168400d80010c321a4c1448015068600e435b84df01061b3c0ca8239019600943eb828703c60eba014c2b7005100ae006800101bd00a6059831a804f009c150401b8002003430c869300561aaa006c001001a0a243a18124801b00040068583003600342c185870d2600d42ca82890db200e41a085990882167c08c859d032a041a006c2490b0d000608a82890002003401486ab0c6a02d42158130805300340008289005201142218015085610bc31385c8808b003400082890342110c21880548053045400680010512))) (q (q (ReplayFast.packedGroup 6 0x7610d858d0fb61b6433186650796034c039819d0635005e10d8015054a007400b80a7063a011c2c68663033a034c3324047814e016418e401d8b9a1f6c33183450632066c32e842308d5005e10d8015002e148402f83cb0db1005e15282b70cba02d402385010a1a00740c280170cb2027409a8662802f1a4c10d86d9002e1d44094401d856e197410d801d00be1634331811d0cca18f43f1405f8ebe01661a28662808f02d41f8804680ab001c0578045017d00e619f85a0804f009c01c404b801218d2023c161016100e605d8320804f02ec05b82230ece009a017c3db0129005e0c287810251005603285fc801300542f1801700121adc0c287310d92011c11386ab011603e2016c00b093a07243cf4017802e005602580590b4218640c580150dae034c369402587720af40638054802f178c01280590b42178c11286b7066205dc3648155001220dc11c80c3002d006600386c88013012c2f18009032204a40318405014500262f1812900b21b4c091806900be1864349802f0cc6052c00c826d0d6e033401c86c90dae04441fb80c506ce070421f831d0a7a1aac00486e7005901a62f186d3024604a4034813b023605c40d88081010a089a034c5e30da6048c0948059005e198c10381b1102e0f2c01c8167030501662f18003009700bc33140378002170a017c0010dad0036003865c8017083c0ba4003888a1b5c2228003001a03740aa800b01860cac41b86b7019220cc36480170d5606b42bc802b88921b4a00bc2bd0e0e20641be83b50fc10036075800d028601b2006c00301d2008c00580cb00d2032406e818b002e1114295800d0ec5005e074844d01ba051c00180230116002c06580690192030c0aa822d034219fc2bd86b70aaa020429586d7057a18640a4816502d21d8c1b3807b0bf61b241d8802b09ca13a41be80f508461aac39f846f015e0e24411839b0b820f742008091042600ba006c52b02d2041a005c747026e005c073818b00161d1c09b801701c2073c3a4800c80170cac00b83450016067a00bc0030352012c052823280171d1c09b80e10882037411c818500161a842a586ac8017192c3a480d901ba000c0118059006e022c1448017057a15e41b3800b011205dc397405981ae211404f84ea806f01642e1401786ba000c011815501ba13f435a86b901420ee400b860e80171aa407c86c680070a24399818b000603cc0c78193001600dc06e8367044a1124222861901be20bc36985c1022601ac26b4037888a1ada005c137006e002c07140f3831206bc075c04b00d9000e0c58003014a0a4402581af036e063c1188433013200340e74003800608dc0658069052d037e00686aa81bb04a4097806302ae03f4051c2c1027100160518005017e0c8417082d281b7036c2f280d981b2065c30d40db8f36065c01a861b0e2a1e2206cc1db0d5a1c6439e880b0fbe1342050c0a10192065206bc0ab013e1342063c3fb0a1a0a8c30386670741030607780f100f9025601c810e80bf05bc0948123040606c2007c6ad0002195a003c47f00be001c000800f02ee065c397400f800e11fc000800f00ff11142e6400f800e11fc00087f7080a058c003847f0002017c007816d00fe020c2c6817f0a42091c30f812d044d01fe2228006802f1094107869304c2026c1108497093a143438481c902260c3c35a841907f60e740ea8561030a1e6407f400f88fe0004397800f000e11fc0008016800f001c331800108fd014e029868080fb014c372402980a600a203cc053026501be029829880c3014c14e405780a61c9a00fc05309790046029846c801319043554007801200443e68009031611fc00384270022068402f800f003e030c35586b705fa0cb41b383250de614fc00a86790da500260048618803f08e411b828300dd001e0048619000e062c03c8011001e00243ae805f02aa192c355820f012a007c2e08261044212740e4807c803f068403f802300c204bc02b801e80c3140c06080850ca9007e0308141003e040c04f80f680ff093403f85a0812b022c04a809b0b42170403fc12f027a20ea03cc0090c321f34008406f829a0462008c011000d006601c8166802311fc0c585e3002204841e882c90da5004600486190d26192c02f81730bf6097c107867f001e1aac0bc816901ae01fc0c582d50eba055423f839105c20b7c00a86d3002218d406985a100de088424b870910120062037c08b013601e200cc05304f21284254870904aa094c0a281d103aa15841a881bf07ee054c269818508fa031c117401180221a1c2d0400981b6036402f817d02da05dc0aa847f0c9603cc00385e30bf61cd416a85a10172014c2f187350b42010c19e807f0af619fc1d88227011602140968093046e08e406f826304da02940c286d300de07ac0d3848d091e124c25486e70032004c004841508360bfc37281bf07f20fac1f340db801e1aaa06cc05f02da05dc0078391004e1cd400f8293044e021411b85e30b4202e6123863480bf003c23f800101b6017c00bc445002d017e05c847f0002198c1c9805f0892037203ec1130d6d017e23f864b00be09e431a826d000e0e5c15a80b90bc6036c09f8237019219f202fc007072e0e4c1d882a50dc611fc0008663001e1aac05c864b01b6083c02f826104be11242e085fb0da603740c581cd0396) (ReplayFast.packedGroup 6 0x26007800880070034005800500321aac0018629004e004a00cc01b00d6002c012801901a600f2012c01b003a065c035801b003a0084325827904c20834000800b00561adc1b388090a8a150c25784fb04aa00fc19980fb0879006e0028027005202e400d402180d60004002800b00d600940108055002e034a012c069004a00860068014803318d40438588801b02240068445011200340158019001600840338022804300640058307000606840028673044a089c036809280330014014801d0032026c005835d060e000c3bd8023084200b43254019860e0014014801d0016000c2bd867f0046042400583070006008c0358089001a0014014801d08921b4c1df864b0d2615ec33f84c50a3a14f40a2801906aa0d6c19c82ab05e60b2c0d2804105c61efa00cc00500d60c1c044800d0052007400580030c961a4c29e814508921b4c13d84f5098a008c1df857b06720aac179837b00e20b2a00bc027044e018c026400180020032005c00b00d5000e007800500061684025824100a60072001c089001a000c22285e28007000c00ac0830d55000e0028015003a065c01182ab00061dcc0028015003a01ac044800d0cfe112402c801905e6005c1ae87a309ba136c232847509ee0b1417c80770f720dec1ba829b021600c200bc2f300d6022400684490032001401182ab00ea027c14b826d0d6e073c2b180170a8600ec3264017813e03a401b812b00f5000e03580030d5606cc0244003810e008c15583b506fa0224006800500ea1dcc00a8755003a012c00b8059020e0bcc001809b06ba1e8c1fe84dd00761ba42604003800601d404f8297006a00ec16584c30c961c2404a4017811211240064011810e0934034400f80d60004222800c800b01ac000800d088a01ac000800d0316015c00281eb0022101400c802307e20bcc206852708c6003c00e80170c6a08941138715011601342d08039029a010c09380d4802f01ac007801d0046015c2028019000a05741f882f303d6103428e873f01620abc154851b0e1212a42bd867f0a9e014400b864a801f008c02b83f105e6101400c800503d601ac206851d0e7e146c0d083db02ba108c30e860b08321adc1b3833302610016008806b0002003400d80050315002e000818b001900160088307003a001401080330c96008c02b806b009608340b08423080a00642bd867f001e002c13c8097011a1adc2b1803f0a8a0d5c1af84af00b900fe2b1872b00ed00ce008806b000200342d08025813e0214022809080231aac0358001001a015c01180110ba2062a008c06b000200340c586ab00ae008c008821b004a019c08f40118d560ce402b82f300d6012c0238023055600cc2028019000200341f8801d0042058401f820d0b4214142848011013e0fdc26482c505960aec01d81cf0bc603a401b812b0229011e01186ab00ae01ac1f8845d0a02143431e86b6804b011c39e8093044d00860128056802f098c10a82790042005c0ea405d84c601f4010401787c6005a02bc06b000202cc02ac44900b1014e040804680a30264113404780fe178a01ac777006900de01b809d0a5500c601884bf00a6017201ec10d0c6900a601380150b41003600686628047015422286c880331b4c1de86c8802708fc00e400f84f2125c24e849b09521ba401087cf002601e40dd80ef01da03c403780b107ea0714014800f007a0142008c16101361e4413586ee801f004402b8019099d0036011800d00be003a012c0d300d500360068023832e180a006c00d008e009c3fb8227011e0894003865d00461cf43a2814d0b9a046c1df833d00860634155850909920b1c15d871b0229008e011807300ca1482006c06b001a009c01287310cb900963fb83f108ba1404286863d0cb100362e6808f0cb2011c02187f7004a0aac0064037815600da04fc13d006d027604f8036813302b401b404f884e013a00fc427003d00560138014812b1fc40354091820a00da03ec1bd037e01f203cc37f07da0e22038c07100f1022e05d803680ff01ac000807e81130004035408780d600040688445008d016e24b849d0e1213ec02d4085815e00da035c0db0dad0016132826b000a00da032c085027500de2e08445006e16ba024c7f70002036a01ac0490369009e013819b006a01ac222800f0fee082411285af00ca019c02a406b888a01ac0234083801e0a243f9406b806a009e2228063004e02f40358222804b109c19b8024800b070c002401581ca0052040c753002901ee3b7801480eb07fc00a407383860602036c16b002901ae0bd801480b3016436940698b4211140cc858c80cb05f400a40638eb2005202fc22500ea089a02ec40d03a6101a02cc6d500021fda02ac6cb00021972027c37d083e19e2024c763022d011e041858c804f1c640674021842a09e4129401f870a061c3e3401d8152186a00cc3ed07ea007a00bc2630f9e004c0604005800a1fcc3554005802e062c00e8445004e011c22480bf009e001400a86d70da6178c35b87cd02b207ac2bc864b04be00842a28495038e0fc400c4021815e158c136813f00420c82023c21b02b5009e0d080270012086c40d85a0804f02fc09e80af00060404043809901c20124298805c803b111400e80270c310076222879d0ce601542c34017802e1e7430140178166005c00e80af0641)) (q (ReplayFast.packedGroup 2 0x13c2a2853d0a82127c39f846f04420c4c248801f012e0fbc0304011800600240028017003a0044011800500d600040018017003a00240af81a108461a4c010800b0af6192c130820f0056112435b83670666004c11080190a8613ec13a807680331adc035800b0ca20fdc017401380160ccc010805b00d5) (ReplayFast.packedGroup 1 0x38001001e19fa000c00d002a003c008800300d60014000802b07f6002c2bd802300120edc00b801d02be108c010864b04c2083c35b83670ca2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h36 h60 h100 h107 h125 h126 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u118 := (R u128 (R u126 (R u125 Z3186 125) 126) 128)
  have u110 := (R u128 (R u126 (R u125 Z3187 125) 126) 128)
  have u94 := (R u128 (R u126 (R u125 Z3188 125) 126) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1220,Z2824,(R Z4018 u93 93)⟩,⟨(R u1 Z389 1),Z1572,Z3443,(R Z4098 u60 60)⟩,⟨(R (R Z701 u94 94) u110 110),(R u57 Z2074 57),Z3775,(R (R Z701 u94 94) u110 110)⟩,⟨Z913,(R u57 Z2497 57),Z3939,Z913⟩⟩,⟨⟨(R u65 Z68 65),Z1313,(R u57 Z2954 57),Z4036⟩,⟨Z469,(R u101 (R u65 Z1692 65) 101),Z3572,(R Z4132 u107 107)⟩,⟨Z762,(R (R (R Z2168 u105 105) u110 110) u122 122),Z3829,Z762⟩,⟨Z970,Z2619,(R Z3957 u60 60),Z970⟩⟩,⟨⟨(R u36 Z160 36),(R u28 Z1397 28),(R u128 (R u126 Z3301 126) 128),(R (R Z4057 u93 93) u107 107)⟩,⟨Z490,(R (R Z1813 u100 100) u107 107),Z3651,(R Z4150 u60 60)⟩,⟨Z798,Z2261,Z3884,Z798⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R u36 Z2663 36),(R Z3977 u60 60),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩⟩,⟨⟨(R u71 Z320 71),Z1506,Z3337,Z4075⟩,⟨(R Z593 u92 92),(R u101 Z1938 101),Z3715,(R Z593 u92 92)⟩,⟨Z882,Z2347,Z3914,Z882⟩,⟨(R u71 Z1174 71),(R u37 Z2712 37),Z3995,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1227,(R Z2881 u64 64),Z4023⟩,⟨(R (R Z436 u89 89) u105 105),Z1606,Z3500,(R Z4116 u107 107)⟩,⟨(R u7 Z707 7),Z2126,Z3782,(R u7 Z707 7)⟩,⟨Z924,Z2563,Z3943,Z924⟩⟩,⟨⟨Z87,(R (R (R Z1338 u89 89) u92 92) u122 122),(R u57 Z3011 57),Z4041⟩,⟨Z476,(R u36 Z1724 36),Z3589,Z4136⟩,⟨Z772,Z2195,Z3833,Z772⟩,⟨Z999,(R Z2643 u113 113),Z3962,Z999⟩⟩,⟨⟨Z181,(R u28 Z1405 28),(R u128 (R u126 Z3305 126) 128),(R Z4061 u93 93)⟩,⟨Z522,(R u36 Z1843 36),Z3656,(R Z4155 u60 60)⟩,⟨Z811,(R (R Z2270 u100 100) u107 107),Z3896,Z811⟩,⟨(R (R Z1126 u94 94) u118 118),Z2677,Z3982,(R (R Z1126 u94 94) u118 118)⟩⟩,⟨⟨(R u71 Z331 71),Z1514,Z3353,Z4085⟩,⟨(R Z598 u92 92),(R u37 (R u7 Z1974 7) 37),Z3721,(R Z598 u92 92)⟩,⟨Z894,Z2392,(R Z3923 u107 107),Z894⟩,⟨Z1193,Z2754,Z4000,Z1193⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z1244 57),(R u57 Z2916 57),Z4027⟩,⟨Z450,(R u128 Z1641 128),Z3514,Z4122⟩,⟨(R u7 Z723 7),Z2141,Z3787,(R u7 Z723 7)⟩,⟨Z947,(R (R (R Z2588 u113 113) u118 118) u122 122),Z3947,Z947⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1384,(R u57 Z3015 57),Z4045⟩,⟨Z480,Z1755,Z3613,(R Z4141 u107 107)⟩,⟨Z778,Z2227,Z3861,Z778⟩,⟨(R Z1018 u92 92),Z2647,Z3967,(R Z1018 u92 92)⟩⟩,⟨⟨Z261,(R (R u28 Z1418 28) u60 60),(R u128 (R Z3315 u127 127) 128),Z4066⟩,⟨Z546,(R u101 Z1890 101),Z3668,(R Z4161 u127 127)⟩,⟨(R u65 Z849 65),(R u37 Z2291 37),Z3902,(R u65 Z849 65)⟩,⟨(R u7 Z1135 7),Z2686,Z3986,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z339 7),Z1557,Z3386,Z4089⟩,⟨Z609,Z2025,Z3756,Z609⟩,⟨Z902,Z2437,Z3928,Z902⟩,⟨Z1199,Z2766,Z4008,Z1199⟩⟩⟩,⟨⟨⟨Z61,(R u57 Z1254 57),(R u57 Z2926 57),(R Z4031 u60 60)⟩,⟨Z458,(R u37 (R u1 Z1666 1) 37),Z3566,(R Z4126 u60 60)⟩,⟨(R u71 Z745 71),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3823,(R u71 Z745 71)⟩,⟨Z961,Z2594,Z3953,Z961⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z3233 u61 61) u64 64),(R Z4050 u93 93)⟩,⟨Z484,(R Z1761 u100 100),Z3618,(R (R Z4146 u107 107) u127 127)⟩,⟨Z791,(R u36 Z2234 36),Z3880,Z791⟩,⟨Z1023,(R u36 Z2653 36),Z3973,Z1023⟩⟩,⟨⟨Z289,Z1501,Z3328,(R Z4071 u107 107)⟩,⟨Z574,(R u37 Z1908 37),Z3708,Z574⟩,⟨Z875,Z2336,Z3906,Z875⟩,⟨(R u71 Z1165 71),(R Z2698 u100 100),(R Z3991 u107 107),(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1566,Z3425,Z4094⟩,⟨Z652,Z2031,Z3761,Z652⟩,⟨Z906,(R Z2460 u64 64),Z3932,Z906⟩,⟨Z1209,Z2808,Z4013,Z1209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1221,(R (R Z2856 u117 117) u127 127),Z4019⟩,⟨(R u1 Z398 1),Z1584,Z3449,(R Z4102 u127 127)⟩,⟨(R (R Z702 u94 94) u110 110),(R u57 Z2076 57),Z3776,(R (R Z702 u94 94) u110 110)⟩,⟨Z915,(R u57 Z2499 57),Z3940,Z915⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1335 u89 89) u92 92) u94 94),(R u57 Z2955 57),Z4037⟩,⟨Z470,(R u101 (R u65 Z1698 65) 101),Z3582,Z4133⟩,⟨Z768,Z2191,Z3830,Z768⟩,⟨(R u28 Z984 28),Z2620,(R Z3959 u127 127),(R u28 Z984 28)⟩⟩,⟨⟨(R u36 Z161 36),(R u28 Z1399 28),(R u128 (R u126 Z3302 126) 128),(R Z4058 u93 93)⟩,⟨Z493,(R u36 Z1819 36),Z3652,(R Z4152 u127 127)⟩,⟨Z801,Z2262,Z3885,Z801⟩,⟨Z1076,(R u36 Z2666 36),(R Z3979 u127 127),Z1076⟩⟩,⟨⟨(R u71 Z321 71),Z1508,Z3339,(R Z4076 u60 60)⟩,⟨(R Z595 u92 92),(R u37 (R u7 Z1962 7) 37),Z3716,(R Z595 u92 92)⟩,⟨Z884,Z2383,Z3920,Z884⟩,⟨(R u71 Z1175 71),(R u37 Z2716 37),(R Z3996 u60 60),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1232,(R Z2884 u64 64),Z4024⟩,⟨Z440,(R u28 Z1611 28),Z3503,(R Z4117 u107 107)⟩,⟨(R u7 Z714 7),Z2138,Z3783,(R u7 Z714 7)⟩,⟨Z926,Z2564,(R Z3944 u93 93),Z926⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1339 u89 89) u94 94) u122 122),(R u57 Z3012 57),(R Z4042 u107 107)⟩,⟨Z477,(R u36 Z1726 36),Z3591,(R Z4137 u60 60)⟩,⟨Z773,Z2223,Z3835,Z773⟩,⟨Z1000,(R (R Z2644 u113 113) u123 123),Z3963,Z1000⟩⟩,⟨⟨Z184,(R u28 Z1406 28),(R u128 (R u126 Z3306 126) 128),(R (R Z4062 u60 60) u93 93)⟩,⟨Z525,(R u36 Z1844 36),Z3658,(R Z4157 u127 127)⟩,⟨(R u1 Z830 1),(R (R Z2271 u100 100) u107 107),Z3898,(R u1 Z830 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z2678,(R Z3983 u93 93),(R (R Z1127 u94 94) u118 118)⟩⟩,⟨⟨(R u71 Z332 71),Z1517,Z3382,Z4086⟩,⟨Z599,(R u101 (R u71 Z1997 71) 101),Z3722,Z599⟩,⟨Z895,Z2394,(R Z3924 u107 107),Z895⟩,⟨Z1195,Z2757,(R Z4001 u93 93),Z1195⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1245 57),(R u57 Z2917 57),Z4028⟩,⟨Z453,(R u128 Z1642 128),Z3515,Z4123⟩,⟨(R u71 Z736 71),Z2142,Z3789,(R u71 Z736 71)⟩,⟨Z948,(R (R (R Z2589 u113 113) u118 118) u122 122),Z3949,Z948⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1388 u89 89) u92 92),(R u128 Z3095 128),Z4046⟩,⟨Z481,Z1756,Z3614,(R Z4142 u107 107)⟩,⟨Z779,(R u36 Z2228 36),Z3866,Z779⟩,⟨(R Z1020 u92 92),Z2648,Z3970,(R Z1020 u92 92)⟩⟩,⟨⟨Z264,(R Z1469 u61 61),Z3319,Z4068⟩,⟨(R u28 Z563 28),(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3670,(R Z4162 u60 60)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z2299 u61 61),Z3903,(R (R Z859 u89 89) u113 113)⟩,⟨(R u7 Z1139 7),Z2688,Z3988,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z341 7),Z1560,Z3390,Z4090⟩,⟨(R Z621 u5 5),(R u36 Z2028 36),Z3758,(R Z621 u5 5)⟩,⟨Z903,Z2439,Z3929,Z903⟩,⟨Z1200,Z2769,(R Z4009 u107 107),Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1288,(R u57 Z2927 57),(R Z4033 u127 127)⟩,⟨Z459,(R u37 (R u1 Z1672 1) 37),Z3568,(R Z4127 u60 60)⟩,⟨(R u71 Z748 71),(R (R Z2165 u105 105) u110 110),Z3826,(R u71 Z748 71)⟩,⟨Z964,Z2615,Z3954,Z964⟩⟩,⟨⟨Z141,(R (R Z1392 u92 92) u123 123),(R (R Z3234 u61 61) u64 64),(R Z4052 u93 93)⟩,⟨Z485,Z1765,Z3619,Z4147⟩,⟨Z795,Z2236,Z3881,Z795⟩,⟨Z1025,(R u36 Z2657 36),Z3974,Z1025⟩⟩,⟨⟨Z290,Z1502,Z3330,Z4072⟩,⟨Z576,(R u37 Z1909 37),Z3710,Z576⟩,⟨Z876,Z2340,(R Z3908 u93 93),Z876⟩,⟨(R u71 Z1167 71),(R Z2699 u100 100),Z3992,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1568,Z3427,Z4095⟩,⟨Z656,Z2035,Z3762,Z656⟩,⟨Z907,(R Z2461 u64 64),(R Z3933 u60 60),Z907⟩,⟨Z1213,Z2811,(R Z4014 u60 60),Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1225,Z2859,Z4020⟩,⟨(R u65 Z415 65),Z1585,Z3458,Z4114⟩,⟨(R (R Z704 u94 94) u110 110),(R u57 Z2080 57),Z3778,(R (R Z704 u94 94) u110 110)⟩,⟨Z917,(R u57 Z2503 57),Z3941,Z917⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R u57 Z2956 57),Z4039⟩,⟨Z472,Z1712,Z3585,Z4134⟩,⟨Z770,Z2193,Z3831,Z770⟩,⟨(R u28 Z987 28),(R (R Z2641 u113 113) u123 123),Z3960,(R u28 Z987 28)⟩⟩,⟨⟨Z162,(R u28 Z1400 28),(R u128 (R u126 Z3303 126) 128),(R Z4059 u93 93)⟩,⟨Z514,(R u36 Z1839 36),Z3653,Z4153⟩,⟨Z802,Z2265,Z3886,Z802⟩,⟨Z1080,Z2674,Z3980,Z1080⟩⟩,⟨⟨(R u71 Z327 71),Z1511,Z3341,(R Z4078 u127 127)⟩,⟨(R Z596 u92 92),(R u37 (R u7 Z1971 7) 37),Z3718,(R Z596 u92 92)⟩,⟨Z891,Z2385,Z3921,Z891⟩,⟨Z1182,(R u37 Z2719 37),(R Z3998 u127 127),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z1239 57),(R Z2885 u64 64),Z4025⟩,⟨Z446,(R u28 Z1612 28),Z3508,Z4119⟩,⟨(R u7 Z716 7),Z2139,Z3784,(R u7 Z716 7)⟩,⟨Z938,Z2565,Z3945,Z938⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1341,(R u57 Z3013 57),Z4043⟩,⟨Z478,(R u36 Z1727 36),Z3594,(R Z4139 u127 127)⟩,⟨Z774,Z2224,Z3837,Z774⟩,⟨Z1006,(R Z2645 u123 123),(R Z3964 u93 93),Z1006⟩⟩,⟨⟨(R Z190 u100 100),(R u28 Z1408 28),(R u128 Z3308 128),(R (R Z4064 u93 93) u127 127)⟩,⟨(R Z541 u107 107),(R u37 (R Z1888 u5 5) 37),Z3663,Z4158⟩,⟨(R u65 Z840 65),(R (R Z2274 u100 100) u107 107),Z3899,(R u65 Z840 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z2680,Z3984,(R (R Z1128 u94 94) u118 118)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1553,Z3384,(R Z4087 u107 107)⟩,⟨Z602,(R u101 (R u71 Z2000 71) 101),Z3724,Z602⟩,⟨Z899,Z2401,Z3925,Z899⟩,⟨Z1196,Z2760,Z4002,Z1196⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1248 57),(R u57 Z2918 57),Z4029⟩,⟨Z456,(R u128 Z1652 128),Z3534,Z4124⟩,⟨(R u71 Z739 71),Z2143,Z3791,(R u71 Z739 71)⟩,⟨Z952,(R (R Z2591 u113 113) u122 122),Z3951,Z952⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4047 u60 60)⟩,⟨Z482,Z1757,Z3616,(R Z4143 u107 107)⟩,⟨Z785,Z2230,Z3868,Z785⟩,⟨(R Z1021 u92 92),(R u36 Z2650 36),Z3971,(R Z1021 u92 92)⟩⟩,⟨⟨Z284,(R Z1470 u61 61),Z3321,Z4069⟩,⟨Z568,Z1905,Z3691,(R Z4164 u127 127)⟩,⟨Z864,Z2330,Z3904,Z864⟩,⟨(R u7 Z1145 7),Z2691,Z3989,(R u7 Z1145 7)⟩⟩,⟨⟨Z360,Z1562,Z3397,Z4092⟩,⟨Z626,(R u36 Z2029 36),Z3759,Z626⟩,⟨Z904,(R Z2456 u64 64),Z3930,Z904⟩,⟨Z1201,Z2772,Z4010,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u28 Z1291 28),(R u57 Z2928 57),(R Z4034 u93 93)⟩,⟨Z460,(R u37 (R u1 Z1677 1) 37),Z3569,(R Z4130 u127 127)⟩,⟨Z758,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3827,Z758⟩,⟨Z966,Z2616,Z3955,Z966⟩⟩,⟨⟨(R u36 Z154 36),(R u28 Z1395 28),(R (R Z3235 u61 61) u64 64),(R Z4055 u93 93)⟩,⟨Z486,(R u36 Z1773 36),Z3620,Z4148⟩,⟨Z796,(R u36 Z2238 36),Z3882,Z796⟩,⟨Z1028,(R u36 Z2659 36),Z3975,Z1028⟩⟩,⟨⟨(R Z296 u69 69),Z1503,Z3331,Z4073⟩,⟨Z579,(R u37 Z1913 37),Z3712,Z579⟩,⟨Z877,Z2342,Z3909,Z877⟩,⟨(R u71 Z1169 71),(R u37 Z2703 37),Z3993,(R u71 Z1169 71)⟩⟩,⟨⟨Z386,Z1569,Z3430,Z4096⟩,⟨Z665,(R u57 Z2067 57),Z3763,Z665⟩,⟨Z908,(R u57 Z2490 57),(R Z3934 u60 60),Z908⟩,⟨Z1215,Z2815,(R Z4016 u127 127),Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1226,(R Z2880 u64 64),Z4021⟩,⟨(R u65 Z424 65),(R (R Z1603 u93 93) u127 127),Z3469,Z4115⟩,⟨Z705,Z2117,Z3780,Z705⟩,⟨Z921,Z2562,Z3942,Z921⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),(R u57 Z3010 57),Z4040⟩,⟨Z473,(R u36 Z1723 36),Z3586,Z4135⟩,⟨Z771,Z2194,Z3832,Z771⟩,⟨Z993,(R (R Z2642 u113 113) u123 123),Z3961,Z993⟩⟩,⟨⟨Z179,(R u28 Z1402 28),(R u128 (R u126 Z3304 126) 128),(R Z4060 u93 93)⟩,⟨Z515,(R u36 Z1842 36),Z3654,Z4154⟩,⟨Z808,Z2268,Z3895,Z808⟩,⟨Z1102,Z2675,Z3981,Z1102⟩⟩,⟨⟨(R u71 Z328 71),Z1512,Z3352,Z4084⟩,⟨(R Z597 u92 92),(R u37 (R u7 Z1973 7) 37),Z3719,(R Z597 u92 92)⟩,⟨Z892,Z2388,Z3922,Z892⟩,⟨Z1191,(R Z2722 u61 61),Z3999,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z1242 57),(R u57 Z2914 57),(R Z4026 u107 107)⟩,⟨Z447,(R Z1630 u64 64),Z3509,Z4121⟩,⟨(R u7 Z720 7),Z2140,Z3786,(R u7 Z720 7)⟩,⟨Z945,Z2567,Z3946,Z945⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1367,(R u57 Z3014 57),Z4044⟩,⟨Z479,(R u36 Z1728 36),Z3596,(R Z4140 u107 107)⟩,⟨Z777,(R u36 Z2225 36),Z3854,Z777⟩,⟨(R Z1017 u92 92),(R (R Z2646 u113 113) u123 123),Z3965,(R Z1017 u92 92)⟩⟩,⟨⟨Z247,(R u28 Z1411 28),(R u128 Z3310 128),Z4065⟩,⟨(R Z545 u107 107),(R u101 Z1889 101),Z3665,(R Z4159 u60 60)⟩,⟨(R u65 Z843 65),(R u37 Z2278 37),Z3900,(R u65 Z843 65)⟩,⟨(R u7 Z1132 7),Z2682,Z3985,(R u7 Z1132 7)⟩⟩,⟨⟨Z334,Z1554,Z3385,(R Z4088 u107 107)⟩,⟨Z605,(R u36 Z2023 36),Z3733,Z605⟩,⟨Z901,Z2435,Z3926,Z901⟩,⟨Z1197,Z2765,Z4004,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1253 57),(R u57 Z2922 57),Z4030⟩,⟨Z457,(R (R Z1653 u92 92) u94 94),Z3563,Z4125⟩,⟨(R u71 Z742 71),Z2158,Z3809,(R u71 Z742 71)⟩,⟨Z958,(R (R (R Z2592 u113 113) u118 118) u122 122),(R Z3952 u107 107),Z958⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z3232 u61 61) u64 64),(R Z4049 u127 127)⟩,⟨Z483,Z1758,Z3617,(R (R Z4144 u60 60) u107 107)⟩,⟨Z790,(R u36 Z2232 36),Z3875,Z790⟩,⟨(R Z1022 u92 92),Z2651,(R Z3972 u107 107),(R Z1022 u92 92)⟩⟩,⟨⟨Z288,(R Z1473 u61 61),Z3322,Z4070⟩,⟨Z573,(R u37 Z1907 37),Z3707,(R (R Z4166 u60 60) u127 127)⟩,⟨Z873,Z2333,Z3905,Z873⟩,⟨(R u71 Z1163 71),(R Z2694 u100 100),Z3990,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1563,Z3424,Z4093⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R u36 Z2030 36),Z3760,(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z905,(R Z2458 u64 64),Z3931,Z905⟩,⟨Z1202,Z2806,Z4012,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u28 Z1302 28),(R (R u57 Z2929 57) u61 61),Z4035⟩,⟨Z467,(R u37 (R u1 Z1678 1) 37),Z3570,(R Z4131 u127 127)⟩,⟨Z761,(R (R Z2167 u105 105) u122 122),Z3828,Z761⟩,⟨Z969,Z2618,Z3956,Z969⟩⟩,⟨⟨(R u36 Z157 36),(R u28 Z1396 28),(R Z3237 u61 61),(R Z4056 u93 93)⟩,⟨Z488,Z1791,Z3645,Z4149⟩,⟨Z797,(R u36 Z2241 36),Z3883,Z797⟩,⟨Z1032,Z2660,Z3976,Z1032⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1505,Z3333,Z4074⟩,⟨Z581,(R u101 Z1932 101),Z3713,Z581⟩,⟨Z879,Z2344,Z3910,Z879⟩,⟨(R u71 Z1172 71),(R u37 Z2710 37),Z3994,(R u71 Z1172 71)⟩⟩,⟨⟨Z387,Z1571,Z3439,(R Z4097 u60 60)⟩,⟨Z678,(R u57 Z2070 57),Z3764,Z678⟩,⟨Z910,(R u57 Z2493 57),(R Z3938 u127 127),Z910⟩,⟨Z1219,Z2817,Z4017,Z1219⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
