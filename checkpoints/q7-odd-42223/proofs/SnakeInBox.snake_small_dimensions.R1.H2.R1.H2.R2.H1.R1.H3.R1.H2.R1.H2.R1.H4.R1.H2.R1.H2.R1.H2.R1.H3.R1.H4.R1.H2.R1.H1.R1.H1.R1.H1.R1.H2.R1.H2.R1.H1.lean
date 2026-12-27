import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2365850 : Store4 := (node (node (node (node (node (lf 57349) (lf 1417261) (lf 123709085556881) (lf 3408193)) (node (lf 1302663) (lf 12148170915) (lf 995415378645057692) (lf 15033171975)) (node (lf 981871590655615122) (lf 35738221977629) (lf 16040943843) (lf 125355869110316)) (node (lf 15235113123) (lf 14295867589) (lf 1153061709118554334) (lf 15301640271))) (node (node (lf 2483101701) (lf 130304812884109) (lf 1531274456545656852) (lf 3490133)) (node (lf 10134659219) (lf 134702591025301) (lf 1585320401457348640) (lf 1695768)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 15906676909) (lf 17047126068)) (node (lf 95119098552453) (lf 14564335813) (lf 3285391) (lf 1884374))) (node (node (lf 1237127) (lf 16040452267) (lf 999917328870719638) (lf 3187075)) (node (lf 99516339626131) (lf 828762948696850582) (lf 15504023779) (lf 116558702215196)) (node (lf 12819095707) (lf 105015911309487) (lf 140753327751344) (lf 14362820666)) (node (lf 127005875314855) (lf 1925325) (lf 3244303) (lf 127005875314855))) (node (node (lf 95117487743109) (lf 106114751783081) (lf 68725987057755) (lf 12080021511)) (node (lf 963870385950048390) (lf 7010609527555859234970) (lf 1099008066820014244) (lf 123156577386536)) (node (lf 123708011454623) (lf 106115691421873) (lf 17114816747) (lf 14227767363)) (node (lf 792726454291169416) (lf 15906480325) (lf 3522861) (lf 792726454291169416)))) (node (node (node (lf 9518817198302440767492) (lf 90673421238059478307651596) (lf 1712273) (lf 3547567)) (node (lf 3288473609) (lf 12282388627) (lf 123710025195735) (lf 1884167)) (node (lf 85837127663781805736230924) (lf 68723839311901) (lf 9224444023324234498218) (lf 12215287860)) (node (lf 55528357404707) (lf 14295801989) (lf 1153061708313116862) (lf 1015887))) (node (node (lf 11074084997) (lf 8707709976289488486540) (lf 9003002018649834406084) (lf 3408225)) (node (lf 14161207443) (lf 9002857885867424759972) (lf 123710025212113) (lf 15301640216)) (node (lf 8117414155484147122316) (lf 35738356244527) (lf 16040943847) (lf 1695926)) (node (lf 125905424130181) (lf 114362498449544) (lf 3350935) (lf 15436873824))) (node (node (lf 22541666164741) (lf 1450033) (lf 15101272277) (lf 3416479)) (node (lf 117110136348821) (lf 101717107974313) (lf 15504007331) (lf 15436316700)) (node (lf 14966841503) (lf 140200551866527) (lf 2007219) (lf 12483264570)) (node (lf 8486285992611741450374) (lf 1925339) (lf 3277079) (lf 8486285992611741450374))) (node (node (lf 112711552966797) (lf 97318390276241) (lf 68725987057693) (lf 12483354682)) (node (lf 1261025489527685128) (lf 9224218816401005428890) (lf 130857387704518) (lf 17047027752)) (node (lf 123708011454609) (lf 9445602264933595545760) (lf 16846119099) (lf 15033172035)) (node (lf 1400875) (lf 663631) (lf 3375413) (lf 1400875)))) (node (node (node (lf 1597573) (lf 97318390292621) (lf 14295916691) (lf 3195211)) (node (lf 11879456909) (lf 1482805) (lf 140202833862815) (lf 2080903)) (node (lf 121506840682651) (lf 106115557187765) (lf 68726792429645) (lf 12080242740)) (node (lf 55528894308389) (lf 125907840311429) (lf 141304358772929) (lf 14363033684))) (node (node (lf 13221666949) (lf 4228259887) (lf 9003002017000365523092) (lf 3309929)) (node (lf 29138736029715) (lf 9002857885867424645268) (lf 123709890961569) (lf 92369446043676)) (node (lf 4228112411) (lf 106115691405487) (lf 140203773485287) (lf 15302312036)) (node (lf 125906229436549) (lf 647245) (lf 3547567) (lf 15301836900))) (node (node (lf 11342520453) (lf 35737416605737) (lf 16846135515) (lf 3383707)) (node (lf 954862087049461892) (lf 105565532897448) (lf 7315693605) (lf 98967321215016)) (node (lf 35736342732825) (lf 9371810785588751483038) (lf 1859795) (lf 116561118134336)) (node (lf 2751766537) (lf 7315497029) (lf 3490073) (lf 2751766537))) (node (node (lf 647185) (lf 11879686289) (lf 123709890977949) (lf 1105987)) (node (lf 32437539397651) (lf 35738222026797) (lf 827433) (lf 105564659515436)) (node (lf 1335331) (lf 1597507) (lf 208915598639164) (lf 1884355)) (node (lf 10994736874783114616866) (lf 1695943) (lf 3522869) (lf 10994736874783114616866)))) (node (node (node (lf 1597587) (lf 130303739125901) (lf 1744981) (lf 3342667)) (node (lf 11879587985) (lf 1387141674136010772) (lf 8265145767599913156766) (lf 12080021528)) (node (lf 121508719730843) (lf 103916399665309) (lf 15906726117) (lf 123157382692916)) (node (lf 99517413499043) (lf 8486466157489704943750) (lf 3195139) (lf 14228095060))) (node (node (lf 73735) (lf 12819243183) (lf 999917878962176198) (lf 3244399)) (node (lf 29138736029701) (lf 105015642742935) (lf 9445746397716005191840) (lf 102265050841116)) (node (lf 10805829783) (lf 106115691372703) (lf 140753462198448) (lf 105565599039546)) (node (lf 1324083581899038726) (lf 12175328519692063703106) (lf 3195149) (lf 2080892))) (node (node (lf 24740957921293) (lf 11215841098488869093392) (lf 14967070875) (lf 11274616839)) (node (lf 118209782145171) (lf 1414164371881811994) (lf 1099008066820260004) (lf 13087604776)) (node (lf 53330676293657) (lf 1441187619047702576) (lf 16443547861) (lf 15436611648)) (node (lf 97318121808009) (lf 14832771277) (lf 3424547) (lf 97318121808009))) (node (node (lf 9961593105864873607174) (lf 12953460881) (lf 123709890863261) (lf 14227767303)) (node (lf 120407194837147) (lf 33539064438813) (lf 1630363545496281130) (lf 13892943916)) (node (lf 12013838499) (lf 1728707) (lf 140204578824415) (lf 14227767375)) (node (lf 102816082649251) (lf 1513254010252525584) (lf 3309887) (lf 102816082649251))))) (node (node (node (node (lf 155655) (lf 59926672416805) (lf 14027432081) (lf 3440961)) (node (lf 1433759) (lf 12148170899) (lf 1008927826794610844) (lf 15033491552)) (node (lf 981886983952621714) (lf 68723839311925) (lf 16040943787) (lf 15436447788)) (node (lf 8338730055520019054755) (lf 15369609413) (lf 1153061709118554302) (lf 15302516836))) (node (node (lf 4630585349) (lf 6936768500368374268044) (lf 121510599237843) (lf 3490139)) (node (lf 10403094675) (lf 103915996881045) (lf 1585320401457250336) (lf 14227767320)) (node (lf 8117288054694580748428) (lf 103915996946589) (lf 15906480301) (lf 12483739706)) (node (lf 125905692598437) (lf 14564237449) (lf 3293443) (lf 1753212))) (node (node (lf 1368199) (lf 12819226791) (lf 123709622509781) (lf 3219847)) (node (lf 117110136283283) (lf 855785096552431766) (lf 15772459235) (lf 14362574876)) (node (lf 14966579355) (lf 105015911309471) (lf 2056437) (lf 123157785346106)) (node (lf 127005875298467) (lf 1794255) (lf 3260687) (lf 127005875298467))) (node (node (lf 95118293082253) (lf 11879702697) (lf 68725718605909) (lf 12080701492)) (node (lf 963870386419851398) (lf 9224227824150620029098) (lf 131407143526599) (lf 125355600674856)) (node (lf 106113677893777) (lf 106115691421857) (lf 17114816731) (lf 14228676692)) (node (lf 828755251310133384) (lf 15906611405) (lf 3260721) (lf 828755251310133384)))) (node (node (node (lf 1106053) (lf 90673421238057828838834188) (lf 15101206673) (lf 3227973)) (node (lf 5436219409) (lf 12550824099) (lf 140202833862875) (lf 1884295)) (node (lf 88521223397525) (lf 68723570810925) (lf 1941613) (lf 102266661453876)) (node (lf 55528894275619) (lf 15369543813) (lf 1148555359906676926) (lf 1695868))) (node (node (lf 13221568645) (lf 8707709974640019669132) (lf 8117540287063797563540) (lf 3490145)) (node (lf 14161240211) (lf 9002857885867424759956) (lf 141302345490653) (lf 1884184)) (node (lf 8117414157133615890572) (lf 35738356244511) (lf 17114718443) (lf 14228570196)) (node (lf 99517413499013) (lf 118760544960648) (lf 3416479) (lf 15033401440))) (node (node (lf 22541666230281) (lf 26941189365801) (lf 1558297154291458074) (lf 3441021)) (node (lf 117110136283269) (lf 106115288719529) (lf 15772442787) (lf 10469998620)) (node (lf 8191210140627843104918) (lf 140200551833775) (lf 2056419) (lf 17047175226)) (node (lf 1384489) (lf 1053962173398220994) (lf 3293463) (lf 1384489))) (node (node (lf 918828892453707908) (lf 11879686313) (lf 68725718556749) (lf 12885426183)) (node (lf 1261025489527668744) (lf 9224227823600260169882) (lf 130857387704486) (lf 98967589650476)) (node (lf 864779649745649808) (lf 9445602264933595480224) (lf 1144052309766652090) (lf 15033983072)) (node (lf 32438747504683) (lf 778319) (lf 3391797) (lf 32438747504683)))) (node (node (node (lf 1204359) (lf 103915460059301) (lf 14698602707) (lf 3244363)) (node (lf 10805715081) (lf 169328817643556) (lf 140202699612375) (lf 10469212184)) (node (lf 121506572230805) (lf 106115557187757) (lf 68726792429613) (lf 13893009460)) (node (lf 55528894341157) (lf 125908377182341) (lf 17248821441) (lf 123159530176596))) (node (node (lf 13221798021) (lf 4228243499) (lf 9003002018649834291348) (lf 3359083)) (node (lf 46730922074131) (lf 105015777091751) (lf 141302345474257) (lf 94568469331996)) (node (lf 4228112407) (lf 106115691405471) (lf 140203773452463) (lf 1884342)) (node (lf 6641602578041397330052) (lf 745549) (lf 3178761) (lf 17047519332))) (node (node (lf 11342585993) (lf 26941055115281) (lf 14832853147) (lf 1105944)) (node (lf 1237015) (lf 105565532881064) (lf 6778560549) (lf 12215189544)) (node (lf 53328528777241) (lf 9371810785588483047582) (lf 1859763) (lf 14362869824)) (node (lf 3288670217) (lf 5167947789) (lf 3522841) (lf 3288670217))) (node (node (lf 385031) (lf 106114751733905) (lf 121510733455517) (lf 1597575)) (node (lf 10404368998033204142098) (lf 35738222026781) (lf 24160010280) (lf 11543273516)) (node (lf 1306066984232058915) (lf 565315) (lf 1711436585126035516) (lf 1597564)) (node (lf 102816082665643) (lf 1827023) (lf 3359035) (lf 102816082665643)))) (node (node (node (lf 1597603) (lf 103915728511141) (lf 186923151433796) (lf 3178833)) (node (lf 14027071633) (lf 1387141674136010772) (lf 9371954918371161129118) (lf 1490968)) (node (lf 121506840682645) (lf 103916399599773) (lf 15906726061) (lf 125356405981236)) (node (lf 125905692565667) (lf 14027382981) (lf 3227907) (lf 17047388244))) (node (node (lf 188423) (lf 16040468655) (lf 999917878962176150) (lf 3285391)) (node (lf 46730922074117) (lf 7010591510958326464662) (lf 9445746397716005126304) (lf 105563585773596)) (node (lf 12819112095) (lf 140200686117047) (lf 130857723101360) (lf 13087752250)) (node (lf 100616656707747) (lf 1695949) (lf 3326221) (lf 100616656707747))) (node (node (lf 24740957888517) (lf 97318524526761) (lf 14698569883) (lf 11275395112)) (node (lf 118209782210711) (lf 1414163272302936090) (lf 1062975421309026468) (lf 13892911144)) (node (lf 53330676293649) (lf 1441187619047702560) (lf 16443547829) (lf 12885917760)) (node (lf 101716168319113) (lf 15906513101) (lf 3326247) (lf 101716168319113))) (node (node (lf 1187975) (lf 7084346957107568115856) (lf 121510330736797) (lf 14228185172)) (node (lf 102814874558611) (lf 68723570860077) (lf 16040960235) (lf 116559775957036)) (node (lf 15235063971) (lf 1859779) (lf 140204578824383) (lf 14228774996)) (node (lf 129205167022243) (lf 15101206733) (lf 3326271) (lf 129205167022243))))) (node (node (node (node (lf 286727) (lf 90671650296583557193433100) (lf 1843409) (lf 3506497)) (node (lf 927837191354318982) (lf 12550856883) (lf 1826911) (lf 15301640199)) (node (lf 1286173) (lf 35738221912093) (lf 15772442795) (lf 11543740460)) (node (lf 1351717) (lf 13758931077) (lf 1153061709118423230) (lf 1884239))) (node (node (lf 4630814725) (lf 8707709976289488486564) (lf 121510330785989) (lf 3277151)) (node (lf 10403111059) (lf 134702322458773) (lf 1585320401323032608) (lf 1753112)) (node (lf 8117414157133615939732) (lf 864795044787617948) (lf 130307497500845) (lf 12886392896)) (node (lf 99517145063557) (lf 118761216065732) (lf 3318163) (lf 2080982))) (node (node (lf 1630343) (lf 16040452263) (lf 14564384981) (lf 3375485)) (node (lf 99516339626117) (lf 855784546461073558) (lf 15369789603) (lf 123155772080156)) (node (lf 12819095703) (lf 140200551866551) (lf 2007267) (lf 125356808634426)) (node (lf 127005875364007) (lf 1794243) (lf 3211543) (lf 127005875364007))) (node (node (lf 112710479126669) (lf 12953460911) (lf 68725987057749) (lf 1490951)) (node (lf 10330320810210796666888) (lf 9224227824150620029082) (lf 131407143526567) (lf 15436415016)) (node (lf 123705863938193) (lf 7121298999747529801888) (lf 17114816699) (lf 1753155)) (node (lf 828759099802173576) (lf 14832738445) (lf 3309873) (lf 828759099802173576)))) (node (node (node (lf 1204357) (lf 90673421238059478307602444) (lf 14430150867) (lf 3342661)) (node (lf 9731940489) (lf 12550824083) (lf 140202833862871) (lf 1106044)) (node (lf 88521223397517) (lf 68723570810909) (lf 68726792478821) (lf 105565196386356)) (node (lf 29140078370853) (lf 125908377247941) (lf 17249067233) (lf 2080847))) (node (node (lf 11074117765) (lf 8707709976289488437388) (lf 9003002018649834406036) (lf 3514795)) (node (lf 7748434236364146507923) (lf 9002839869819446395028) (lf 123710025212065) (lf 1015832)) (node (lf 1302559) (lf 1432179320012783646) (lf 17114718439) (lf 1753270)) (node (lf 125906229502117) (lf 118761216065672) (lf 3449251) (lf 17047486560))) (node (node (lf 9740061023700435124228) (lf 35737416622125) (lf 14967087323) (lf 3506557)) (node (lf 810733704834072708) (lf 106115288703145) (lf 8634112179769926238370) (lf 17046929436)) (node (lf 1318945) (lf 140200551833759) (lf 2056403) (lf 13087801408)) (node (lf 2751782921) (lf 5436448837) (lf 3408153) (lf 2751782921))) (node (node (lf 253969) (lf 106114751766673) (lf 68725718556701) (lf 12886007872)) (node (lf 1269787) (lf 1548349) (lf 127008761233574) (lf 12215222316)) (node (lf 1008894837821505680) (lf 9445602264933327044768) (lf 208915598770268) (lf 15302418532)) (node (lf 32438613270563) (lf 909391) (lf 3424565) (lf 32438613270563)))) (node (node (node (lf 1335431) (lf 95119232770189) (lf 14430134419) (lf 3260747)) (node (lf 11879456905) (lf 169328817643540) (lf 140202699612319) (lf 11274616856)) (node (lf 103914386186381) (lf 106115557187741) (lf 68726792233005) (lf 116560312827956)) (node (lf 95119098552483) (lf 8412670172895966150788) (lf 141304291655872) (lf 125358553464916))) (node (node (lf 7231862348606289805445) (lf 11879702699) (lf 118211661586583) (lf 3244397)) (node (lf 29139004497941) (lf 105015777091735) (lf 9445746397716005191888) (lf 98966515908636)) (node (lf 6375858207) (lf 140200686117051) (lf 9372022478413690945710) (lf 1491068)) (node (lf 8412490009117514285188) (lf 745551) (lf 3211529) (lf 1884284))) (node (node (lf 756683911430455428) (lf 35737416605713) (lf 14967070931) (lf 10469212167)) (node (lf 1252017190627065862) (lf 1531963) (lf 125909316706469) (lf 102265856147496)) (node (lf 53330676293661) (lf 9371806279240076607646) (lf 1728691) (lf 123158187999296)) (node (lf 97318121824421) (lf 7315628109) (lf 3195163) (lf 97318121824421))) (node (node (lf 647199) (lf 12953460905) (lf 123709890928845) (lf 1105999)) (node (lf 87421711769747) (lf 68723839311931) (lf 1925227) (lf 13087637548)) (node (lf 11208532131) (lf 1614019) (lf 1711436585126035516) (lf 2080835)) (node (lf 102815948431523) (lf 1958095) (lf 3244351) (lf 102815948431523)))) (node (node (node (lf 873787397950718084) (lf 97318390243469) (lf 186923151433748) (lf 3391829)) (node (lf 7674638256168252833928) (lf 103916265447589) (lf 1843297) (lf 12885426200)) (node (lf 121508719763613) (lf 106115557138605) (lf 130307900350637) (lf 15436513332)) (node (lf 125906229436579) (lf 14564253893) (lf 3252619) (lf 15034138720))) (node (node (lf 319495) (lf 11745452199) (lf 972895731106496662) (lf 3252619)) (node (lf 46732801155093) (lf 855785096552530086) (lf 9445746397715736690848) (lf 13087506460)) (node (lf 14966595743) (lf 140200686117039) (lf 1153052362329948336) (lf 13893058618)) (node (lf 127004935774371) (lf 1679555) (lf 3162383) (lf 127004935774371))) (node (node (lf 9887797112474236461060) (lf 106114751783085) (lf 9224371956933029675162) (lf 11543085063)) (node (lf 819742003734659206) (lf 105015911211163) (lf 1099004218327990436) (lf 116559507521576)) (node (lf 106113677910173) (lf 1441187619047604256) (lf 16443416757) (lf 17047224384)) (node (lf 6789194545579406164104) (lf 14027432077) (lf 3326251) (lf 6789194545579406164104))) (node (node (lf 1302673) (lf 12282405043) (lf 1008927827197329612) (lf 1753095)) (node (lf 120407060603027) (lf 68723570860061) (lf 15906726115) (lf 14362705964)) (node (lf 11476983971) (lf 1613893) (lf 140204578693311) (lf 1753167)) (node (lf 1053937981860438178) (lf 1712333) (lf 3350935) (lf 1053937981860438178))))) (node (node (node (node (lf 286739) (lf 90673421238059478307651620) (lf 15101206673) (lf 3522881)) (node (lf 1187857) (lf 12282388643) (lf 1576312102422429726) (lf 15301927012)) (node (lf 85837127663781805736280084) (lf 68723839311917) (lf 16846250155) (lf 17047060524)) (node (lf 24741763391523) (lf 15369674949) (lf 9445881521099197104318) (lf 1884367))) (node (node (lf 10000343173) (lf 8707655931444491223180) (lf 121510599237829) (lf 3318163)) (node (lf 12013723795) (lf 6936804533563976614036) (lf 123710025212121) (lf 15033171992)) (node (lf 8117414157133615939724) (lf 1564735) (lf 201218077605934) (lf 1597622)) (node (lf 125906229469349) (lf 972891882010476680) (lf 3326211) (lf 125359358771296))) (node (node (lf 1122313) (lf 16040583343) (lf 15101272279) (lf 3391869)) (node (lf 117108525670533) (lf 106115288719541) (lf 15772475619) (lf 125354795368476)) (node (lf 14966579351) (lf 140200551866543) (lf 2007251) (lf 15436562490)) (node (lf 6715398561535624495238) (lf 1925315) (lf 3227927) (lf 6715398561535624495238))) (node (node (lf 95118293049477) (lf 106114751766697) (lf 53332555767837) (lf 1491079)) (node (lf 1261025489527685140) (lf 9224227824150619963546) (lf 131407143297191) (lf 11275305000)) (node (lf 123708011454621) (lf 9445602264933595545776) (lf 16846250171) (lf 1753283)) (node (lf 828759099802157192) (lf 8707854109071898083468) (lf 3326257) (lf 828759099802157192)))) (node (node (node (lf 1335429) (lf 97318390292645) (lf 14698586323) (lf 3162443)) (node (lf 10805715085) (lf 6863008549520194945170) (lf 123710025162911) (lf 2080775)) (node (lf 103914654638235) (lf 68723570745373) (lf 68726792478765) (lf 13087703092)) (node (lf 55528357437477) (lf 117111747289221) (lf 17249067201) (lf 2080975))) (node (node (lf 11074183301) (lf 1433647) (lf 9002984002601856041108) (lf 3228009)) (node (lf 1220629) (lf 9002857884217955877012) (lf 141302345474265) (lf 2080792)) (node (lf 2080595991) (lf 106115691405495) (lf 17114718383) (lf 15033876576)) (node (lf 125905692565637) (lf 118761216049288) (lf 3514795) (lf 15436906596))) (node (node (lf 92918464454789) (lf 35737416622121) (lf 14832853203) (lf 3539325)) (node (lf 954848892909928580) (lf 101717040857256) (lf 7315693637) (lf 94569274638376)) (node (lf 35736342749209) (lf 7084410014100092207262) (lf 2056371) (lf 13893107776)) (node (lf 3288670245) (lf 6241755205) (lf 3424537) (lf 3288670245))) (node (node (lf 385041) (lf 12953460909) (lf 123709890978005) (lf 1597447)) (node (lf 32437673631771) (lf 35738222026805) (lf 130857387475110) (lf 102266124582956)) (node (lf 1008911880453079184) (lf 9445602263833815416992) (lf 208915598770236) (lf 1884227)) (node (lf 58827831877675) (lf 1712335) (lf 3506485) (lf 58827831877675)))) (node (node (node (lf 1335443) (lf 130303739125925) (lf 8043744303020015894674) (lf 3293515)) (node (lf 14026940553) (lf 169328347742228) (lf 140202699579551) (lf 11543085080)) (node (lf 121506572230797) (lf 103916399665325) (lf 13429720636300764741676) (lf 14362771508)) (node (lf 99517145063587) (lf 15503909063) (lf 3187075) (lf 15436775508))) (node (node (lf 1105927) (lf 11879702695) (lf 122609976533143) (lf 3211631)) (node (lf 46731190542357) (lf 101717107859607) (lf 8302034753247350751392) (lf 12215091228)) (node (lf 10805829787) (lf 106115691372719) (lf 140753462198480) (lf 2080950)) (node (lf 8412526037914533249156) (lf 876623) (lf 3178765) (lf 2080998))) (node (node (lf 1155085) (lf 35737416572945) (lf 16846151899) (lf 10470088732)) (node (lf 100615985488019) (lf 1414164371881812010) (lf 1099008066820260036) (lf 105564391079976)) (node (lf 35736342700049) (lf 1581121) (lf 1126034062429536434) (lf 125357211287616)) (node (lf 101716705222823) (lf 14027432133) (lf 3522845) (lf 101716705222823))) (node (node (lf 647215) (lf 11879653521) (lf 123709890928797) (lf 1695879)) (node (lf 102815008792731) (lf 68723570860085) (lf 7315742763) (lf 11543371820)) (node (lf 11476967587) (lf 1630403) (lf 141304358887647) (lf 2080963)) (node (lf 129205167038635) (lf 1712209) (lf 3277119) (lf 129205167038635)))) (node (node (node (lf 1409359877) (lf 130303739076749) (lf 186922681532436) (lf 3424597)) (node (lf 1812127763) (lf 101716973625493) (lf 1585320401457348688) (lf 1597464)) (node (lf 121508719730829) (lf 106115557138589) (lf 15906676941) (lf 12080611380)) (node (lf 99517413531813) (lf 13356277897) (lf 3260675) (lf 15302574180))) (node (node (lf 1122439) (lf 12819226795) (lf 999917878962077846) (lf 3449251)) (node (lf 46732801187861) (lf 855785096552530070) (lf 9445746396616225063072) (lf 10469629980)) (node (lf 10671579287) (lf 140200686117023) (lf 140753461969072) (lf 116560715481146)) (node (lf 100617059377319) (lf 1794253) (lf 3211535) (lf 100617059377319))) (node (node (lf 86321394720901) (lf 11879702701) (lf 1810525) (lf 11543830572)) (node (lf 963857191810515078) (lf 138001528610971) (lf 9003074083391570215076) (lf 14362673192)) (node (lf 123705863954589) (lf 1441187618913386528) (lf 134705476960436) (lf 1597519)) (node (lf 828759099802173604) (lf 14832738501) (lf 3391789) (lf 828759099802173604))) (node (node (lf 1433745) (lf 12550840499) (lf 1008927827197329564) (lf 1753223)) (node (lf 120409073885339) (lf 35738221977645) (lf 15906726059) (lf 123156845821996)) (node (lf 15235080355) (lf 11953940561512599404548) (lf 140203773386943) (lf 15033172047)) (node (lf 1053944579064422562) (lf 15101206733) (lf 3375425) (lf 1053944579064422562))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x723ddc3870851 0x7040f243c7878e 0xc840b3836a8f7b 0x5940af80848f7f) (w 0x15842b183ca8f83 0x1f1632485ea8f87 0x169e00485a90b4d 0x16a620582770a7d)) (q (w 0x184a3e3c5ad0bd9 0x241dc859b0c7a 0x1f2e324861c8f93 0x166a303c5b10c0d) (w 0x16fa2cdc0090b3a 0x2403c85990c86 0x16c07880ef0b3b 0x180a02dc109020e))) (q (q (w 0x5ec26640ef8c7e 0x79c04b854081e3 0x102c25d410784ee 0x41e0d381068213) (w 0x18043e6c6490c8d 0xd6c3e8c5710f9f 0x1f563e7835a8fa7 0x18823e9c1590fa5)) (q (w 0x1f1c32545af8b5e 0x14840d684d88faf 0x5840b480848fb3 0xc2c0c982928fb7) (w 0x1f7e031809c8fbb 0x8b23f0c18d0525 0x32415747e380c6 0x1f9e07b82e48fcb)))) (q (q (q (w 0x1342de86410b65 0x11c07445b380f2 0x1fae23685708fd3 0x106a3f6c5af0bdd) (w 0x17b430f829309a6 0x134e2b8864b0b5a 0x16b62f586490b99 0x17c22f5c40d0871)) (q (w 0x11c41e547ef8b62 0x103421d47f188f2 0x1fd626084ea8fe7 0x1fde14180c30555) (w 0x18a23fcc40d0879 0x191e25086470c92 0x1814315c62d0c55 0x1fee3e7835e8c0b))) (q (q (w 0x37a3fec4770859 0x1ffe15e82c1028a 0xee42df86430c21 0x50c080461180f2) (w 0x200e26585569003 0x72402c2750a7d 0x2b2403c73b0cd2 0x1d8c00e48098822)) (q (w 0x202e3e286008ec7 0x203613582750de1 0x17522efc6490bbd 0x13b22e2c5c50c86) (w 0x164c2a045d5872e 0x1926290826f080a 0xaa22d2c5a50b95 0x65c15445cb8502))))) (q (q (q (q (w 0x175e2d885d6901f 0x8e4408c13b0109 0x2056316864c9027 0x160a199c3330109) (w 0xe1c26e48178676 0x21240dc5591033 0xe5c21e481d84c6 0xbae2b282ea903f)) (q (w 0x1a92410c52d0b05 0x1b7a411c6ab072e 0x135a412c6e5072e 0x8fc04248278982) (w 0xa34145801c9053 0xbfc18187049057 0x20b63f6841e85ff 0x20be19e833f0109))) (q (q (w 0xafa418c5510859 0x96c0424833868a 0xba409d8828906b 0xcc4199413b85ca) (w 0xcce2b287b88663 0x10ea414c1f505d1 0x3dc04248378a9a 0x20ee24685849073)) (q (w 0x20f6378830b0eb5 0x20fe1a383490109 0x107a3b9c7730039 0xd7c30085ab0c3a) (w 0x1eac18386fe8b57 0x21061a082e28c3b 0x1362421c31705c9 0xe1c26b4845898a)))) (q (q (q (w 0x20e60f98838908f 0xb92420c1f31081 0x214424c0f70686 0x18fc30f484b9082) (w 0x14fa427c64b109b 0x212a131c52f04c6 0x21462a4854300c6 0xe5c40f855109d9)) (q (w 0x215631f864a90a7 0x162a42bc7d70add 0xee242cc2e508b2 0x2122cbc5970c1e) (w 0x17aa11dc0990476 0xe5c21f460f872e 0x2176204808490b7 0x99613c82650109))) (q (q (w 0x1ac242fc54b0b05 0x13040e086c709e2 0x14b41cb84e909de 0x1b3436486c30d6e) (w 0x218e0e084ec90c3 0xe1c21484a90749 0x12a620685eb0ab2 0x219624484130871)) (q (w 0x99419f84910b11 0x1372433c52d0a7e 0x15640d488698726 0x206626088188353) (w 0x21ae0d7819b0039 0x17da436c0990109 0x1e419685c30c76 0xc4413f82a890df)))))) (q (q (q (q (q (w 0xf8c27f83ca90e3 0xa1419782e490e7 0x5643fd856e90eb 0xa9c2a482b090ef) (w 0x9b41aa836c854f 0x13042ea42b180fe 0x3be07785ce90f3 0x174243dc38b09b9)) (q (w 0x4fc081487d8c5a 0x2206034822c90ff 0x16861dc85a10c29 0xaf230ac2f106b1) (w 0x2f420f48838376 0x221e034812a910b 0x49a444c1030249 0x21fa445c0ed029a))) (q (q (w 0x564073487f814a 0x223e0a8835a911b 0xb02309c6130771 0x6b4157489181b2) (w 0x22560e082bc9127 0x1e430d86410b79 0x10a244cc3f9112f 0x15342a184bf07ae)) (q (w 0x227605181029137 0x1e244fc0c90555 0x16c42e945bf8b7e 0x173e31f85ce8b63) (w 0x1ffa2e8c8150ba1 0x213c20e45d38376 0x1eb240ac5730fff 0xbdc14a484f88ca)))) (q (q (q (w 0x228e232841c9143 0x10ca452c3190551 0x15c2215c42b0a8e 0x159c43a443385ee) (w 0xafc1218810914f 0x112421548118582 0x111421648a988ee 0x3ac2d682949157)) (q (w 0x3a4077835e8b5b 0x9fc18b82ae915b 0x22c627d853e915f 0xee2459c0bd0b59) (w 0xc0c3dc46198c32 0x11a42b848b58eba 0x1fb63f6841c916f 0x14b427448b9852a))) (q (q (w 0x15d43eb82989177 0x182a14cc30d017e 0x1514431460b8c7a 0x9dc02981e490c7) (w 0x22fe0fa8182917b 0x23060ca81f50445 0x15c2461c50303f9 0xa54462c5ed10aa)) (q (w 0x117c05e87ec918f 0x232618580bd052a 0x22ea465c6690109 0xefc23f48cd8982) (w 0x14bc29c447f8906 0x192c2b84483810a 0xc2c46287e0919f 0x231646282928fc3))))) (q (q (q (q (w 0x11f2468c3c908f9 0x136a469c3bd078a 0xb92270c4e10a8a 0x231246ac285062a) (w 0x232418586a90326 0x11342c348d788be 0x14bc28f847d0f86 0x9d40428483067a)) (q (w 0x57434a86530d42 0x163c469847f02c6 0xdb4165869a8907 0x161c19d869a8b0f) (w 0x161e2c7869504ea 0xfbe1fa83ef0a7d 0x117c3f084830b0d 0x232446b869d0832))) (q (q (w 0x161e464869c8907 0x2123f0c82f0b09 0xe9246bc34b069a 0x219a46cc37506ee) (w 0x194c35086ab080a 0x1fc435846a18b22 0x11427748db8db2 0x232435048dd8086)) (q (w 0x1f82241c4830b0e 0x12f41ec84070f86 0x2122c3c591091a 0xe9219bc339066e) (w 0x10e2350c3df07b2 0xf2a3f0c44f089a 0x14fc2a083e309f6 0x232424186ae89f7)))) (q (q (q (w 0x68c26084da8907 0x45c41582e88347 0x159c1e544db80ce 0x237e1cb84389193) (w 0x123422388370b09 0x11e02383ac906f 0x1f6c417852f0b11 0x161a256c4ad02d2)) (q (w 0x146c29e4587888e 0x9bc1f748e18a56 0x12b42c3872c91c7 0x164c47187270cce) (w 0x161e296853e895b 0x1cee39d87f10d71 0x1c1c256c4ad0dd9 0x1394415855691cb))) (q (q (w 0xf14227845106aa 0x184240836b03c2 0x2740318221043e 0x1f40b480530a6a) (w 0x8861f1807b00fe 0x239e46c8395075d 0x231c14c82f70e75 0x155c0f0882b030a)) (q (w 0x113c22884e309ce 0xddc02284fb0732 0x1504285853f08be 0xe561ba839489c7) (w 0x139e05f80bd0d25 0xea41bb84e30fe2 0x157c4738447072a 0x15041f184190522))))))) (q (q (q (q (q (q (w 0xcc40a54395880a 0x155c223828f01c2 0x1f6c04284e5097a 0x114c22682450a6a) (w 0x13ec0f0844f08a2 0x2c00780110342 0x146c1108395001a 0x150429f86490abe)) (q (w 0x1014137829111c6 0x1cea070c4190b26 0xc3417b836b0662 0x117c25888c705da) (w 0xbdc173873a8297 0x90446382ed061a 0x113425e87db048e 0x236427d845108a6))) (q (q (w 0x164c29f845f0296 0x1fc4349414b880a 0x52c05f80bd0d3e 0x146c11080e1007e) (w 0x19242a0853f0abe 0x164c471826f080a 0x1202070c2910832 0x52e04e83e500c6)) (q (w 0xdba110c8d909f5 0x1f40b482b10626 0x231c05f86cc848b 0x12c41b782ed0642) (w 0x148c29e42b188be 0xd542408247072b 0x5241908313089a 0x164c1b6836f097a)))) (q (q (q (w 0xcc435c435584de 0xc3417b83670cae 0x139c463444f85da 0xac41aa8167089e) (w 0x106414882cf048a 0x384137859308be 0x101425688e511c6 0x10243ef40e18b26)) (q (w 0xeec1e1847c848b 0x114422982e48563 0x484033882a86ab 0x8a2227c45306aa) (w 0x11f41f281211072 0xac4469847f089e 0x12c642a8432895b 0x12b4271c3e308f9))) (q (q (w 0x113e469847f089e 0x912256c82f0e6d 0x12b2122c26f02c6 0x142c2b644e58cce) (w 0x153c17044e7845a 0x2140f982e785ce 0xac4227811102ba 0x22ea227c47f0642)) (q (w 0xe5c27dc52d10be 0x1cb439b87330b1e 0x1926285822c8a6b 0x14d2349c58f0e6d) (w 0xac423f824509ca 0xdba122c0e10832 0x58c02982cf0d26 0x11fc190826f0522))))) (q (q (q (q (w 0x38437682450832 0xfc20c82b1095a 0x14d407086ed048a 0x91631d85c281c3) (w 0xb3e1dd83c30901 0x17c443080bf1141 0xeee219864f0c12 0xc341e1c0bf118d)) (q (w 0x120c0708724895b 0x8b407d886a81c3 0x18ec2f144e58242 0x163c29685388a6b) (w 0x58c08d844e8b87 0x8a418d84da8237 0x136e3f881f70ace 0x178e05e82f7118d))) (q (q (w 0x1ae2349c40b11c1 0x52a3efc30d05ee 0x741ec814b8052 0x44407d847d045a) (w 0x9c403181f510e6 0x212c17182e506aa 0xa1418d8565068a 0x138242ac2b111a6)) (q (w 0x23661be885f8a42 0x614269841b0eae 0x18fc30f82f7118a 0x1ce4269c4330c96) (w 0x1064070845f10aa 0x8b230fc75d0cda 0x1fb414b414b8296 0x13940a581b68fdb)))) (q (q (q (w 0x5dc1ec88d3089e 0xf941f182291102 0x52e08d832108fa 0xb2c0a580af0fd9) (w 0x22040c2811b06ca 0x11f41f1845f0522 0xc84197828506aa 0x1fb208dc26f0832)) (q (w 0x194c0c2814b817a 0xf8c08d826f1102 0xa14197835508fa 0x46e190845f0832) (w 0x8b4111845310e5 0x231405781850242 0x18c3a582f7118e 0x117c19d833702c6))) (q (q (w 0xc8420c82b111a6 0x139605e88c6889f 0x178e3a585e30d5d 0x14f242ac36b0b1e) (w 0x160c3e183d907c6 0x178c042858f0a5e 0x117c42a816302ba 0x113c20c82b111a6)) (q (w 0x38430f811b0642 0xac629684ee8237 0x10c02286910d16 0x113c137811a889f) (w 0x644354411b8c3e 0x1a4c46b461f8d2a 0x19b43ae86938b1a 0x3843a7874d0fe2)))))) (q (q (q (q (q (w 0x2f434e47c38236 0x136c39c88559142 0x1d343f8851b0cda 0x12c42f648c58e9e) (w 0x117c26d88c50e72 0x1d343f8851b0cda 0x16342c144b18e9e 0x140c283875d09b7)) (q (w 0x17c41498185044e 0x1ce4219864f0c12 0x12c4176831b023e 0x1d343f8845f0a36) (w 0x89e3e1811b0e9e 0x12c62b381f705c5 0xc6c2584507850a 0x235c3ae47c3850a))) (q (q (w 0x19b43a780e1118b 0x2152113c22704e2 0x10cc32786090be2 0x89c3e1873908be) (w 0x46c3a7874d0fe2 0x164c1b7422781c2 0x140c11448558596 0x146c031840b0a7a)) (q (w 0x19a439d83370b26 0xcbc19081050e7a 0x187c29082248cd3 0xa4c0f480bd030a) (w 0x17cc2f882d71142 0x191432786510c12 0xc9c22f843305ee 0x19a40b3832110aa)))) (q (q (q (w 0x10cc2c987be8867 0x17c639e88ca8867 0xa1402080430575 0x10ca15dc5f1010a) (w 0x38408d822704de 0x89e3ff85708237 0x46c22f84ad0d75 0xcbc1dd874a8867)) (q (w 0xaf22f8c45f0676 0x10c162461f8a9e 0x12b436646698082 0x19a43ed836b0b22) (w 0xf8c1f2822903e6 0xc4c14283550902 0x1064167847f08be 0xf0c35c42cf8be2))) (q (q (w 0x117c16787df0776 0xeee2a78584859f 0xafa167c26f059d 0xb3c21943c381b6) (w 0x1c1a08dc0e10236 0xbb446342cf8676 0xf7c26f43e588be 0x152c2a1887308fa)) (q (w 0xa1443a82e706aa 0x6140c886ef0e02 0x1b3c463814b05ee 0xdac16581670222) (w 0x1be437a841906ce 0xb3c34b80bd07ca 0xf8c270443388be 0x61420c847d07be))))) (q (q (q (q (w 0x1a5c0a581910e02 0x3dc132447f88be 0xd5423f87f1114e 0x231c17b86ef050a) (w 0xf9437c865f0dea 0x117c1678697017a 0x57415d447f8866 0xb2c139826106d2)) (q (w 0x231c23f82f70d9e 0x1a5c05e83e50866 0xf9622f82cf0df2 0xf961f2858f0e0d) (w 0x2fc186845f1171 0x46c37883e50d66 0x88a05fc48301c2 0x38618d812705ba))) (q (q (w 0x12da08dc405096d 0xdf420d43e5880e 0x11fe2b382e28867 0xc6c09388390445) (w 0xb8c07f88c88903 0x864241c82b05ce 0x7d4171421980ce 0x9c412f80848be3)) (q (w 0x84403384828e77 0xb92108c31b00d2 0xf2c41580fb0ad2 0x7d40fb8067003a) (w 0xc6c1128881045a 0x9c1ed809c8907 0x3ec27f80d10796 0x4ac093822301fe)))) (q (q (q (w 0x862240c31b0902 0x1cea10cc31b00d2 0x1f7e09387bf81ee 0x97e3aa825f0f81) (w 0x123420284470969 0x134e23284d28fe3 0x122c2bf83950795 0xd44349858d0212)) (q (w 0x235c03f807d0816 0xbc07d80d0872b 0x384349c12b024e 0xc6c04280e180c6) (w 0x1d721a0c3410686 0x1ce42698755072a 0x2fc20c82910682 0x1c94336874f0e9a))) (q (q (w 0xc3423688c68683 0x1202415c0bd072b 0xb82240c4830432 0x1a410a83cb01fe) (w 0xc6c3e184810d26 0x36415f4693850a 0x21ac16985491073 0x13840d184c109ae)) (q (w 0x142c1be84cf0eae 0x192c310856f110a 0x18fc31687530eb2 0xbdc45085ed0bde) (w 0x1aec1a086930e72 0x2fc20c82911056 0x1c94336874f0e9a 0x1d720d1c69d017a)))))))) (q (q (q (q (q (q (q (w 0x23121a0c725068a 0x1ce4269875502ca 0x1c94336874f0682 0x1a7441586bb0346) (w 0xd4049884a8683 0x42c1e5801d07c2 0x159417280ff01f6 0x86411181f50eba)) (q (w 0x1d340a581850906 0xa140d1866d0e9e 0x1aec1a087c30636 0x52e392869d1056) (w 0x43410cc5230451 0x7cc2b482e10796 0x1d540b287c11096 0xc6c3e1814b08ca))) (q (q (w 0x19b43a7874d050a 0x20ac35d81a30e4a 0x13aa086c3410d3a 0x714299858b0a96) (w 0x1d743a98759091a 0x1ce426987550f82 0x20ac35d8341021a 0x1a74392866d0e9e)) (q (w 0xd3439d410d8346 0x1c94336874f0eba 0x8443ef414b821a 0x1d3c336814b021a) (w 0x52e05f831b0e9a 0x96c11b82d30579 0x4aa0d1c285010a 0x86c43581270146)))) (q (q (q (w 0x133c3ab84e1043a 0x15bc20f850b06fa 0x18fc316864b0c42 0x2f414a85ed0bde) (w 0x19b43a680bf0d3a 0x52c39c82f7021a 0x1aec415869c8297 0x204a0a5c14b0423)) (q (w 0x75c169421b8132 0x68c09c8811058a 0x68e10d8099050a 0x68c39c84d304bd) (w 0x1c94336874f0522 0x436108814b021a 0x17ca0a5c4650fd9 0x6140a541a38ca2))) (q (q (w 0xc84070833083af 0x120405e81d681c3 0xa44393869b0e5e 0x106414880e10832) (w 0x119417b88b883af 0x1cbc3918211817a 0x43405f81d70d36 0x3842c9836a83af)) (q (w 0xc8405f84190522 0x22070c1d7021a 0x3b4093421d8b32 0xc9c41782d900c6) (w 0x1644328836b0be6 0xbdc45087370bd2 0x38434d8723017a 0x43419080bf03ae))))) (q (q (q (q (w 0x15943bb40e18e52 0x34409580631096 0x1a4c14280190022 0x2fc20c8291065e) (w 0x346070810d0642 0xdaa0ebc84f0bc5 0xc840eb833b0b1e 0x75e06880e1021a)) (q (w 0x49c09584591139 0xce419b80630212 0x75c190859306d6 0x38408680bf01a2) (w 0x75e2b2858a81a3 0x162c3c3854b09d1 0xfcc1f8878f0676 0x43407080d107ea))) (q (q (w 0x38623684ac81a3 0x13a2086c24500f1 0x3444304245872e 0x123425c40d181c2) (w 0x163c1b640e18b22 0x904461425f8676 0xce61bb839885c3 0x13321a0c3f30931)) (q (w 0xdec078439986f6 0x105e1bc841681e3 0x71a22cc3f30935 0x10c0e441c78086) (w 0x38e02080e28393 0x37a06ec04101b9 0xfc02a40df8082 0x12062ae87f680ab)))) (q (q (q (w 0x8ea241c5591031 0xd140eb423b87ea 0x12662ad87d883af 0x13206ac03b01a9) (w 0xfac243404d8072 0xdfe1b9837e890f 0x6e21fcc3e907f1 0xfb4293403d807a)) (q (w 0xfb614288408373 0x235224dc6db11b5 0x11d444d44ad865e 0x134e01c85b2899b) (w 0x2162254c4470951 0xc6c42845278ad2 0x16ce142884a8b33 0x8822f1c59110cd))) (q (q (w 0xbe402d422187de 0xfbe2cf800880b7 0x1e2004c5a30011 0x16f403c459f8b82) (w 0x5ce2ec817280f3 0x112a1dcc6170771 0x18cc27c444b8c46 0x18b422544f98ca2)) (q (w 0x5ce31f81728897 0x1e22d1c6090bc1 0x190c2dc40798c82 0x876321821c8b73) (w 0x18ba2dec63d0b8d 0x18ec1f745c18c7a 0x26313800887df 0x16ea1dcc6270771)))))) (q (q (q (q (q (w 0x17f42ed45bb8bfa 0x17662fe85dc8b8f 0x17ea2edc5fd0bcd 0xdec00e45dd8bfa) (w 0xdd61ba801c86f7 0x721dec3bd0039 0xdc400e437986f2 0xdde1bb801c86e3)) (q (w 0x721e2c3c50039 0x1d7c00e45e18cde 0x17b637a801c8bcf 0x722f9c6d90039) (w 0x1db400e45fb8eee 0x182635e801c8bfb 0x7230bc7710039 0x1c3c00e46218ece))) (q (q (w 0x189e3a6801c8c47 0x72316c7270039 0x1dac00e462f8d3e 0x6600c83ca803b) (w 0xf2a008c0110795 0x19cc1e5401b8036 0xce61f883388797 0xdda1b8c67106e1)) (q (w 0xdc2f04377808a 0x179e33a85e68bc3 0x17b21e5c6770795 0x196c2f945ed8cbe) (w 0x17ee34885fa8be7 0x18222fec6870bf9 0x1a2c30b46098cae 0x188633f86208c2f)))) (q (q (q (w 0x188a319c67b0ec5 0x19b431346238cc6 0x18b6333862c8c4f 0x1dca317c6530c5d) (w 0x1a0c00e463b8d1a 0x16ce18d85b2803b 0x148400d8011036d 0x6de11482230a36)) (q (w 0x18ca31ec3750861 0x7dc008863f8032 0xba2320c77b03ea 0x3dc17346438516) (w 0x137a328c331010a 0x9b432844df8ab2 0x27212ec31304ba 0x1594171426d809e))) (q (q (w 0xb9a189c285068a 0x12b21a1c0f70686 0x1eea256c0ff0ad2 0xa2c1e246538ab2) (w 0xd141754657851a 0x130c2ab42eb850a 0x15a422e466d8ab2 0xa3425880188cdf)) (q (w 0x7d423f801a8963 0x19ce2a288308ce3 0xdc61b885e70b39 0x10b22f3c31b0fc5) (w 0x88a33ac5430a9a 0x1b8233bc31b00c6 0x13a233dc7a709e2 0x6c31f46838a62))))) (q (q (q (q (w 0x6c00c88068c7f 0x185612886148d27 0x4ac09380c10205 0xa0c06082aa8d3f) (w 0x1b66062812a8d7b 0x10f42bb855109d1 0x2f414a4577887e 0x6400886268deb)) (q (w 0x44311470f8036 0x832393c01b0032 0x1a4a02cc25300b2 0x5ec2ab42538022) (w 0x1d360d8887a8d27 0x119e05b84670839 0x116606d84590871 0x18b23afc7cb08cd))) (q (q (w 0x1ca400d80110032 0x5640a886c48ec7 0x1c4e38987268ecf 0xd6222cc4590879) (w 0x1d3c38747279016 0x18fe008863e8e1f 0x135a3a7c80b0525 0x642f9476b8706)) (q (w 0x1db636d80110036 0x1dc6127832906b1 0x1dce0a7832b06b5 0x107a3bbc373083d) (w 0x128a1e7c41d079e 0x155a3ddc3e907d6 0x128a3ecc37906f6 0x182c1bf47df890e)))) (q (q (q (w 0xa9c13e82d08fc7 0xb1c15547ed855e 0xe407447f784fa 0x6b43d3480b8076) (w 0x220400d48118dfe 0x55c07548138332 0x31440348198096 0xb1c15448078182)) (q (w 0x1d7c300482b84fa 0x20c620284ba8ebf 0x12ea420c44701c1 0x1dec31f484b87fe) (w 0x213e0ac835a8c7f 0x6c00880190c75 0xe5c3d1478b8f16 0x1ed426087b91176))) (q (q (w 0x1622428c4f10f62 0x2156246810911ae 0x216619d82c706d1 0x1b9a433c4470971) (w 0x1bcc308485190a2 0x1362379c6f70cba 0x210439744d98982 0x106a37bc72d0e6e)) (q (w 0xa0c316437386e6 0xfa41f5849e9083 0x304062801c87d3 0xc74359449f8d8a) (w 0xcec15f486b863e 0x1e9c2c687b290e7 0x1fb4422849e90eb 0x1bfa408c55b1022))))))) (q (q (q (q (q (q (w 0xd7a43dc6c50646 0x1fb244dc25702ae 0x1c3244ec55b035a 0x162a450c2f505ee) (w 0x70c27548c38a62 0x5641af48c58992 0x219a465c2511193 0x14b442a4867891a)) (q (w 0x14ac2b0858091a7 0x236e202858691ab 0x18ca470c2fd0fd5 0xa9a471c0c50182) (w 0x6b426c48e585a2 0x1bc4474c55b0a42 0xbd417d87570eb2 0x2bc46c841e91d7))) (q (q (w 0xfe246cc1ad113a 0x1194252841b079a 0x163442a48ed82b2 0x1e430d88ed0cf6) (w 0x226c3b887730a5a 0x1ebc3d9879f0e62 0x1e043c186870d0a 0x213431588d90eae)) (q (w 0x193c325864d0c0e 0x21d23c0c4f111d6 0x1eda408c58d1022 0x204443a885591d2) (w 0x14b429b48118402 0x19ec477c40511b3 0x30430b48f18f5e 0x131401888f38d92)))) (q (q (q (w 0x227424c885f0982 0x23c43d9489d835a 0x11942858811113a 0x1e0447085710ade) (w 0x23323c0c4f111d6 0x1e743d48811872e 0x152478c58d113b 0x123c34f838b011a)) (q (w 0x46c43283a5075a 0x1e942028447072e 0x21d447885950f6e 0x236236846510c2) (w 0x19ec08dc25110ed 0x23d627887570e02 0x564476880b112d 0x22ea44bc89b0ee6))) (q (q (w 0x20443a948ed872e 0x23e644b875911ef 0x163447a88f107d2 0x213432785b10c0e) (w 0x15bc325864d0c56 0x226c3b9859c91f7 0x1a3c3ae878d03da 0xb6411988fb0e0e)) (q (w 0x218409280ed05b6 0x2bc05b80b30176 0x21340468373102a 0x193c32581a30c0e) (w 0x13c4475856f0c8a 0x1a3e47888748b3b 0x225c0f6866b0b4d 0x18d427b82330a2e))))) (q (q (q (q (w 0x183430582db05b2 0xf44092837f01da 0x218405780b30176 0xfa423388a30836) (w 0x16c4426862b06e6 0x192c32681a30c0e 0x11942b886450c9e 0x2144278808c86e7)) (q (w 0x130421984d6811b 0x15c432587b7109a 0x1a3c43a855b011a 0x23ac2ce850b06e6) (w 0x236428878109e2 0x1ecc3cf88d30e61 0x1e0c34387af0cf6 0x1bf446986ec87a3))) (q (q (w 0x197c37c86ff0e06 0x13de1cb879c8867 0x184402b81ef0411 0x1d943be867d0d3e) (w 0x158c27b848d0922 0x14b445d85830b12 0x219c3d042098982 0xc9c10487a90a2f)) (q (w 0x1dc421982510c2a 0x101422384be8413 0x8222cec7ad0f4a 0x1d4a104c89b0ee6) (w 0x1674104875510ce 0x181c2d1886107a2 0x13c4475856f0c9e 0x102c11b827a8413)))) (q (q (q (w 0x14b427585370a72 0x227428b827b8982 0x82428583d10b3a 0x11b4232846308d6) (w 0x23e447a420989e2 0x13c424e837307d2 0x18ac32785b10c0e 0xb6416d82330c9a)) (q (w 0x2dc430812501da 0x192c426841d015e 0xdce2b886450346 0x92412888db0eb1) (w 0x152c41d87a08c1b 0x83428584d704f6 0x22743f681850c1a 0xdcc1e884330ab6))) (q (q (w 0x106c1be864f0b46 0xb64193812b00ae 0x2dc430812501da 0x192c426841d015e) (w 0x23ac2b886450346 0x225c2ce405789e2 0x8cc02b875d0f1a 0x49407682db05b2)) (q (w 0x107405780b710c2 0x181c2d8884d0c56 0x193c325864d0346 0x23410485710c8a) (w 0x214427888eb0f02 0x1abc41188ba80af 0x23635486ab0982 0x1fda02bc4f100ae)))))) (q (q (q (q (q (w 0x163c3d940ed815e 0x1c1a104c58f10aa 0x3b4451420d85f6 0x15c4325884d0e6e) (w 0x11943d9855b041a 0x164c10487ad01db 0x7fa104c4f10b1e 0x89426284c3047e)) (q (w 0x1cc40d684990a42 0x9bc1b5836f058e 0x1cb4408873283ff 0x3b442c8731041b) (w 0x167442c86f681db 0x13c410481ff01da 0x1e4202bc85100ae 0x13043cd88bb072e))) (q (q (w 0x7fe3ca80ed8f2e 0x225a02bc4f100ae 0x193c2d886070ee2 0x18ac1f4864b109a) (w 0x82623285710c9a 0x1d5c3ac88f70eb9 0x119c430831f0412 0x11942b8864b109a)) (q (w 0x21d41e8420985da 0x9be2788209044b 0x20c41ba848b0031 0x1a2c3c3838b0706) (w 0x130426284c30f52 0xdae0d6849910be 0x122c00c801106ed 0x147c28c83f11062)))) (q (q (q (w 0x14b413d88bb118a 0x83444e85170982 0x13c4347836b041b 0xdd41c1801884f7) (w 0x21941d285290056 0xe5c0e184e9075a 0x1304202844710f2 0x1cdc348878f0f4a)) (q (w 0x16742ca802b8f6e 0x15c104826f04f6 0x2382104c85109e2 0x9be05b846d0ffe) (w 0x82418f827b90c2 0x23202bc05710a2 0x15c046420989e2 0x15e27881ff09e2))) (q (q (w 0x1484046c8ef0a2d 0x836478889d041a 0x8341b5c02b0f59 0x1c844768716841b) (w 0x84438d871d0982 0xdbc106822486df 0x19fc2f1420d89e2 0x20c443383f30f42)) (q (w 0xdac44e858f080a 0x13c41b78225041a 0x214402b81ff0412 0xe5c3a0405789e2) (w 0x1d1c3a584c11176 0x15e27880570e8a 0xaba0ffc4650fa5 0x207a104c3230182))))) (q (q (q (q (w 0x18b2106c0d9082a 0xdbe35b8225818a 0xdce36480c511e5 0xf4635a83210dd5) (w 0x217a1f4c4c50931 0x1f5c14943f3835a 0x1fec2ba44338ade 0x165624685ea8a2f)) (q (w 0x1676237848b0971 0xa5a2f1c405075d 0xc5c154460d905a 0x207231ac19f04fe) (w 0x5f40fe465f84ee 0xa3407d82e48cd7 0x17c614585f08d0f 0x1832347c6870c76))) (q (q (w 0x2212010c0210046 0x1f143e58297004a 0x2e401080eb0b9a 0x9611e866a8043) (w 0x1c2a14bc1591165 0x174a306c30305ea 0x155a2e9c2810592 0x1034214466b898e)) (q (w 0x51c05080dc8def 0xd6237cc43d0872 0xeec15f4771860e 0x191e32385708777) (w 0xeee09c813d0775 0x1e06057845f0859 0x56e12b815b06bd 0x15bc1ea84610c25)))) (q (q (q (w 0x2ec10e47d38ae2 0x3243fe47d78166 0x1ff623284a08ff7 0xe5c2bb47ff82b2) (w 0x3740a285848aef 0x10e421f854d082a 0x1e042b84815891a 0x1f2c4514781852a)) (q (w 0x208e287856e903b 0x160a07cc0f908b9 0x52629685810292 0x1602416c559108d) (w 0x8ea418c48d0b1a 0xcec1b483670776 0x161c0a4885c8477 0x21460ae8084908f))) (q (q (w 0x13ba42ac26b1101 0x1b5442cc3970382 0x914260874509e2 0x1d04391874b0a5a) (w 0x131c27547458e8e 0x131c122485d8a52 0x58c428485f8a52 0x6440c9825890a3)) (q (w 0x22c09a859e912f 0x128611884a50942 0xa522cac3970b29 0x160a2cfc6010f8a) (w 0x231a459c533067a 0x2d6234830d016a 0x1f92286c50d0add 0x1f62469c55d0646))))))))) (q (q (q (q (q (q (q (q (w 0x6400883cb051e 0x6400880cc851f 0xa3e00d828e91b7 0x188424680dd0881) (w 0x6400d837906ee 0x6742e548e18796 0x90c0c145cb8ab6 0xe5c2774243847e)) (q (w 0x4de09b886c91d7 0x210a436c7c50525 0xa24448484384fe 0xc34180875a9123) (w 0xc3623486468603 0x78e0ef809503c5 0x1612478c4650ae1 0x37a479c48b0ac6))) (q (q (w 0x14c0f348f5827e 0x23e60a9864691ef 0x79247dc2830c4d 0xdd247ec03f0086) (w 0x23fe21684290186 0xd92480c3970755 0x1fda481c31510a2 0x3043634905863e)) (q (w 0xb842c549078bfa 0x203e140880e9213 0x242e0cb81a50bf5 0x194409f88a703f9) (w 0x240c1338273010a 0xafc15e81bf0376 0xc56142832f062a 0xaf40f28053066d)))) (q (q (q (w 0x29447a465191fa 0x23d60e082c0914f 0xaf2441c2871105 0xab247ec1bf0696) (w 0xb02481c2830182 0xde2486c0410086 0xab2487c197034a 0x1556208890f0aaa)) (q (w 0x37a487c47108b9 0x105c2ab49118512 0x15941a285829227 0x1b1c0628906922b) (w 0xb040a282bc922f 0x1f4e28687d29233 0x246e18d80fb0251 0x247620a80d90881))) (q (q (w 0x247e26481bd09d5 0x10b401880a106f5 0xf0c04249218852 0x24962a98923866e) (w 0x17542a981c10ca1 0x98449246518382 0xe5c32884ed04e6 0xa1415e42618382)) (q (w 0x4440804651865e 0x85c172809d07ce 0xcc0148213041e 0x1392030c061001a) (w 0x17ea080c4650606 0x4463c7801b0032 0x84e23784750035 0x1521f3c0ef01cd))))) (q (q (q (q (w 0x7dc1744097812e 0x24960be81c889cb 0x4463c780110221 0x49403380fb0bf5) (w 0xce2493c31b0256 0x1cf41294339808a 0x1a0e263868284a7 0xf4239ec0c911c5)) (q (w 0x147c3b543d190d6 0x1dae260876a90d7 0x2152104c2830411 0xd341dd48558a46) (w 0xbf617e88b68777 0x1a3a338c28b0ce1 0x5c2e9468f8636 0xc5616583148ba7))) (q (q (w 0x2482471c55d11fd 0xb2c13048ff8aa2 0xdc62f0837084c3 0x12822f0c3231025) (w 0xfd427744a18f76 0x158c12943f587e2 0x174a129c5650ac2 0x151447f45d3802a)) (q (w 0x19be07f866e9027 0x23fe291851b0f15 0xa2c2648195117d 0x205c45981c6917f) (w 0x13bc274854b0992 0xf1c1e2856a838f 0x8fc1a8456b8fb2 0x60e48c82bd0306)))) (q (q (q (w 0x18211fc30310d9 0x644149486d8806 0x190443686329167 0xb8c07f85e703ea) (w 0x19a417285b30d0e 0x1cac14285650636 0x1844096832b0e7e 0x144423484610d82)) (q (w 0x14342b785710a16 0x1bec45987c70c96 0x226c124824f04a2 0x19e411f86011192) (w 0xc9c3b0877b0ef2 0x4b63cd81910606 0x352127c5231101 0x1cc2288c10d0b92))) (q (q (w 0x11fa2e4c6d309e2 0x3fc172447f89fe 0x11cc3b144ff8ad2 0x159c321464188f6) (w 0x19e628c84de8c87 0x1d86057845f118d 0x8b23bcc2811081 0x7ec321477b80ce)) (q (w 0x14fc1ed85389083 0x1076059841c8a73 0x3fc2b486571051 0x9fc15546578636) (w 0x21b61e088d09053 0x22061c480c7085d 0x234a459c5250035 0x148c0db48d18332)))))) (q (q (q (q (q (w 0x50404241b78452 0x6c26586430486 0x654460867700d2 0x3c32b831b0516) (w 0x1422490c1f5002a 0xd4c1218247043e 0x190c2b381410b66 0x6c198883f0996)) (q (w 0xc6c145806900c6 0x7d400a800f0cae 0x90e28e88b2843f 0x49c321847b0035) (w 0x5400786570636 0x24840db424783ea 0x3c32b873b0663 0xba40a0821f002a))) (q (q (w 0xa2c0fa831b05c6 0xc0c3a7835886a7 0x8aa265c7350e12 0xcc2121c19b0486) (w 0x87c14588d10436 0x54007865703ea 0xb7c1a943318636 0x234410f8331048e)) (q (w 0x9a441a42478516 0x6da16fc0151182 0x3dc16f828b11a2 0x19c403481f505ce) (w 0x540078657048e 0xb9c07b873b0636 0x7d400a831b048e 0xa2e0de88be848f)))) (q (q (q (w 0xc6c034821f0ce1 0x87e00a800f0cae 0xb9a16fc3030e49 0xd0c39a43318f7e) (w 0x7d410f82290e76 0x195c47f831b002a 0x152284c015001e 0x6640db4055812a)) (q (w 0x974145821f0446 0x54007865703ea 0x13c43ca42238636 0x1c9c14d46718dba) (w 0x2fc3a8429b8606 0x48409380af0536 0x8ac193821b030a 0x6c07b852305ce))) (q (q (w 0x6dc2b382490e76 0x3c32b831b06a6 0x91c10f81f5002a 0x88c14582910a12) (w 0x195c28d801a836f 0x8a2111c015001e 0x190c07b82230e76 0x195c0fa821f0036)) (q (w 0x88e18d8015001e 0x6140cc84cb0eb1 0x8aa123c249064e 0x87c123822b8a46) (w 0x91e111831b03ea 0xc6c0fa821f0431 0x91c198429b8446 0x7d418d80150536))))) (q (q (q (q (w 0xa6e39d8218848f 0x87c123825d0431 0x88c18d801503ea 0x8641a1829a8433) (w 0x540fa821f0446 0x66411542198636 0x1c6c27886d08457 0x7d410f82430456)) (q (w 0xc6c00a800f0cae 0x8640db828b0446 0x86616482a8836f 0x1e1a10fc3f50f0d) (w 0x88e1f8878f119a 0x1b6c3c381c10e51 0x724162421f843e 0x88c27887828457))) (q (q (w 0x34c220421f843e 0x3242ae89048447 0x91e0d0877a8487 0x22ba12ec14d0975) (w 0x227a14dc55b035a 0x10441bc43318aba 0x1f921a1c19d0362 0x156c44943f18aba)) (q (w 0x7c60f882da87eb 0x1164020844d1025 0xe5c222881f0bd6 0x1e2a16dc4c90aa2) (w 0x132e365847b08e6 0x1c12284c74f06bd 0x171406a46438a42 0x19ba079c09f01e6)))) (q (q (q (w 0x194a2e2c4710826 0x115c2ab4657888a 0x10a4018842c8cdf 0x1b6e1cb88628063) (w 0x2232393c0270855 0xf2c3ec4729817a 0x87c1aa80190022 0x1b2c18186ba86ab)) (q (w 0xe4427043018602 0x31c1c7842a8723 0xe3e17f883c818f 0x48409584530205) (w 0x1c1c18587b88e9f 0xb7e16f87348ef7 0xe1602883851201 0x1d621c8c5250721))) (q (q (w 0x1f023c1c7b50606 0x87c0424787843e 0x16ce10f85b2810b 0x1f6a09dc21f0275) (w 0x87c2cc478f843e 0x99610f82648b33 0xaea39dc21f0e75 0x87c41742bb843e)) (q (w 0x1f0610f883e8f7f 0x86a3edc21f11ad 0x87c19b421b843e 0x6e10f801a866f) (w 0x62258c21f0961 0x87c0084019843e 0x178610f85e08023 0x214232fc21f0cbd))))))) (q (q (q (q (q (q (w 0x87c42347e5843e 0x20d610f8922905f 0xa3a18ac21f0629 0x87c470428f843e) (w 0x20fe10f88da907b 0x84a09bc21f026d 0x87c1a94213843e 0x98610f826086a7)) (q (w 0x195a0dbc21f036d 0x211e23b821f881a 0x214637381010db9 0x1e063e287cd0f01) (w 0x134a3e2c5610f15 0x13aa431c1330462 0xe0c270488d8a5a 0x224e13485b28707))) (q (q (w 0x34c2e680af01cd 0x8fc30047818f02 0x1e54096819106b6 0xd141aa412d8dba) (w 0x119445c423f850a 0x1ee43cd8355817a 0x1d6c1aa8750913f 0x8ee11d881686ab)) (q (w 0xc0c08081590259 0x22ce2978084825b 0x1f6c2c28583092e 0x104022843c892f) (w 0x22fe27887b2887b 0x17ac22c844d0ca6 0x1edc1cb8737081a 0x4043dc44598f4a)))) (q (q (q (w 0x1eb422c86538f36 0x111432944598eba 0x1d743d684590f4a 0xae01587b288b3) (w 0x1ba422c88c189e2 0x235e15c84ee88b3 0x20b40c2850b0865 0x8fa219c4c10906)) (q (w 0x147420686570666 0x1e8c3a4819b0a4a 0xc0c17782ff05be 0x20b4241855905da) (w 0x944321419b8982 0x6140cd84330a12 0x66e2608483105a 0x8fe32b8761085d))) (q (q (w 0x1e0c3d0840d088a 0x15641c3819b0f6a 0x142614285568337 0xbbc16f87490666) (w 0x73c14943338606 0x181c3f788c9039f 0x66a28ec5710c9e 0x220404b419b82b2)) (q (w 0x11141cb83ab074a 0x190e2068559070e 0x1aea284c5650a11 0x1d643a980b50c86) (w 0x66e22c819b0eb6 0x1d543d483030865 0x1ec20cdc19b0f56 0x1d8618186bb89e2))))) (q (q (q (q (w 0x10b246dc4f10f3d 0x1034222881f0f02 0x1aec28e845f11b6 0x23b446d451d82b2) (w 0x1eba28ec51d0a8a 0x1d8428e478189e2 0x66c33d878108b2 0x147427887568a3b)) (q (w 0x1514440419b8336 0x231410682450be6 0x1ac4296840d088a 0x2d437286df0da6) (w 0x11640cd86e70dc2 0x147640887908337 0x167c3b0c1d306bd 0x23160ac80bd052e))) (q (q (w 0xc0c3c188110f45 0x14743cb48e188b2 0x66c22c88e1118a 0x147409686ba8a3b) (w 0x4b60cd88510336 0x189c07f83910e1d 0xd1434382e50f86 0x1d5c2b281b7050a)) (q (w 0x6140c887390de2 0xbb418082f70616 0x2f43ad83550296 0x4b43a886d70e4a) (w 0x1e9a096c19b08b2 0x64637084f1113a 0x152096c459025a 0x15624185870052)))) (q (q (q (w 0x10ec01380a10199 0x10342468847085e 0xebc1d280550672 0x11242ac8387080a) (w 0x11242ca40558f22 0x1e643da87a30143 0x236a0cdc12d08b2 0x1562c6829100aa)) (q (w 0x181c3f781cf06bd 0x117c0a685710c9e 0x123422384b5097a 0xc0c2c6840500aa) (w 0x15609684590336 0x216c29688d709f5 0x111c39a87b5072e 0x4b42c687a3091a))) (q (q (w 0x111c46f419b88b2 0xe4647787a0839f 0x23228ec7610b59 0x142c28e814d0b1a) (w 0x117c3e3864b0ade 0xc0c463859f0dea 0x116402a80bd0336 0x11d425a4055825a)) (q (w 0x1d64221860e811b 0x1f6a28ec753091a 0x163425a8585080e 0x10e421f854d0082) (w 0x1c943ac8397088e 0x1d6c05f8753091a 0x20ca28ec51d0ea2 0x15428e4595850a)))))) (q (q (q (q (q (w 0x23202ac12d08b2 0x158c3ed876d0816 0x14b441885890ac2 0x1034221843d0b1a) (w 0x1b7c24686d30dca 0x236096845900aa 0x150c28ec52d1061 0x133c28586e3104e)) (q (w 0x192c442856f06fa 0x1bd42f787c70b5e 0x23436e819b0606 0x15436b86e50dbe) (w 0xc4a02ac459025a 0x11ec063408d842e 0x9e42048220818f 0xe5c29681c6825b))) (q (q (w 0x190c45f419b8b1e 0x2d436687a50f6e 0x71e3cd87ad0f72 0x6c10bc0110c2d) (w 0x14b440b44598032 0x1cd43da859f8b1e 0x1bf22d6c1c700aa 0xc2c4168741011a)) (q (w 0x120c39682ed05ee 0x23626086430866 0x195c21e812d092d 0x1614249840d088a) (w 0xdd2096c33b0b1e 0xf2c24bc0190036 0x1e821c9c393071a 0x1540468733025a)))) (q (q (q (w 0x1cba096c5ad038e 0x1ada307c7a90b3e 0x183c05a86c90b3e 0x16b40e38055025a) (w 0x16b62cf872c825b 0x16b4307c19b00a9 0x4b43c081c700aa 0x1ea405a86c8825b)) (q (w 0x1e5c2cf872a8ec3 0x4b60e38055025a 0x71c04686430f45 0x220400d81b2811b) (w 0x20b4222851f0a42 0xa4404687a11036 0x15842a685430a96 0x2360e3812d0ac6))) (q (q (w 0x1e720d9c60f11b5 0x6cc0e3460f8336 0x2360468781011a 0x1e8a0d9c7610f69) (w 0x6cc02a86438336 0x183a3b0c1c7011a 0x6cc3b08861016a 0x2360e38055011a)) (q (w 0x71427187e500ad 0x19a433888790ed6 0x18fc05a833b0d82 0x1e443cb872b0f32) (w 0x15842b1808d0f26 0x4b42a785430aca 0x1ed2046c055038e 0x4b63dc80550c86))))) (q (q (q (q (w 0x15b4088850b0705 0x192c19784ad0f86 0x614426874b0f66 0x228c3bd82f709e2) (w 0x1eb444f814b08ca 0x71e05e84190e6e 0x185a1c1c19b0b59 0xe2c1c1870306a6)) (q (w 0x1d1427083350d0e 0xbb4325856d0a16 0x6140c688b9109a 0x52c23288a30422) (w 0x4b40e380bd0522 0x1ea21a9c055011a 0x71c1a983838c1e 0xd4e02a808d025a))) (q (q (w 0x1d1c37785250ed5 0x52c108818d04a6 0xe0c2b28543017a 0x23409681c706a6) (w 0x66c3cf418d80aa 0x4b40e384f10f02 0x6360c68055011a 0x64008801b0039)) (q (w 0x84605a8860838f 0x4b410883950d89 0x23604680bd031a 0x4400c801b0c41) (w 0x205c4798531025b 0x164439687a10676 0xf6c1eb8826831b 0xe0e1cb881486a7)))) (q (q (q (w 0x13321c5c4470979 0x15340e744ad8886 0xcec0e7c48d1076 0x164439a87b50f46) (w 0x133604680550f72 0x21e420381c50109 0x1a4425f84b9091e 0x111c3d287b70e6e)) (q (w 0xe5c254448f8f4a 0x123a254c7b70f4a 0x2fc1ca86cd02ce 0x164c254879b017a) (w 0x1334046805506ae 0x19b423a828e891f 0x1e3c05380e10b3a 0xcfc19a833d01ba))) (q (q (w 0x15642c8883b0676 0x110c246843b087a 0xa3e1fd84b4814f 0x164441d85ad0f41) (w 0x1cac20680a68953 0x234254848e814f 0x42404244a980aa 0x1cb4333848d0f1e)) (q (w 0x149619d833f067a 0x23424785910952 0x11d43c844a980aa 0xcec053418d831a) (w 0x12a405f818d1076 0x164426683570522 0x29e02a808d091e 0x4b42a1854b10d5)))))))) (q (q (q (q (q (q (q (w 0x123c05385630ac2 0x110c1c986f6831b 0xd4c3c784ba8953 0x1cac31f85330cd2) (w 0x164424685890f2e 0x59c43343538952 0x14b4254c5910d92 0x13341a980bd072a)) (q (w 0x158c2b085430a9e 0x6342468589014e 0x154046848f0b22 0xe4c41f842e86a7) (w 0x167623a84770886 0x16743cb8591039d 0xa440c68353017e 0x1334046805506ae))) (q (q (w 0x158c2b0854d0a86 0x12ea0c6c48f014e 0x12b4200872b017e 0x199c3b180850f1e) (w 0xcec19f833d0e5a 0x15842b1818d0afa 0xd5c2478591014e 0x29e266808d00aa)) (q (w 0x110c147418d917e 0x59c41f848d0b22 0x110c2b080e10cea 0x23cc14888db1076) (w 0x73c46d40e18b22 0x1540c68591014e 0xe542544167811a 0x38446d81670f2e)))) (q (q (q (w 0x23426680a7031a 0x59c3cb41cf80aa 0x29c07081cf017a 0x149402a808d031a) (w 0x154046818d0b22 0x641bb85ea81c3 0x11d422182130022 0x59c296879682cf)) (q (w 0x123441d85890ac2 0x2fc2c888f311b6 0x14c42c041cf86ae 0x123423781670ac2) (w 0xcec39687330e56 0x164407080bf039e 0x23426680a7031a 0x1b92046c05506ae))) (q (q (w 0x154053c6df0336 0x175202ac08d0dd2 0x1edc39b81c105b6 0x1eb432987a500aa) (w 0x1edc3d282610eba 0x23602a86910e6e 0x354079800703e1 0x1b4044832d01ca)) (q (w 0x17642ed85dd04b2 0x144c23085bd0c32 0x1f4c286823107aa 0xd6c2b78571116e) (w 0x21f4301864b1192 0x17a42f787c70346 0x56402a81cb052a 0x6fc04240078606))))) (q (q (q (q (w 0x2b404382c501ea 0xe241ba825901b2 0x10ac0b885db0a92 0x11842cd8619085a) (w 0x8c41ea851308be 0x15c43e9850d064e 0x192c464835b0ade 0x10340ac81cb0c06)) (q (w 0x14ac2c540bf888a 0xa1416240e18ac2 0x14b442c40e5868a 0x15404687a301e7) (w 0x10c20b3c7b50e6a 0x4b20c6c42d073a 0x6340cdc47308f6 0x13bc27585450aa2))) (q (q (w 0x1c29680af10ba 0x2d436184330f3e 0x1df43b2879d0382 0xc0c04680550e5a) (w 0xe1400841cf82ce 0x15e42a984c90fb2 0x10e427686830926 0x8341cb88eb087a)) (q (w 0x70420684450db6 0x234147c05503e3 0x19043394295839e 0x217c1cb82450df2) (w 0x1adc16dc40d088a 0x14b414a872f016a 0x73e0b3808d039e 0x10342228387047d)))) (q (q (q (w 0x22c3ef423f8ab2 0x128444b846100da 0x181c315835b0462 0x1794312864f0c9a) (w 0xfbc2cd856f10ee 0xa4c0c584d10012 0x2e405880bf0f8e 0x10f43d78007015e)) (q (w 0xc0c02a8445047e 0x1e143b786890e66 0x1e0ac87a1081a 0x6ca004c5610cd9) (w 0x59c0e787a9000e 0x1d4c0f88724800f 0x23402a80070eb2 0xaf42a785ac800f))) (q (q (w 0x1cb40e0833b0596 0x2c6003808d00aa 0xb2c15e854f0b3d 0x1c05cc1c10676) (w 0x2fe39a8055011a 0xcd414586870c59 0xc2c39186ed0aca 0xb6a0b3c2ed05ee)) (q (w 0x2d414786b70a5a 0x2c6058808d017e 0x2c405ac0b90e5d 0x2c6003808d00aa) (w 0xb2c18a80430ca1 0x1d1c17b823e817f 0x1e843da81b3017e 0x2c402a80070e66)))))) (q (q (q (q (q (w 0x1f7428988568317 0x9d41b383210e06 0x2fc3a382f70b1e 0x62c3d787b50366) (w 0x2c4399833b0596 0x1e0468055000e 0x2c63a883030f31 0x9a40d0804f03c1)) (q (w 0xbfc3a485b30d1e 0x19220c5c10105de 0x16cc2b6826900c6 0x213439c86f10c96) (w 0x228c450830b030a 0x62c3ad814b08ca 0xc0417680550522 0x1c05880bd05be))) (q (q (w 0x1a3408086268317 0x73e009800b002a 0x40411fc2ef0e91 0x1d6c45087388203) (w 0x62c1a281010517 0xb7c0e080b1039e 0x1c04680550522 0x1594199828a8203)) (q (w 0xa442a585430a9a 0x62c08087828317 0x4d44374101811a 0xd6c0448862839f) (w 0x1ca41af80210f76 0x1540e58159052e 0x1f1c301862b10fa 0x1cac010c6f50bde)))) (q (q (q (w 0xa2e08080070e4a 0x1e44147c52d11d5 0x1540e083550042 0xa2c0808007011a) (w 0x1e5c01087588517 0x8600381010516 0x1ea43ce80f30e5d 0x8604680550042)) (q (w 0x9843d182f70e81 0xb2c32882c30082 0x139a079c1c10676 0x1bb4033864b04ce) (w 0xc2c0b38185109a 0x8440a584651146 0x3cc39580bd0e6a 0x1c046805505da))) (q (q (w 0x2e402a40f38042 0x1cd205cc021011a 0x1cac05e88b908ca 0x2d400380f30172) (w 0x236010808d00aa 0x2d6009800b0c2d 0x6cc17b80bf0e8d 0x11943da40b98f6a)) (q (w 0x1ea405e80b91172 0x8404687970e66 0x1e8a003c055000e 0x1e2a010c7530606) (w 0x9a407f809d0802 0x16cc1728067009e 0xbbc3a482850d1e 0xe3c18082ed0eb6))))) (q (q (q (q (w 0x3444498738811b 0x1e1c04688a10606 0xa442c585310a66 0xe3c0f880b1091a) (w 0x8fc3ad408d8602 0x228418187388163 0x232058c2910162 0x2c41a282850cd2)) (q (w 0x15445a818b0042 0x20ea010c2df000e 0x843c1408d868a 0x44423a88128043) (w 0x13b443284c70992 0x110c348839710a6 0x1e9402a81c1000e 0x133c43c87b28173))) (q (q (w 0x16bc32588850ade 0x1e6c37a85ef0f8e 0x843dc87a50172 0x21205cc0550382) (w 0x10140a485a904c6 0x2374275854b0b1a 0x1540e080070a5a 0x28439640b98172)) (q (w 0x28605c8737000e 0x1a0c1d283fb0ec5 0xdf4223839710ca 0x1bd42f785af110a) (w 0x1cdc050872d0e56 0x28601080070172 0x13842f181d90a81 0x10842b9837d0a16)))) (q (q (q (w 0x111c20284b508be 0x20fc26181a88173 0x10bc23a846f019a 0x3641c388470cae) (w 0x110c20685590876 0x192c2c680b8817f 0x1bd42f787c70b5e 0x1ed405f8797017a)) (q (w 0x123401080550522 0x1ccc00387b70f42 0x11bc11040b98142 0x1634202865f096a) (w 0x103421e843b01b6 0x1e8424680550886 0x28439980070f6e 0x1ed4267856e817b))) (q (q (w 0x1f1c2d7864b110a 0x2f43cb86f50bde 0x8405080b90f5e 0xb2c30f85848043) (w 0x2442050c1c10676 0x28416182bd0922 0x2e60e0833b0596 0x97a05ec4470705)) (q (w 0x23f441a878f04e6 0x1edc13087a4817f 0x154066c6910e6e 0x2e439640d18042) (w 0x28405e40b98b22 0x164402a80b9091a 0x286010800701a2 0x220c2a780b5017d))))))) (q (q (q (q (q (q (w 0x123419d82cb0b0a 0x164405087a10e66 0x154003802101a2 0x2143ed83c2800f) (w 0x1560e184ec8043 0x1ef2050c5630725 0x4441e40b58cbe 0x2f629880108173)) (q (w 0x48a05fc0190c5d 0xf7c23e40918122 0x3ce2b2868681a3 0x1aba080c4090b0d) (w 0x1a944768123800e 0x1aa20a5c0070982 0x52e003814b09e2 0xe420b3c0f70109))) (q (q (w 0x158c00d418b8a16 0x1c35241b38ac2 0x4400d80be83b3 0x7c6032812a817f) (w 0x52e0a580070d29 0x7040ec828f0245 0x48e003869b0296 0x1e09180070d55)) (q (w 0x48e01480330751 0x60a02ac4c900a9 0x70413e84c9032e 0x2c438f414b8592) (w 0xc1c37540b18c1a 0x1ee20ecc2ff0e3e 0x9441af42118612 0x554184830c8443)))) (q (q (q (w 0x9860198430847f 0xb14171823d0391 0x1d3c0a0812084c7 0xb140be82e284e7) (w 0xa3e11e89248517 0x1484116c73b0459 0xa561bc863c8527 0xa5e0cb81a50c65)) (q (w 0xb0e0cb81a50c4d 0xb2e0cb81a50039 0x96c16dc2690109 0x1f620cac19503ba) (w 0xc14110425b82ea 0xb7e22d84168443 0x1cd2177c4090759 0xbfe37682f7860e))) (q (q (w 0xc0e0d8819d0be5 0xc2e37e83070f45 0x48401a845301a1 0x1c12068c0670256) (w 0x1d22186c6ef05ea 0xbc618682f1060e 0x185a186c2510ee1 0xaba18ac19d0362)) (q (w 0x139400c43218356 0xd6a146c28d01f6 0x12920aac1550612 0x67c15343338116) (w 0xd4e2ae8554866b 0xe1c2418343085d 0x8742da804c8687 0x12602480ea809b))))) (q (q (q (q (w 0xd6a10ec4030a75 0x9fc17143558c0a 0xe1611a853a8707 0xe3e13e82c90555) (w 0x17ca012c5050049 0x1b3c0db80c1018a 0x127c15543918d62 0xe5613e82c9101e)) (q (w 0x18ea1eac3e706b9 0x36421d43e7818a 0x6bc14943ef882a 0x12605d8048835f) (w 0x126406280c106f5 0x1262149c1b70536 0x241a1bdc3f50aa6 0x10563638701036e))) (q (q (w 0x3a4210c03b0a21 0x6dc104836e8857 0xe4416486ed0d6e 0x1b9a219c27f055e) (w 0x1b2a229c7350592 0x67442243e787ce 0x11860ab85be88b7 0x1b3c0d581990be5)) (q (w 0x65c0d285ec8333 0xc0a0ccc199033e 0x6943044303834e 0x141c24d448f8d62) (w 0x128623185708933 0x18ea254c3090fd5 0x23dc04244ad832e 0x3d405644c38cbe)))) (q (q (q (w 0x6fc0ef40d781ae 0x4aa07ac65f0986 0x1f3c25444cd88f2 0x13862e880e689a3) (w 0x22ba272c0c106dd 0x139e35b820906de 0xa3614685670031 0xa32277c47108f2)) (q (w 0x1a4031813b0ad2 0x3ec27781248a23 0x1b2c06083e68a43 0x2dc27084a887cf) (w 0x31431044a982a2 0x149616e812089c3 0x13bc48d80690519 0x139c0d5829f0c5a))) (q (q (w 0x1adc18c86ed036e 0x4940b2813a851b 0xa7c2b480ff08e2 0x9fc0db84e7051a) (w 0x4ee37686670646 0x210a146c14f08c1 0x98e13e8263114e 0x221a14fc55b0fd9)) (q (w 0x220c48b446188f2 0xb2431a82a70ab6 0x1332273c317033e 0x39a298c76300ce) (w 0x212299c151016e 0x1de22a9c04101b6 0xa04468455584fa 0x2c61ab80b08adb)))))) (q (q (q (q (w 0x23ba22dc55b08b5 0xc2445b45918b1a 0xbbe02982ee8b3b 0x35a2d6c2851091) (w 0xc6c27740d78512 0x65600a819489df 0x14820d7c00b035d 0x72c02b45218636)) (q (w 0x16be0db892680af 0xd0a145c2870515 0xa1c0c143438ab2 0x18603e80608307) (w 0x18209dc13b0d6d 0x6c3ec4061877e 0x2ac16f42878022 0x14140c083988157))) (q (q (w 0x16d616488f485bf 0x10822dec2c91129 0x12b204fc12f013e 0x30c317412f834a) (w 0xcc1ba44ad8196 0xc1c289811a8b7f 0xc601888e28237 0x722e8c47b0ed9)) (q (w 0x135a2eac0cb0186 0x149433b44d78a3e 0x118c113452580c6 0x145428786188bb3) (w 0x169e05985a68bb7 0x156c0d382c91149 0xc5c35945e3850a 0xc6c37543178632)))) (q (q (w 0xc218dc3170d6a 0xb42018c5510992 0xc6436145e5833e 0x16f43cb45e98e82) (w 0x1c741cb87168bd7 0xbd440386b88bdf 0xbb41f4837b07ce 0x6ac116437b85e2)) (q (w 0x8a2116c00b00ce 0x144429042298e76 0x9fc00980c11236 0x3d616480f487d3) (w 0x1db2288c0530139 0x13fc3e1812b00d2 0x148635886d30d9e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,53),(4,9408897949412680679602),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(16,631414406587574302241830600838),(18,124806113878183),(21,17047494756),(24,604184563013161039129321316486),(30,161631296618535),(35,118761216065545),(36,10330559509787811454981),(38,163420175698326013180670689284),(42,127006882062499),(43,990908478737612841),(44,742796666782169733297973993489),(45,25942680003081725013854013281011702741382419578886),(48,340316931007193313763440874919893052563589),(60,14351918195407746891782),(66,95668115996806),(70,77380661420837475383206071),(72,66497450946868960168149137),(75,114910240514180),(79,351306061514465296),(80,9408970009756571443397),(83,140200685928488),(85,117661972979867),(88,102266661511229),(90,69822255308815611099938950),(92,77077655090088882575163550),(94,9408915964911037284485),(95,128657491853336),(99,972894631258988677),(102,17047232681),(104,37222684218331365459690509017707249797),(106,152834129715218),(107,7748456757111532191891),(110,100066162565266),(111,117658348609682),(112,140203504943294),(113,117659959279767),(114,1148520721598955670),(118,15369666644),(119,2629913),(120,1053968771944571045),(121,9408695264887715373203),(122,6752323575429989646470),(124,75566055071195379098968221),(128,1153061707842977937),(131,77379960349964539975245969),(132,9445746397716004733073),(134,14794640053176776130566),(136,139653681987788),(141,37782658542144952042070041),(145,114362498195589),(150,128657491935436),(151,815244452360765564),(155,797232802361991302),(157,604182748148534446607990882332),(164,1153061709118496927),(165,628943362507443418936215150755),(170,11806479210458210877469),(173,11806353092076122742801),(179,6899865996224600604806),(185,1896038535417593891),(193,5152291646260583638627424461422755),(197,1153061707440636013),(198,9003002017000365547668),(200,140202766303328),(202,55616971036922052972101768),(204,815242252061605928),(205,1053963823202607261),(209,3383611),(212,1031448573777354885),(215,8449455557607280443525),(217,140204578537635),(219,102815948365981),(220,24562753582),(227,1053965472738410592),(228,1035923583082487970),(231,28714866191681607038009350),(235,1148548761762881719),(236,98967589756989),(241,828755251310133393),(248,66498484090639526938181777),(255,37782510914149167978217497),(260,9002826354621578190995),(262,1040450275608289427),(264,139642339303453),(265,1053966022695624867),(267,8634112174270824333458),(268,73751411796522344006361252),(269,105015240040582),(270,1071986467445014673),(271,125908847091925),(272,11806208965891655467037),(273,999917328870719511),(274,6715430083433810010258),(275,563000536660934676),(276,71333560112251040726876294),(277,569509848800016688719550759062),(278,71333560148281487013421189),(285,633902378359356468307539976326),(287,563003286044024861),(289,959372835784401053),(290,130857387704535),(291,71333560125763489614766213),(295,7564011843719496237213),(297,140204578537530),(301,619043770685479711927098720388),(302,9445746397716005126177),(303,9408708773487305949344),(304,73752592523266992284795013),(305,340320586566723409017519935543312519594146),(306,106114751643782),(310,62870636635070970534658181),(311,562996686625153049),(313,472949921383446610264605212812),(317,702630267051270169),(323,619043772751744753206188720262),(325,75564874335441879613857942),(326,118477608307068424572575750),(327,126455314186407),(329,8449451058406706356358),(330,604181237950387018668943917188),(331,7822234731705210650708),(332,37782916774054981492047901),(333,1031427131153162388),(335,69218087569438071743348884),(339,846777897163456660),(344,140203236311206),(349,57430765657768410838335546),(353,7084364968756828586048),(357,8264956589474239889504),(359,869299743725289516),(365,6530931123547442233478),(367,126459139874987),(368,131403183644834),(371,855787295844155546),(373,1148520721598988442),(375,118760544739473),(376,102266124640317),(379,100059920703533),(382,1711436584387567645),(383,100067101384765),(384,105563585749045),(385,1031423831544315944),(389,117659287429181),(390,11806479192865823367209),(393,1148521271623344298),(394,1035953820524650642),(395,851283146057285660),(397,851283137400242204),(400,73751411787513495148462213),(408,7859159753297432559773),(409,12986944727636202749969),(410,6936804533563641110676),(411,869299743725060230),(412,15436792007),(416,1008928926708973726),(417,69823915664425223462224006),(425,64383085249239957564981382),(426,1589806406750928928),(437,17047527520),(439,6715430083433273114652),(440,3286111874179291240596150509764612),(441,1035927430970384412),(442,887298196832829572),(443,109412279795844),(444,950348591616016516),(445,8449446554799830442012),(447,1459221259950268420),(449,9224227824150620053674),(450,1071986467646333099),(453,9445746397715669581984),(455,9002857885317668872340),(456,56523960545025250742829084),(457,1053968221517553861),(458,604182445953964023348300873756),(460,1053968771944571042),(476,14942340130748496445506),(477,9445881484811621900447),(478,923326993851793540),(481,7932955736791659724959),(482,986377388634980484),(483,1058434982672908420),(485,128657491853447),(487,186922681606164),(488,869298635421351964),(490,19647332181193240051105812),(498,8302034753247350358161),(499,815240602996146204),(500,4564086911265324832126876584722579),(502,9224218816401341014189),(503,999917878961954963),(504,7859159751647963676829),(505,125907236200621),(506,8449455562006669402260),(508,184723389906960),(522,564557181874592852869732728860),(523,981902380739747986),(526,1531274456545304595),(528,2877899257575767162896),(533,5679267821572423890338801468440584),(537,4949373465269887063959373296762908),(542,118761685926023),(549,1932095923363209242),(551,135),(553,101716973289512),(556,128658297274572),(557,129757741490339),(560,68009641365164960433545364),(563,1531277205324406809),(575,8744815141316982169778),(576,959370087072440467),(577,127008962683044),(579,192420910940190),(583,54709981492775205646696476),(587,8634058123378244501636),(588,37389020264447207286456195364008820764),(589,8634089657919538003996),(591,8264956585624875040796),(592,1711436583985127484),(596,4612068860131788660758),(598,959366237305085976),(600,65893984296366659362726035),(609,6789185538380017156230),(613,1053963823134769180),(614,68009641365157813406564492),(616,1445724205567451165),(617,23575750763100529028571140),(619,1099004218328064196),(620,1099008066954502308),(621,1148555359906701502),(623,8707894651364685938852),(624,7896021704151221313682),(625,1067476271821963476),(626,6715430083433810010140),(627,470473738962835066004932689948),(631,8302030231502895423635),(635,127008627023968),(636,1860047126492176426),(637,1153061707843158206),(639,8080529691580627828893),(643,8670825501939333521581),(644,9408938480159858057399),(646,1711436585059000380),(648,7674638261117061832844),(651,37782916774043986845630496),(654,1148555359436939479),(656,299480055868881788464355691399605075116060),(658,31739131955413126791725489957255676049),(659,77077802637004480250863794),(664,38884482958668294265623485609248194693),(665,10330559522981749661718),(666,3285297),(668,140753461944496),(681,968374536876777616),(682,12148170884),(693,628947291294960197252278173828),(694,959366238043398301),(699,9482774998799779291286),(707,1153061707843240112),(712,140203572125921),(714,1148520721666203798),(715,14352044320389790793794),(716,74053606357933454424907910),(717,14647012050793696116740),(718,1711436584387616797),(719,1148555359436677303),(720,14794766178158820032578),(721,3547437),(722,3318039),(723,1012660644244231229599742214148),(724,1153052361591431313),(725,25692182716771858810929172),(726,9224218816401340883101),(727,76774906955189633609343124),(728,3547417),(729,75564763632451740893315206),(730,8523220020303370723478),(732,3219725),(733,3350797),(734,8523251546600475345065),(735,887299847174111366),(736,3252585),(737,1148547662855282864),(738,8302034752697527656605),(739,3350823),(740,15302312104),(741,1031427681110368419),(743,3449113),(744,70730314890238214372827176),(745,963870937719316643),(746,8265100711259184210016),(747,3547421),(748,562999986905120788),(749,123315045777652445849600045),(750,3350847),(751,3416365),(752,584378428746742609997659922589),(753,8449451059506754953373),(754,7084382990303237611685),(755,71333523232275341860118673),(756,963874236253290524),(757,64080079026581605446918228),(758,774708206148550700),(759,13356138548),(760,9224227824150619988131),(761,756693807639068712),(765,139648849559684),(766,1026909785281298532),(771,3547457),(773,3252549),(776,2150158270771006118235229424582662),(777,14610298737421724516418),(778,11806208975238712369193),(779,126454710026372),(782,1008900880973963325),(784,117658617004164),(785,810737003167514676),(789,3514721),(790,100066430959748),(791,89070240825368),(793,954852191243370580),(794,9002853382267797348521),(799,1053962173800874068),(803,4612122919274463854624),(815,97318121750662),(820,104465887019143),(821,9224471044371974340786),(822,9224430508675585163442),(823,9003029044096291979442),(824,125358554021972),(826,1130524467246309524),(827,56523776100114064710279313),(828,8671001163217266835620),(829,125359359328352),(833,140203505017030),(835,9224227824150619857043),(839,75564874330930581660008572),(841,9224471030624521855139),(847,4462669911486872444990746554245260),(848,121510532063430),(861,15301836841),(862,9002857885867424587923),(876,66497856869815823421767813),(877,1103508916728684713),(889,425883413369146834369548369936),(891,9003002018649968648388),(892,7969961829224420917397),(903,1053962173263904832),(905,1053962173263806516),(915,8117540287062857556101),(925,97318390186118),(926,815240603533221972),(930,1523770),(934,1099004218327867525),(935,465521675725584822268471689356),(943,1445708812404367385),(945,128657491853494),(947,1008892082800304153),(950,1053962173263708200),(952,11806479192865823391789),(953,11806208974139200626713),(955,186922681524244),(960,15436906537),(963,1013405584475791494),(965,128657491853436),(989,193520556695584),(990,8523224525002375504008),(991,1148524020670529670),(992,1148522920890466438),(993,8670825501389309190301),(994,1148555908320166012),(996,2150158270771006118228631549427716),(997,3416405),(998,3416445),(1000,176480005619772),(1002,1715907196317302816),(1003,118780098020886115820675078),(1004,75566866538752097593114756),(1005,1148522920622030982),(1008,995415928669397190),(1009,1787984032748314628),(1011,75564874335441879278280861),(1012,1261083214357930006),(1014,73751559392992931148497044),(1016,1153061707440685271),(1017,999917878962200726),(1018,130857387729062),(1019,9002880406064719110292),(1020,972895731307823254),(1021,73752777004220180550033565),(1022,12987070831177568526368),(1023,106390084249006641368277017),(1024,1004422574141300882),(1025,9224471044370564792483),(1026,1153052360450777257),(1028,7859114700806403817619),(1029,153933775577095),(1030,97318120980524),(1031,9002857885867424686243),(1032,140203236565207),(1036,10330469437794794242065),(1038,1878069770600488980),(1039,1040450275608510614),(1040,1153061709118496958),(1041,1711436585058664493),(1042,13356040232),(1043,1099008066954502340),(1044,9002857887516893552788),(1045,9002880406064719110308),(1046,129757741859029),(1047,77380661420840771300737158),(1048,1148555359906701527),(1051,9445881507353757991062),(1052,7932955736791659724947),(1053,9445881521098324631742),(1056,1058449279075770522),(1057,9224227823600461521050),(1061,9445746397716005101728),(1062,3449173),(1063,11806353092076257116185),(1066,7564011842069960360093),(1071,15772475607),(1072,1277980),(1076,9003042556544038502533),(1077,134155788370125),(1078,129207650459860),(1079,23576378033472625478598662),(1080,9002880405515030405284),(1081,9408708773487305965718),(1082,141302545809504),(1084,127008962699430),(1085,8264992624863697272860),(1087,119859250946199),(1088,9002984002601855721605),(1089,855785096552456355),(1092,4462669911486872350414054800654482),(1093,8117414155483206656027),(1094,140203236540582),(1095,11806208975238779346969),(1096,968375087236694163),(1098,8523251547150365376681),(1100,24483625881570601938845702),(1101,11806208974137992618001),(1102,140203102306400),(1107,14362566807),(1108,1013427027301343380),(1109,9003002018100078592148),(1110,19647258394216945212899336),(1111,9002853380617992962196),(1112,1153051812507025584),(1113,1148549307223376006),(1114,139650862129205),(1117,140203236540614),(1118,101166412513425),(1119,17047519273),(1120,17047494697),(1121,9408965506706834178238),(1124,11806353092076122800153),(1125,96717644530287597777657881),(1126,140203236565190),(1127,230905831194684),(1129,7859128224800969097373),(1130,140754603040990),(1132,1153061708178972880),(1133,15302574121),(1134,15973802119),(1138,58035376137028564436680852),(1139,68916741666351189387706500),(1140,127008962420909),(1142,140203236540631),(1144,1711436584387780668),(1145,1153061707440677054),(1148,37782510954696407897055257),(1149,7084364974254185283648),(1150,9408668240540568248489),(1151,130306759041148),(1153,9002839869818506813587),(1156,77078245372373047088341154),(1157,1144013822497169554),(1158,101167352135815),(1159,75566165760667020611002522),(1161,619043772456596853526675996818),(1162,1153061708312830135),(1163,8412530538214551486492),(1164,828762948696850591),(1166,999917328065290387),(1167,130857387237539)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2365850,get4 s2365850 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2365850 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7cc35b866702cd 0xfc02181e082cf 0x1bb42de8702807f 0xb940b382e283c3) (w 0x22bc15385430592 0x9fc19381e1033e 0x59e04380af062e 0x3cc2d9819911c9)) (q (w 0x1ba4367865b0aca 0x17e2302c3170d62 0xcb406ac0d50b4a 0x18140258257115a) (w 0xc9c1ab808702ce 0x59e05980af05aa 0x16f434284f10cb1 0x1974332868907ea))) (q (q (w 0xb54193816710de 0x59e057831704fe 0x159412bc58d1075 0x1c1c37f86fd0b4b) (w 0x1b840b285208bf3 0xc5c13f86b10c0a 0x1e9c2b2883a8a43 0xfd43cf87b310ea)) (q (w 0x18b2304c27f0bf2 0x3cc27f88550022 0x17c439b86b703ee 0xa9c2a182c905c6) (w 0x9fc0f0819f055e 0x13c430440f3862e 0x117c232860d8a42 0x183e057831706ae)))) (q (q (q (w 0x1b4c37084990a41 0x16c407481d30d9e 0x183c2b886470c9e 0x2bc079831706ae) (w 0x15c422f860c8933 0xd7c30087cd11e2 0x4cc09a80f30932 0xc5c193835702ce)) (q (w 0x1f342b84167815e 0x21c07986048933 0x964456452186ae 0x1484086803b0072) (w 0x139c1b740398a6a 0x14340f0850b0bc2 0x15bc27f80c109ea 0x128423588610b42))) (q (q (w 0x1f2c3e684990eee 0x92404480eb0b9a 0x13ca01dc31704fe 0x18043e6856f099e) (w 0xe4401d835f0b56 0x3140db83708077 0x1432e86550182 0xec08680010006)) (q (w 0x17d42fb85c10072 0x59c16a8327065a 0x2064077889a8003 0x13c414986848007) (w 0x21bc01b865d0caa 0x59c16a80010006 0x6dc1f989168003 0xdf426785f90c12))))) (q (q (q (q (w 0x2074430856f083e 0x39c2e687cb0f9a 0xc5c19380010266 0xecc1fc400182ce) (w 0xf3c3084005890e 0x118c22540378bb2 0xd5c079860c8073 0x116c1b9403b862e)) (q (w 0x133c20a855b104e 0x2bc06285ab06fa 0x15c4285845f0076 0x1f3443088f10ade) (w 0x4118835f0c02 0x2240864001864e 0x12642e6880b01d6 0x11b405b832d0bee))) (q (q (w 0xec3e8835e8077 0x226254813308da 0x8c405bc4d106bd 0x616a80010112) (w 0x156c39882c90dc5 0x6140c482af054e 0x9fc17181e90416 0x1b3412b86c48113)) (q (w 0x3be16a83190bd2 0x16dc079c05d0111 0x59e30985970b36 0x1da43ba82570ec9) (w 0x1cbc2f187a6830b 0x62628984db0d8a 0x6260c484db0dc1 0x1b340f0c5e30f65)))) (q (q (q (w 0x144c0c486e90e6e 0x166c0b882e10ade 0x3bc17181850c26 0x626411820104fe) (w 0x1cdc3668319071d 0x82e2a185650dd2 0x128405980bb0311 0x13ca0c4c46b08ca)) (q (w 0xee4318856f0a26 0x119441184a1030a 0x144c0f0425988d6 0x15bc37487370d9a) (w 0xc9c12c41e18aca 0x3ca12cc57103c2 0x18e431b859b0b72 0x7a40b384f90372))) (q (q (w 0x3ce13f820b05c6 0x1f240b985c70079 0x3cc28782030bb6 0x9fc10582e303d2) (w 0xf4c044804c807b 0xf423585150836 0x2bc059820b030a 0x3a407387ff003e)) (q (w 0x4c409981350072 0x202c430886f0632 0x16c42d1884d0c56 0x1914327864b0c9a) (w 0xc9c12a825104b2 0x39a00fc00105aa 0x177419681330312 0xc9c0f081850bb6)))))) (q (q (q (q (q (w 0xe640584a105aa 0xcb405980d51159 0xe03680030096 0x6140f481730f91) (w 0xac3d6403d85c6 0x734059803d0aca 0x4cc45680e703a2 0xe4024800310de)) (q (w 0x218428a85130632 0x128441188f11016 0x1f342e7856f0ae2 0x7c1af86010c06) (w 0x413f82d5064e 0x184c01187e28007 0x6240c280eb083e 0x7e41184a103c2))) (q (q (w 0x8142d581870b4d 0x16ec305805d06fe 0x12842ef85db0c26 0x15bc28985151046) (w 0x173c02486010f9a 0x612011c35f0c06 0x7c01187750aca 0x15c447885150a26)) (q (w 0x1f2c3e685cf0ade 0x8cc1af86010c06 0xc039806f0462 0x1ff2000c001064e) (w 0x16c4315880b039e 0xea001c64f0c9a 0xb5411884a90266 0x600080b70002)))) (q (q (q (w 0x105c17081810aad 0x13fc343858305c6 0x1a436c401f8aca 0x4442fd802388f2) (w 0x17c40fb84ff0d0e 0xae3d687070d9a 0x49c05180c50bf5 0x6dc23c80690b5e)) (q (w 0x1eb438386cd0222 0xc5c2b285670ad2 0x100422384b68073 0x6c04284790077) (w 0x90428182e1002a 0xb8c100848d0b16 0x9fc17280f709fe 0x1ea42de8190807b))) (q (q (w 0xc9c01e872f0093 0x12ac095403d84fe 0x75c2c180c500be 0x8bc1708621010a) (w 0x229c334886f0516 0xf4396867d0f3a 0x80416a868701ee 0x9fc19382e305ca)) (q (w 0x1d9c12b86c2807b 0x5440a6803d0097 0x40ac8157029e 0x2304374403d864e) (w 0xaba026c7b70b7a 0x1762ad80c50362 0x1a63d6804d0e6d 0x56413f8327007a))))) (q (q (q (q (w 0x54419380ef0002 0x1a201ec00102b2 0x9fc193803d0aca 0x118201ec00102b2) (w 0x1a639780b906de 0x188409680c50999 0x245c2ad87d880df 0x95c0374073818a)) (q (w 0x1a433485b300c6 0x3dc2f882e303ee 0xc5c27f868705ca 0x179a037c03904fe) (w 0x6ac27180d1012a 0x1bc24f801d0256 0x1a433485b300c6 0x3dc2fc85f103ee))) (q (q (w 0xb8c17284ff0d0e 0x1a613f8039062e 0x56401c84190096 0x18b2025c14d02a2) (w 0x1be397836f0a62 0x22606282a10fb1 0x28e0eb85271001 0xb24147852d09b5)) (q (w 0x12a05bc59501ca 0xac1938001007a 0xf418b803905c6 0x40a6815102b2) (w 0x1ba000c27f064e 0x1a2015c6670f0e 0xf613f86690f0e 0x17c40fb81f30056)))) (q (q (q (w 0xc1c18484190bf2 0x1a1c13f84ff05c6 0xb2433d404b85da 0x741fa81ab054e) (w 0x1bfc39785f1093e 0xc1c18486870096 0x2da025c27f05da 0x1adc3628257114e)) (q (w 0xb8c17283090096 0x9fc193800105da 0x4443c380228097 0x7cc27f86870bf6) (w 0x1c1c36685f103ee 0xb8c02586910f5a 0xc24176827f064e 0xef2011c001060e))) (q (q (w 0x42c07d82af0356 0x1e1c0db81f305ce 0x1eb438386cd0222 0x159c2b480390d22) (w 0xc9c01185430aca 0xc1c18482ed04fe 0x13c436740238002 0x17416480398e02)) (q (w 0x7e411e85ed057a 0x12e343827f05c6 0x4ac09b809b0a75 0x31402f847f10da) (w 0x106417085ed03fa 0x21434382e3093a 0xb9407b86690096 0x154381404b84fe))))))) (q (q (q (q (q (q (w 0x17e1508509086a 0x17c14f84f10e01 0xaf445382c90d9e 0x5dc0be81810516) (w 0xc1c1ab86ed0096 0xbb417282e30046 0x8e13f83270002 0x17ca025c5230459)) (q (w 0x1f6415284f101ea 0x3141b7866900e6 0xb24153406984fe 0x17f427881990be6) (w 0xfd42f886870c5a 0x12c008406f84fe 0x1a1c27f806900de 0x7dc2f882e501ee))) (q (q (w 0x8c037c27f05c6 0xc1c18482ed064e 0xc2443040238002 0x8e000802300e7) (w 0x3dc2fd804b0221 0x17c40fb84ff0d0e 0xb8c01187070d9a 0xbb413f832705ca)) (q (w 0x8e00083070612 0x1ba2025c0c50641 0x1ecc0cf80b789e2 0x17ec060820907ea) (w 0x1c1c36681b70096 0xc1c01185430aca 0x9fc00082ed0612 0x21423c81f08003)))) (q (q (q (w 0x7e40fd801b0f0e 0x1e342d2877c8047 0x1afc03786f281a3 0x23c42ce82ed060e) (w 0x5643dd86290f9a 0x1c419380d10efe 0xed41d8807700ea 0x43c68565076e)) (q (w 0x7b43eb80368003 0x197c288403783de 0x1cb4193825680e3 0x1de000872280eb) (w 0x1214068c52d0b15 0x56423286470e66 0x1d403b82f50e5e 0x12444594075864e))) (q (q (w 0x1de2c685850b06 0x180431483331191 0x11940ac886f0932 0x18043e688f081ab) (w 0xc47840eb9192 0x3ac11880d500da 0x43a2400382b2 0x160c29687a080db)) (q (w 0x226206ac58d1076 0x106c25283cd0116 0x213431583eb1016 0x192c32686470b62) (w 0x56423280eb0c9e 0xbd413e804911e2 0xca419580d50093 0x1d6193807500da))))) (q (q (q (q (w 0x16c40ad81d30855 0x193c37480b30c0e 0x3ac47885bd044e 0x1eb43db815908ca) (w 0x1cdc13e804d809a 0x1d2c17a83290656 0x419380750f1a 0x1e1c23c810880eb)) (q (w 0x12ec29787868167 0x3561ff84790b12 0x123406a8041106d 0x34c41b40ef8b1a) (w 0x3bc35b80f38952 0x15842b187630b1a 0x1d4193872d024f 0x3bc07986b88263))) (q (q (w 0x1d04079c2530b1a 0x123c02781e68267 0x85c0e580ef077a 0x158c16488830cbe) (w 0x154c06c80db0ac2 0x1624297852d106e 0x218209bc58d091a 0x20dc06984a901de)) (q (w 0x6cc30b414f8b1a 0x3640a781578022 0x12342c4852d106e 0x53e2c685610ac6) (w 0x56e2a785bd0f41 0x15c3c382370a71 0x3a20b3c4790dbe 0x181c2d8835f03a6)))) (q (q (q (w 0x142c29b41738c9e 0x15c0a681730ade 0x59c16280d30dbe 0x106423c80d50af2) (w 0x56c2c6854f0cd2 0x59e1ff813305ea 0x4b4099814f04f6 0x15842b18001029e)) (q (w 0x4c60988075064e 0x1ccc29682450e59 0x122099c0750a96 0x4cc03683290656) (w 0x1cda024c131064e 0xbd4194832b009a 0x153c024878d0e96 0x6193800100ea))) (q (q (w 0x4024c0070e11 0x163441d8716809b 0x1c5a036c001064e 0x158c2b0871301de) (w 0x1b42b2870b04f6 0x1b60038001064e 0x100c29180610bcd 0x3ec38982710c46)) (q (w 0x141c2d981b701fe 0x76418982e50d6a 0xc14282ed0612 0x198c02683270e16) (w 0x1b438c86610e22 0x34438e40038002 0xc17a8647090a 0x1c642328159064e)))))) (q (q (q (q (q (w 0xe003800100da 0x2ec0b984d301d1 0x3ac04582270842 0x213420e864f0b62) (w 0x193431584a50c96 0xcac0ac84650ae2 0x1c4438c870b0652 0xc2b280b100da)) (q (w 0x1c82001c0070002 0xc000804d800e 0x1ed440887b08003 0x16f43da400389e2) (w 0x1b9a03ac27d00db 0x1e8c19380750006 0x438f80010e6a 0x2ee43587b080eb))) (q (q (w 0x1f62068c019050d 0x12c34740eb8096 0x3461e580d081df 0x155a077c27f01dd) (w 0x9143da40ff8732 0x2ee27880ba8263 0x4ce278837b0f61 0x2ac16280250a11)) (q (w 0xb8c17280ef114e 0x1794155402584fa 0x1c03a40ef855e 0x30448582a880eb) (w 0x5f613e838f0592 0x600080750f71 0x12140ac83550ff9 0x441d85850e5e)))) (q (q (q (w 0x1d42c6872e80eb 0x439a872d03fe 0x2cc29580b880eb 0x2e63c3810908e2) (w 0x3440c2c4791095 0x18b20c3c5810a56 0x6260db804b0d7a 0x199c24680b90b01)) (q (w 0x1cba05cc72d0d6e 0x1f0405c81b983fe 0xd2400087350cce 0x40dc40b9868e) (w 0x1cd40e6c58d0373 0x12ea03ac0750172 0x1d439140b987c6 0x1d42b2872280eb))) (q (q (w 0x73e209890e80eb 0x746396851d0e65 0x181c16c888b06b5 0x74e322864f0346) (w 0x1adc3b1848d01a9 0x15842b1872d0cce 0x9741ad41e183a2 0x193c0e9860707ba)) (q (w 0x86c29e41d388f2 0x142c0f3c18507fe 0x1adc3b181d30ade 0x7842bd857d0cce) (w 0x40e885630ac2 0x40ff872f00ea 0x1d639a81cd0e6a 0x1adc13f813b0311))))) (q (q (q (q (w 0x19434f41898dda 0x7d4075406588f2 0x15941898687003e 0x59c09640eb84fa) (w 0x19409641678ac2 0x160c03b852b02ca 0x123424880eb02ce 0x23cc13e86690832)) (q (w 0x6cc00c861680cb 0x1614296852b0022 0x23cc032858901aa 0x1382032c27d0cd2) (w 0xb241c785d30d7a 0xd64124853e81d7 0x117c2b8864f0c0e 0x102c07586df00ae))) (q (q (w 0x15fc33f87db0f0e 0x3ae1a2834b091a 0x15842bd85a90935 0x1e1c0848471030e) (w 0x196a0b3c34b0fb6 0x59c0e6c90d0592 0x102c1c5416784fa 0x7461a587db0f0e)) (q (w 0x1040228447087d 0x158409641d183a2 0x424238818703a7 0x19fc3ed87870166) (w 0x1941a580eb03a2 0x19613e80010832 0x862075c27d0399 0x163403241cd833e)))) (q (q (q (w 0x73613e81cc80cb 0x7fa032c06510c1 0xe540c841e18002 0x1f62032c1e100ca) (w 0x19403a41e98d0e 0x1af409782a880cb 0x4220f6c4530dce 0x1e8a0c3c18708e2)) (q (w 0x9f40f680038006 0x19603a80650d96 0x1d8a03ac1271075 0x1e1c0a08185039e) (w 0x14ac2978667069e 0x1d424683571062 0x5063ea856e824f 0x79c0c2850b029a))) (q (q (w 0x15842bd86670ec6 0x403a81270ac6 0x6e4396858d091a 0x1d639a88610632) (w 0x1612093c51f0a6d 0x1634246816701e6 0xc640f087430bd2 0x158409b876c81e7)) (q (w 0x3ac246883b01aa 0x3c206ac58d11e6 0x2a44818557034e 0xafc295849101be) (w 0xb242de84db0b0a 0x9f406a86df02b6 0x16a436f40a98b1a 0x59c3ed848d0afe)))))))) (q (q (q (q (q (q (q (w 0x2a6075858d0152 0x934146803705ad 0x21341ad83590ee6 0x193c32581a30c0e) (w 0x127a01bc0010c8a 0x1e9c0d382ad08b6 0xdc2b7850b0a26 0x784340877f0ed2)) (q (w 0x23f4010808710f6 0x2a43ce86e10592 0x3ac0f0827d01e6 0x6442c687f08153) (w 0x1f342b8845f0396 0x40f0830d0c02 0x7440a7858481ab 0x35443d858d091a))) (q (q (w 0x62c2b740d583c2 0x163430a86010f9a 0x3543ce85e90dfa 0x2a4000832303c2) (w 0x11c43e240a990c2 0x16340848185030e 0x3563468787091a 0x7ac04f87e90f79)) (q (w 0x173c16b82d90f6a 0xd6c2ff86030346 0x3543d581590f12 0x8403e80870cbe) (w 0x1c1434688fd0f46 0x1b2c18c87490646 0x2a422986e70002 0xc032807504fa)))) (q (q (q (w 0xe03280750152 0x61a032c3450579 0x161429787c10f0e 0x1d62b2827f0b02) (w 0x27e07d84ef07d1 0x784054c0070e31 0x3ce29580d081ab 0x1634202848d0715)) (q (w 0x53e003871c826f 0xd6430087cd0add 0x101428585870492 0x53c2c680010b22) (w 0x35600180d50006 0xc06a80070e3d 0x35622383e48007 0x2e20adc4d106b5))) (q (q (w 0x14e42c485370436 0x10ea05cc3ff0a5a 0x40ad4167888e 0x14743da415b82a2) (w 0x1da0c2c00302b6 0x6143d140778fb6 0x1ed20c2c00302b6 0x1a3424680b902b6)) (q (w 0x56c2b185610f16 0xc0ad81850f46 0x1eac3af835a8173 0x6160ad81510002) (w 0x150205cc0030172 0x111c2bb41878812 0x34c0c287b50f46 0xd6c30185cf0a66))))) (q (q (q (q (w 0x54400080b902b6 0x1e1c43040038006 0x14bc2238137087a 0x150c2a3815b1062) (w 0x13dc45d40b98006 0x151405c81e10f52 0x14b409840b98006 0xc05c85450f6a)) (q (w 0x4c62a381668173 0x15ba09bc0b90e59 0x1d0439d86fd006e 0x23641a2882f0a16) (w 0x21c03f840b09b6 0x163403b852d0292 0x1e7433f81370a86 0x1df433e87a103c2))) (q (q (w 0x1e8c05c80030eca 0x156c38e40038172 0xc39b40378f5e 0x8e402881dc80ef) (w 0x3641a8890b0ad6 0x16d42de81c101b6 0xc643db87a50296 0x1dc13e82c902fa)) (q (w 0x56c366869106ae 0x146001804d0006 0x1ecc00181e106d5 0xc02886e909e2) (w 0x1e92028c0030f72 0x1edc02887370db6 0x1ecc00184f10dd2 0x13400180510ab6)))) (q (q (q (w 0x6743ec40038006 0x13c0d08034809b 0xf84136810b006b 0x214134824707b6) (w 0x7dc38980f700ce 0x13fc172862303e6 0x6dc331868705c6 0x3dc16d8246809f)) (q (w 0xb8c17283bd03e6 0x1102028c1b70d0e 0x17b203bc43b073a 0xf2c183819910aa) (w 0x4c00580150d1a 0x12342e2807511aa 0x17b2043c1cb05da 0x5434680b9860e))) (q (q (w 0x155a00ac0130016 0x15fc2d440ab8156 0x7c00a87c100ea 0x7e043827f05da) (w 0x27c135803f0111 0x6dc0cf8635115e 0xc1768419003e 0x4ec31a401f84fe)) (q (w 0x1d617b8188807f 0xd1c17182410b15 0x1f043f38084810f 0x1234043878701aa) (w 0xbb400a830b04fe 0x73401f40898006 0x41400182ed0402 0x44c42087d8807f)))))) (q (q (q (q (q (w 0x35613f80c50182 0x69c0d281db11cd 0x34406a82af0556 0x11e423884af0966) (w 0x7c01f80150112 0x9fc00182ed0832 0xfe05c83e6803f 0x66203ac2ed00e9)) (q (w 0x2260e5812f060e 0x3dc068803b0109 0x171417182e503f6 0xee24680870f0e) (w 0xbb401d834500e9 0x9fc06087d9020a 0xee0018015018a 0xb8c27f81811225))) (q (q (w 0x5ec05582e8810f 0xd1416882a902ee 0x3043ec803b010e 0xbb420c8357018a) (w 0xee001801504fe 0xc1c2c5848d0049 0x17e427f802305c2 0xb441a283130b5a)) (q (w 0x9fc17683570556 0x342011c015093a 0xec23c847101aa 0x9fc17684190046) (w 0x1d2011c003002a 0xc020804301ca 0x6dc025809f0fb2 0xc176801f0046)))) (q (q (q (w 0xbfa00fc27f020a 0x30401f880f0592 0xc08282ed018a 0x4a404781248047) (w 0x9443681fc804b 0x1a1c17483470f82 0xabc0cb808901f6 0x9fc17684190046)) (q (w 0x7b2011c003002a 0x17c1ea830704a2 0xaa4168828b01a6 0xb8c04381770302) (w 0xbb4000841906ae 0x31401f80af04fe 0xee00181050182 0x56401d834505fd))) (q (q (w 0xee01180030c3a 0x2640fe847f0a75 0xb840b7807f0136 0x7f41ec8384807f) (w 0x4ac436847d09c6 0x1f64170802d007e 0x16b434384ff02ee 0xaac16883450626)) (q (w 0xd5c011803b0fda 0x5413f82ed0832 0x10cc31a40158006 0x80408281cb033e) (w 0x199a011c00305da 0x1f64020804301ca 0xbb402581b70182 0xee00a827f0006))))) (q (q (q (q (w 0xb441a2866903d1 0xd5c011803b0556 0xbb400a804b036e 0x5600f827f0006) (w 0x12200fc3450091 0xbb400f804f050a 0x7e00a800303b2 0x1c4c2018061049d)) (q (w 0x1a1c27f873b0c46 0xc4c2d687c30576 0x12414283ed068a 0x198c0db801f05a6) (w 0xbb41ab801503b2 0xb8a00ac2d50006 0xa00fc5491212 0x123400f402385fe))) (q (q (w 0x16b4343888301be 0x8c1648595068a 0x7e00a800305da 0xbb404f81b70449) (w 0x7dc015403b8006 0x41417184ff03e6 0x27c0db849d0a92 0x5400f800305da)) (q (w 0x1e1c13485248057 0x1234098403f810a 0xd24333803e809f 0xbb401d802b068e) (w 0xae00f819f0006 0xb2447e83450079 0x106400f82010056 0x127400a8549020a)))) (q (q (q (w 0xae2c68584803f 0xac183848d0f45 0xc01183450bf2 0x6ac316402b893a) (w 0x6dc1ab822511ca 0xee00182ed013e 0x127408284190079 0x2084131403d868a)) (q (w 0xec1f6803c807f 0xbb400f802b0402 0xf84028401f8006 0x1d8c0428067006a) (w 0x414333836f0c5a 0x3dc27f8687036e 0xb8c0fb81f31086 0xae2a4800305da))) (q (q (w 0x1cb201dc10509c9 0x374316803500ee 0x23b439940358a8e 0x113401a80ad01c6) (w 0xb7401d802509c6 0x9a403185e70cee 0xbb420c8667010a 0x151c2a485450006)) (q (w 0xd241a3819f036e 0x8c00f80150056 0x7c2ad85c8803f 0x1a4153401f802a) (w 0x41416480891106 0xbb41a286870b5a 0xc1c01c40238006 0x1aec373402b8006))))))) (q (q (q (q (q (q (w 0x1ba011c0230056 0xd1400182ed0402 0x7c2ad8023020a 0x6bc311401f802a) (w 0xd142d685990d0e 0x198c2af81b70092 0x106400a801f03b2 0x56003800305da)) (q (w 0x1cd400182f50e45 0xbd43a2401f802a 0x82011c003002a 0xf9c0dd85d303c6) (w 0x67c16488fd054e 0x1b9a015c68d04fa 0x414176802b0266 0xc058801f05e2))) (q (q (w 0xfa00ac0150046 0xd142f8858d1076 0x8e0398002803f 0x1b2015c0150e6a) (w 0xd638f834504fe 0x12c447f821d0109 0x75c05185270286 0xd1413f868d0a5a)) (q (w 0x1d7c1ae82490f6a 0x210c01a801f0f56 0x1c14015834507da 0x1c7c3658151060a) (w 0xc0417680010046 0x60018357002a 0x7e18482f50d71 0x7c3a482f30d95)))) (q (q (q (w 0x600180150002 0xbd400085650e89 0x152c05d40158006 0x7b42b185610f16) (w 0xbcc36585430a9e 0x159405880150e92 0x600182ed0002 0x1cda00ac49501f1)) (q (w 0x3042fd401f8002 0xb2419a4023818a 0x8c14d87b3016e 0xc1c38381b7003e) (w 0x1ee4000800305da 0x844366401f8002 0x7e0008003003e 0x7c3a582f50f71))) (q (q (w 0x1c8200fc0010006 0xc1ab801f116a 0x144c3ca40018002 0x70415840038f32) (w 0x8e1c984d6803f 0x18fa015c2891071 0x4395403588e2 0xee2b2808c8073)) (q (w 0x59405980350211 0xf622383ee806b 0x20ec0ee82b9009d 0xaa40678543004e) (w 0xc9401e8297054e 0x235413b803b006a 0xb2447e848d0042 0x41ab879104fa))))) (q (q (q (q (w 0x142c0838002804f 0x213c19385ea806b 0x9f4000864f0c0e 0xec01a856e8077) (w 0x23f401080270f26 0xc1c13e82c901d6 0xe400087990df6 0x9c0038714804f)) (q (w 0x9e00087910002 0xd613e83450bd5 0x69c156845b0e79 0x1b0428580030ab6) (w 0xd439f82fd0ade 0xc1c13e82c90076 0x1c38a80010f32 0x9c395858d0f26))) (q (q (w 0xbba001c0010df6 0x15743fd40278672 0x10b41ef8762806b 0x10e437c8493085e) (w 0x103422283970d06 0x1cb438487330aba 0xd201cc003000e 0xaf201ac40d0886)) (q (w 0xaf201dc27d058e 0x3fa01ec17502f2 0xfe1a084570792 0x62024c56308b9) (w 0xfc024804f81c2 0xe040f282b90382 0x3640b780990126 0x10c414a880901ae)))) (q (q (q (w 0x1e1c1a981a5032e 0x3ac156810f023a 0x72c164838f11fa 0x324121827d0aba) (w 0x47413081b480a3 0x157415582ad0646 0x14042c5405f8192 0x6415a85610aae)) (q (w 0x18613e855d1012 0x185c06b803f0092 0x10c41c0838904fa 0xdd2033c0c90aba) (w 0x10c402480610796 0xadc15840698aba 0x5bc03d83751012 0x19c3418069027a))) (q (q (w 0x10c40c683890702 0x90c2ae810f023a 0x9f4028805f0192 0x19e2b0866a80bf) (w 0xdd2034c4730ba1 0x5bc03d802501fa 0x22ea00ac0d1002a 0xcc1c080150a96)) (q (w 0x66c0338431031a 0x17c1f880c90486 0x1e842ae827d00ce 0x20406b8374802b) (w 0xd3409c822a804b 0x31c05e405f8106 0x4f402f83790b16 0x10442a68081069a)))))) (q (q (q (q (q (w 0x230c0e4405f881e 0x111400a406d8566 0x324454855d085e 0x1ce46d882480df) (w 0x120c0ce81b106ed 0x162c23d80f280eb 0x6d408b822880ef 0x1af41f8838f00c2)) (q (w 0x5c009800d0192 0x15842ab850509fa 0x64208827d0aba 0xab2043c47b08e6) (w 0x4640388061036a 0x10240438323023e 0x3403784450682 0x11dc21780170026))) (q (q (w 0x10c423d847304fa 0x1f6c064855d0822 0x1a4a037c34d0026 0x111421740718366) (w 0xcc2ae80c9081a 0x162a044c27d07e2 0xc4c08182730286 0x5428085050242)) (q (w 0x9f4064855d0aae 0x2362b0847308ee 0x21fc0a1806d0589 0xd342d6805f0242) (w 0x1da02fc5610106 0x1cc1d3406d88e6 0xd143ed874f0136 0x108c02f834100da)))) (q (q (q (w 0xb40448561011a 0x2c01980110052 0x11ec2398477001a 0x1574064838f07e2) (w 0xa6310827d0662 0x5ec29584eb0f41 0x3441f880870052 0xd0403682b308f6)) (q (w 0xcc42ae847308ee 0x1044310402984fa 0xa402e819d0cda 0x9f41f8847b01a2) (w 0x74a014c4730aba 0x96a02ec47b08e6 0x48440482c5005a 0x1b409e8143028e))) (q (q (w 0x1740148081069a 0x9f41f880c90aba 0x121411181728053 0x5641bb86470ae2) (w 0x1c3c05f801105ea 0x94c2658069038e 0x11dc22f81050ac2 0xb6206847b08e6)) (q (w 0x34403380890c2d 0xe3c2398243005a 0xa420680710192 0x157413e847b07e2) (w 0x13f42828228805b 0x20242ab81b5022e 0x6406c85610cda 0xb4006801301ae))))) (q (q (q (q (w 0xe3c014840d00e2 0x9f4064855d07e2 0x1b2006c47b08e6 0x202403780d9007e) (w 0x9f4064855d01ae 0xa6006811908ee 0x23f406c80270109 0x941ba81b51012)) (q (w 0xa740388033121a 0x464191847b04fa 0x1574064842f001a 0x18406c8340804f) (w 0x9f406480d71012 0x46423d847308ee 0xddc45d402d801a 0x344008801b0a96))) (q (q (w 0x55a02ec0670032 0x11143d0405f8ac2 0x342030c55d1102 0x17402f86171006) (w 0xa4213802680bf 0x640168561055a 0x174030805f002e 0x32413e847308f6)) (q (w 0x233430b40278aba 0x4400d83770053 0x9f401380090032 0x1b7a013c47b08e6) (w 0x17e3cf802d89e2 0xd4c02f81b10099 0x103406482ad121a 0x9f4013854d0822)))) (q (q (q (w 0x19e402f404d8aba 0x34402682c9053a 0x15442a6840d084a 0x11cc23d800d004e) (w 0x1e82006c27d0aba 0x1a92013c0730d06 0x1e8c37e86df0236 0x1363a9879d0f3e)) (q (w 0xb24121827d11a6 0x186164804c80bf 0x1d6c37882fb0e71 0x5bc444406785e2) (w 0x10c03d808101ca 0x15b402587d90082 0x103c02f829d00c2 0x3242ae854d0822))) (q (q (w 0x106006824304fa 0x4c28087db0b15 0x10e1a0810301a2 0x3c41e2852d11b9) (w 0x155c02183c901fa 0x64081404384fa 0xc4c02185630ac2 0x4940958063042a)) (q (w 0x234c1918015004a 0x1574218827d0ada 0xe04030800d0192 0x3242ae84310712) (w 0x561218041001a 0x34064855d1155 0x34200ac015081a 0x1fec33a840f004e))))))))) (q (q (q (q (q (q (q (q (w 0x157445483810892 0xb24006827d0192 0xde200ac015006a 0x6c44344025833a) (w 0x15442a684110fb2 0x10c2013c27d0aba 0x3242ae8027070e 0x1140144027801a)) (q (w 0x5401380130016 0x2405085568017 0x147c26f40138862 0x103c2a6839301a2) (w 0x32413e800d0026 0xe1c33c40278aba 0x2c262819d004e 0x103406f400b802a))) (q (q (w 0x5d4038834d0582 0x15741568017007a 0xe0413e800b0192 0x7944538090802b) (w 0xae402740278582 0x27408a88090092 0x9c0e081d5007e 0x11141d184490742)) (q (w 0xd4c06b842d010a 0x6d42df88fd00a2 0x24340068381002a 0xab401982ab0646) (w 0x32413e855d0016 0x16fc2088012802b 0x3400a819d09aa 0x2434064855d055a)))) (q (q (q (w 0x92009c27d0016 0x22a402640158362 0x103415583230486 0x10c4208801506a6) (w 0xab4486800d0026 0x32413e855d0016 0x18043e6859c8017 0x189430d8004801b)) (q (w 0x1294045810d00f2 0x4d42d8862b1016 0x8fc327864d07d6 0x8c423481590b3a) (w 0x16184800d1192 0x81a009c1bb0329 0x16402d81eb0496 0x15cc32785d70b46))) (q (q (w 0x54c23482f90a26 0x962b38556802b 0x233a013c4090a7d 0xa62368467109a) (w 0x1c5a01ac52d1229 0xe0424b403f800e 0x23343ab40418712 0x1d643a984f1072e)) (q (w 0x147c00840438eba 0x158422c40458a32 0x435540498ac6 0x13c4372404b8f2e) (w 0x13c418a87ae809b 0x29416f82ea809f 0x104419285950a12 0x65c0d286170902))))) (q (q (q (q (w 0x2c2ae81a7033e 0x340aa40518592 0x2c3644005800a 0x1aac0008797000a) (w 0x363db87590f6a 0x10b4217846f0725 0x10343d040598012 0x10a41c6804880b7)) (q (w 0x185c26282130aae 0x2402c80cb0186 0x1ea413e844900b6 0x262ae87b7001a) (w 0x246402980130649 0x174c0dd802100ca 0xab406580c30c2e 0xb2447e80510552))) (q (q (w 0x2c00487810dca 0x1edc13e868b0aba 0x272004c7590096 0xd841b1839b073e) (w 0x3615f87f9066e 0x3642df80710f6d 0xcc1ef806b001a 0xab4217842d063a)) (q (w 0xb1c13e868b0fee 0x103400482430aba 0xec0bf8556801b 0x9f43db833b0092) (w 0x185c206855d0012 0xe0400680cb0186 0x1ebc0c780148043 0xf8c23a84df0f52)))) (q (q (q (w 0x5fc37285570092 0x1a2419d803b1106 0xb1c13e87850ede 0x1b24206855d0d56) (w 0x5c405780090486 0x1edc06580c30c2e 0x1ed438180210dee 0xc4418e82a30e8e)) (q (w 0x5600680090aba 0xf4010c33b0f6d 0x1574163827d0552 0x32c06186170012) (w 0x362228015001a 0x203c2e587810dc9 0x5c00780cf063e 0x3e0068009058e))) (q (q (w 0x3c1b9826f0f69 0x36355800d0f2e 0xac017803d0c2d 0x343a3832f10e2) (w 0x1b92006c009058e 0xf430b81a5009e 0xb1c156802b001f 0x84004800d04fa)) (q (w 0x84004400d8012 0x6fc1e184c2802b 0x5401d827d0d16 0xdc0268009058e) (w 0xac0078291001a 0x1e8400482c7002a 0x83c11a81fc8013 0x3e06582a6801b)))))) (q (q (q (q (q (w 0x260a780090e65 0x2200ac5190a6d 0x131c00440178982 0xbe29680088043) (w 0x22019c4e90011 0x704004403789da 0x12e26480088093 0x22026c5290011)) (q (w 0x70c004404f872e 0x1660de800880a3 0x2202dc1c50011 0x21e4004405f903e) (w 0x18e241800880c3 0x22032c5870011 0x170c00440698d06 0x1b626c800880d7))) (q (q (w 0x22037c20d0011 0x217c0044071919a 0x1de27d800880e7 0x2203cc2450011) (w 0x22ec004407b91d2 0x15602a80088103 0x22041c59f0011 0x4040044087816a)) (q (w 0x22e3fa80088113 0x22046c3430011 0x16f4004408f912a 0x24e2da80088123) (w 0x2204ec91f0011 0x7c00440318062 0x27e4468008803f 0x2203ac0750011)))) (q (q (q (w 0xd4004405d80ba 0xd623682988013 0xf142fd855500b9 0x188c2ae8379077a) (w 0x113c0008633000e 0x286222843880bb 0x992042c44f0109 0x113c3df40a3889e)) (q (w 0x2ae22787da814b 0xef2056c44f066d 0x113c1e340b1889e 0x2d622783c48167) (w 0x197a05bc44f06e9 0x113c11d40b9889e 0x21e22780868177 0x23205ec44f06a5))) (q (q (w 0x113c261408d889e 0xc62278030817f 0x102063c44f01e9 0x10342ab4041889e) (w 0x4e404c8084819f 0x3a04cc369046e 0x3e240801d0596 0x88200ec02f0b01)) (q (w 0x232068c6c50ece 0x160a046c0750186 0x2c3d640d5805e 0x15742ea82ac81af) (w 0x12c02c809e81b3 0x1e9c00b882c80b3 0xd0204fc50b0a26 0x16242b18147086e))))) (q (q (q (q (w 0x21cc017808300ee 0x1cbc13e82c70676 0x1c38c87ad0b1e 0x20e44e87ac80ef) (w 0x1d5437080490071 0x13c43d686a700ee 0xab206dc0830f4e 0xaf206fc27d0592)) (q (w 0x1eb401c83450592 0x1c6413f80db0396 0x1a9c03b8755000e 0x1e9c030879c81c3) (w 0x36c07086e109e2 0x1f3404f856e81b7 0x1e4c37f83070c02 0x1a9c03b87550002))) (q (q (w 0x35c397409f8f56 0x1c6437f809f01a2 0x1d540008793000e 0xe204fc6a700ee) (w 0xc9400740d18016 0xe402c80d10592 0x36c04f86e10f5a 0x1dc3aa80010f26)) (q (w 0x3e00387190d4e 0x246405580530025 0xb24024809101b2 0x1cbc007819f04fa) (w 0x60a009c0010f26 0x12406c86350096 0x4c397827d0592 0xd5c007819f0aba)))) (q (q (q (w 0x4e05480010f26 0x1a9a01cc19f0151 0x99c03540138026 0x1eb40098755001e) (w 0x163c05280d480b3 0x146c29181c70ac6 0x1640098755001e 0x1fc05f40598f5a)) (q (w 0x2a202cc05900fa 0x4c3aa8059059a 0x4c01c800e8027 0x3c041867a801f) (w 0x4e0278036801f 0x3a01bc449001d 0x129c00740398b26 0x1ae23b800e80b3))) (q (q (w 0x3a03bc58d001d 0x11e4007407d87f6 0x20e23a800e80ff 0x3a04fc48d001d) (w 0x124400740a58916 0x2ae202800e8153 0x3a068c407001d 0x110c00740d5888e)) (q (w 0x366237800e81af 0x3a06dc471001d 0x58400740e18912 0x3960af800e81c7) (w 0x3a075c169001d 0x12d400740f1897e 0x3d625c800e81e7 0x3a07bc4bb001d))))))) (q (q (q (q (q (q (w 0x127423e400f897a 0x3ee24e816c81f3 0x232a07ec3fd024d 0xefc01140ff860e) (w 0x40605585408047 0x26e07a809b01e5 0x25a081c04f0141 0xeac1d281a70362)) (q (w 0xdc046838700c6 0x1f404180f280c7 0x1cc02083a480fb 0x2ac01b80e1009e) (w 0x1cc3f08040811b 0x11142a28031009e 0x1a5c00086f08063 0x38622a866e812f))) (q (q (w 0x40a045c0490115 0x13400a4103881a 0x13c04680a0802b 0x16c01d408d881a) (w 0x24743a685fa8143 0x21ac028811101c2 0x156c030804f00e6 0x1cdc39087a504fa)) (q (w 0x18645f8017000e 0x1ce07180eb0109 0x10e2070c309111d 0x9ac0ef40e3813e) (w 0x3ae0cf82c90092 0xa083c2fb0add 0x29400e40038396 0xeb41eb83aa803b)))) (q (q (q (w 0x12448c80868213 0x2ac1d7408784fa 0x336066875c8217 0x173c07380d30125) (w 0xc9c047409384fa 0xb24049860301c2 0x23e057815104fa 0x157406f80c90d9a)) (q (w 0x33435780010f36 0x22443d240938e6e 0x242c39b82c90092 0x14da049c7b90126) (w 0x2ac07840af8156 0x2ac07b40cd806e 0x35c20680e281bf 0x38e204812281c3))) (q (q (w 0xdb2073c13f08b9 0x17b2039c03900e6 0x92078c4810196 0x1404640218042) (w 0x25c37d86970dfa 0x182012c7050de2 0x1bac01286b30016 0x9636780970df6)) (q (w 0x157440780f1071d 0x2c383408d8592 0x1bec012808d064a 0x102078c6eb012e) (w 0x10b421780d90042 0xdc164855d017a 0xc6c002808f04fa 0x1c14012808d01e2))))) (q (q (q (q (w 0x25c37d86970dd6 0x12c00940218de2 0x1dc032401380a2 0x860038020804b) (w 0xf0c37e404b859e 0x1bac163827d0146 0x1460258021000e 0x84163805b00e5)) (q (w 0x14402580070dd6 0xeec04480fa80cb 0x194383825f0b1e 0x1c3758243058e) (w 0xec02880210df6 0x1c37580210096 0x28c0a3858880a3 0x121447c4065805e))) (q (q (w 0xbc032858900e6 0xaf402d87070b1e 0xf4423682ed04fa 0x8438280510522) (w 0x14634b827d057e 0x1c1c010858f0175 0x84028882b0a86 0x19600386ea80a3)) (q (w 0x192039c09906cd 0x14601082cf00a2 0x154a044c27d00c9 0xaf415f805b01c6) (w 0xf42f6804f0112 0x1bf402580510056 0xac16380648057 0x10b2010c6ed0042)))) (q (q (q (w 0x10ba015c40d01ae 0xf62ae83890196 0x1a62025c513020d 0x3e2028c7150002) (w 0x1e4202dc0b1016a 0x1aa2032c6a50002 0x641bb40898002 0x1e7a046c01b0022)) (q (w 0x422047c4f1009e 0x10431186a10e4e 0x1a402a806f0e26 0x40c2f784450926) (w 0xfe390803f0e12 0x13c434a405180a2 0x1c400f80558d52 0x7e352804f0d5e))) (q (q (w 0x1622034c1ad0041 0x17f2038c077013e 0xc8c0104097807a 0x2c60cf80208133) (w 0x8205ac51b0041 0x3bc01040bb839a 0x19e1008066817b 0xa03dc07b0041)) (q (w 0x3ac01040038402 0x22604487568043 0x64008805d0c5d 0x22604487948023) (w 0x1cac071c0010d35 0x6c00840eb8e4a 0x1ab400087988023 0xd6289803481df)))))) (q (q (q (q (q (w 0x1c8404980610dd1 0x1742564093800e 0x218202ec0c30196 0x64c01a406b80d6) (w 0x7600e8092806b 0x1b7a012c0ab0049 0x1b9c3b8832700e2 0x924025864f0c0e)) (q (w 0x2401780250daa 0x1b4c373809300ee 0x1b5413786948013 0xc7c18886e710c2) (w 0x434a40258dae 0x2c3694025804a 0x24c01286dd10c2 0x1b9c00286948097))) (q (q (w 0x2094070404b8096 0x24c02580250dba 0x29c36b40258dbe 0x2182012c093004a) (w 0x1416886dd0016 0x2e34a83570002 0x2c36b82c70da5 0x2182005c0930dce)) (q (w 0x10c36b404b8192 0x1b5c00086dc80e3 0x30e077875a814f 0x1cb4316840d0079) (w 0x11140378096807b 0x24a009c013081a 0xfdc023406f813e 0x121406984a301d2)))) (q (q (q (w 0x1034081804f00be 0x1dc0494047888a 0x1cac0108670809f 0x1a8a02fc0070e2a) (w 0x19c402f80930006 0xc64430400381da 0x1de003805080bf 0x8e2ac83c10045)) (q (w 0x9f401d8073057d 0x294049403b858e 0xe001875080e7 0x242006c1770019) (w 0x9dc0c3409184fa 0x1860408060812f 0x22040c2c9010d 0x11143f9400989e2))) (q (q (w 0x27e2b28092810f 0x24a052c5610125 0x163c04940c98ac6 0xbe01780928197) (w 0x24a069c33b0125 0xd2c04940e1869a 0x3b619e809281d3 0x24a077c33f0125)) (q (w 0x162404940a98152 0x3de2c1809281e3 0x24a07cc5850125 0x30443040938b02) (w 0x3ee18f88608183 0x2182081c16310c1 0x57443040c5818a 0x36e06d8860820f))))) (q (q (q (q (w 0x218203fc07f10c1 0x26443040e581ca 0x416082816a8133 0x1cc05c88b10081) (w 0x2ac06680f3027a 0x1ce05c853e8083 0x21a014c30f0051 0x22f4042408780de)) (q (w 0x426003871a8173 0xca073c14701cd 0x324052810d811a 0x34c07c410f8a96) (w 0x446008870e81f3 0x13c087801d0219 0x2ac01c8804821b 0x3bc07680848227))) (q (q (w 0x456000801e81db 0x372049c06f0125 0x3c40a2811101a6 0x64046806f0882) (w 0x3c4076811081bb 0xe941d48059012a 0x6c00c853f016e 0xf8c28c8045011a)) (q (w 0x28a00cc0ab009e 0xb200dc0f10152 0xb600c879f0226 0x1941ad815100d5) (w 0x2a407883270d4a 0x1cc0044045809e 0x15d43278607008a 0x2d40168753060e)))) (q (q (q (w 0x643d1812d0f3e 0x13c1f1850b08be 0x114400e40098156 0x372004c04f0012) (w 0x24c2a680c9014a 0xbc02783e30012 0xa040cb82ae8013 0x762ae88288033)) (q (w 0xb601780cb01ed 0x18043e685710e69 0x1cb4222803c808b 0x1dc141828104fa) (w 0xf61ab80010006 0xbc076810f0059 0x2ac017853e80b3 0x22204ac04f011b))) (q (q (w 0x1cc43cf801306ae 0x22607482bc8027 0x1cc401dc0d30075 0x18205ac0130eae) (w 0x152c04886e3011e 0x121439880f901a6 0xbb423481530c8e 0x4c3ab80b501f6)) (q (w 0x254017801a80c3 0x4c3ab80d300c2 0x34402c401b8e62 0x186017853f0a72) (w 0x6c00980cb0ead 0x6e13c80268027 0x4e3d880130d51 0x18613a803900c1)))))))) (q (q (q (q (q (q (w 0x42a009c0130211 0x2407940418082 0x9c29c8058811f 0x13c400940278196) (w 0x157401586de812b 0x29c368806b0096 0xae04a8695000e 0x1ae052804d0125)) (q (w 0x39c07a809b0209 0x1ac08880c901b2 0x21c20680d700fa 0x384042406b80de) (w 0x324052801080fb 0x29c03586de8023 0x13c04a802b0d2a 0xac406808c8057))) (q (q (w 0x6fc044406b809e 0x1c3c0268536810f 0x36c03f804d8012 0x20c06c804c80ff) (w 0x14c0208096809b 0x33407980a9020a 0xac01b80ab009a 0x39405480de8083)) (q (w 0x1340178072809b 0x13601580ab00fe 0x13203fc0e10785 0xfbc161404d809e) (w 0x1bc03f80d5018e 0x1c3413e82c90ea6 0x4c001875b006a 0x134392806b0056)))) (q (q (q (w 0xd4020804c806b 0x1c34c4035809e 0x23c08040418002 0x38c001404d8156) (w 0x1fc04380be80d7 0x104058827d0592 0xc015806500d6 0x19401a4041806a)) (q (w 0x53422f851680cb 0x13400780f30492 0xc1c289804f0156 0x1bc06a80010d5a) (w 0xc009804100ca 0x12c05e400f806a 0x3ca01ac55d0132 0x2bc03980090152))) (q (q (w 0x26055804f005e 0x157401a80990175 0xac01b8008806b 0xc9c0484009801e) (w 0xe0a007c72d0282 0x3c2015c311013e 0x1bc36f4037805e 0x2406986d28083)) (q (w 0xe404a8041006e 0x2600480610012 0x2c15580050095 0xf436880250aba) (w 0x1b5c37380a7000e 0x2e0048055012a 0xaba012c02f00f1 0x1c3200cc01911f6))))) (q (q (q (q (w 0x843924037800e 0x1a6a01bc00b006e 0xdc00580770042 0x1401a80508083) (w 0x2401e80070016 0xdc02080010006 0x1c7c01087348003 0x600580070002)) (q (w 0x2e200ec05f0039 0xb2404380491232 0x1c34392802184fa 0x10ba01ac00b000e) (w 0x103422280790062 0x14c03e40318aba 0x3aa01bc0810122 0x1a6a020c003022a))) (q (q (w 0x5640074049803e 0xc4007c3070092 0x1dc020804b005e 0x21c01b40498a26) (w 0xf438f873508a6 0xd402486ad000e 0x2c0e580090026 0x106402040358002)) (q (w 0x1e8c00286a4806f 0xbc04e805d0062 0xd400580370006 0x1d4a005c00900ee) (w 0xc2d8862b008e 0x15d4014864f0c9a 0x1d6c289830f08d2 0x4004869d02a6)))) (q (q (q (w 0x6009800b006a 0x2606080c50165 0xb407780a3004d 0x1b7a005c001005e) (w 0xbc013807904ea 0x13c4000800b0a96 0x28404240018026 0x2e0838103015a)) (q (w 0xbc065801b00b1 0x4e00080170046 0x1fb200dc0510e19 0x1a42ac804b0132) (w 0xf4157402d8002 0x15640d481a70032 0x10a00cc001002e 0x64016403181fe))) (q (q (w 0x33a00cc04b0132 0x1c942aa800f0022 0x1b426e850b071a 0x5c2ac81a9034e) (w 0x6403186d30002 0x87c396400f8002 0x4018804508be 0xb4400e806700c6)) (q (w 0x12c00c800f0396 0x14392400f8002 0x6c007800100c6 0x104403a40058026) (w 0x8c08780330aae 0x400b8559005e 0x1a6c0028734801f 0x4603d8000800b)))))) (q (q (q (w 0x2009c55b0001 0x172c00040198362 0x7618180008037 0x2011c0fd0001) (w 0x540004017802e 0x60458000802b 0x1401f827d001d 0xbc0004005800e)) (q (w 0x8c13c80588003 0x1e01780cb004e 0x3e00b80250e59 0x2ac01180150219) (w 0x5600b802f009e 0x3c03b800100e1 0xac02b4001800e 0xe4006801d00b6))) (q (q (w 0xd9400c80c10012 0x20ac3fb803b0036 0xb1c07d800b01a6 0x1c2004c013000a) (w 0x240028003022a 0x2600780010042 0x140018029003d 0x40048011000e)) (q (w 0x30a000c015001e 0x28001000e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h28 h44 h56 h58 h60 h64 h76 h100 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R (R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u52 := (R (R (R u60 (R (R (R Z3078 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R u52 Z2647 52)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have good : Claims4 f s2365850 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1076,Z2052,Z3615⟩,⟨(R u71 Z327 71),(R u121 Z1270 121),(R Z2380 u126 126),Z3925⟩,⟨(R Z647 u69 69),Z1512,(R u101 Z2738 101),Z4011⟩,⟨(R u65 Z856 65),(R u100 Z1749 100),(R Z3258 u123 123),Z4120⟩⟩,⟨⟨(R u1 Z38 1),Z1122,(R (R Z2142 u41 41) u58 58),Z3713⟩,⟨(R u65 Z415 65),Z1330,(R (R Z2458 u44 44) u64 64),(R Z3950 u76 76)⟩,⟨Z699,Z1540,(R u120 Z2792 120),(R Z4033 u63 63)⟩,⟨Z902,(R u100 Z1855 100),Z3324,(R (R Z4142 u43 43) u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1171 71),(R Z2222 u123 123),Z3866⟩,⟨Z472,(R Z1391 u123 123),(R u121 Z2516 121),Z3971⟩,⟨(R u71 Z745 71),Z1590,(R u120 (R Z2911 u116 116) 120),(R Z4057 u43 43)⟩,⟨Z952,(R u101 Z1892 101),Z3385,Z952⟩⟩,⟨⟨Z285,Z1213,Z2332,Z3903⟩,⟨(R Z543 u76 76),Z1494,(R Z2593 u116 116),Z3992⟩,⟨Z794,Z1634,(R u121 Z3142 121),Z4085⟩,⟨(R Z1019 u116 116),(R u101 Z1937 101),Z3534,(R Z1019 u116 116)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1100,(R u120 (R u100 Z2056 100) 120),Z3620⟩,⟨(R u7 Z340 7),(R u121 Z1277 121),Z2409,(R Z3929 u51 51)⟩,⟨Z678,Z1516,Z2748,(R Z4017 u27 27)⟩,⟨Z871,(R u100 Z1753 100),(R Z3262 u123 123),(R Z4128 u126 126)⟩⟩,⟨⟨(R u65 Z64 65),Z1126,Z2164,Z3759⟩,⟨(R u65 Z428 65),Z1336,Z2463,(R Z3954 u76 76)⟩,⟨Z703,Z1555,(R u120 Z2833 120),(R Z4040 u27 27)⟩,⟨Z906,(R (R u100 Z1867 100) u116 116),Z3328,(R Z4148 u51 51)⟩⟩,⟨⟨Z155,Z1182,(R u100 Z2260 100),Z3875⟩,⟨Z485,Z1422,(R u121 Z2529 121),(R Z3975 u51 51)⟩,⟨(R u71 Z751 71),Z1595,(R u121 Z2934 121),(R Z4063 u126 126)⟩,⟨Z966,(R u101 Z1901 101),Z3427,Z966⟩⟩,⟨⟨Z293,Z1220,Z2345,Z3908⟩,⟨(R (R Z571 u28 28) u44 44),Z1498,(R (R Z2641 u116 116) u123 123),(R Z3998 u63 63)⟩,⟨Z804,Z1655,(R u121 Z3150 121),Z4089⟩,⟨Z1023,(R u37 (R u7 Z1962 7) 37),Z3563,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1105,(R u121 Z2100 121),Z3663⟩,⟨(R u71 Z363 71),Z1288,Z2418,(R Z3938 u63 63)⟩,⟨Z682,Z1527,Z2770,Z4023⟩,⟨Z879,Z1757,Z3300,(R Z4132 u43 43)⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1137 7),Z2168,Z3799⟩,⟨Z443,Z1340,Z2474,Z3960⟩,⟨(R u7 Z719 7),Z1581,Z2843,(R Z4044 u27 27)⟩,⟨Z910,(R u37 Z1873 37),Z3339,(R Z4156 u126 126)⟩⟩,⟨⟨(R u100 Z183 100),Z1193,(R u101 Z2310 101),Z3881⟩,⟨(R Z490 u76 76),(R (R Z1445 u76 76) u124 124),(R u52 Z2554 52),Z3981⟩,⟨Z770,Z1603,(R u121 Z2942 121),Z4070⟩,⟨(R u52 Z986 52),(R u37 Z1911 37),Z3437,(R u52 Z986 52)⟩⟩,⟨⟨(R u7 Z306 7),(R u120 Z1224 120),Z2359,Z3913⟩,⟨Z605,Z1502,(R u60 (R u52 Z2662 52) 60),Z4002⟩,⟨Z811,Z1659,(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4094 u51 51)⟩,⟨(R Z1046 u5 5),(R u101 (R u71 Z1997 71) 101),Z3570,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1112,Z2117,Z3670⟩,⟨(R u71 Z368 71),(R (R Z1313 u25 25) u58 58),Z2430,(R Z3942 u76 76)⟩,⟨Z688,Z1532,(R u120 Z2780 120),Z4027⟩,⟨Z895,Z1817,Z3319,(R Z4138 u126 126)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1163 71),(R Z2217 u123 123),Z3821⟩,⟨Z454,Z1384,Z2484,Z3964⟩,⟨(R u71 Z736 71),Z1585,(R u120 (R Z2907 u116 116) 120),Z4050⟩,⟨(R (R Z942 u27 27) u51 51),(R u37 (R Z1888 u5 5) 37),Z3373,(R (R Z4167 u63 63) u126 126)⟩⟩,⟨⟨Z261,(R Z1205 u56 56),(R u101 Z2317 101),Z3899⟩,⟨Z535,(R (R Z1470 u25 25) u61 61),(R Z2589 u116 116),Z3986⟩,⟨Z777,(R (R Z1628 u28 28) u64 64),(R u121 Z2980 121),(R Z4074 u51 51)⟩,⟨Z1008,(R u101 Z1933 101),Z3481,Z1008⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u120 Z1228 120),Z2370,Z3921⟩,⟨Z629,Z1508,(R (R Z2722 u49 49) u61 61),Z4007⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1703 65) 101),Z3251,Z4114⟩,⟨Z1060,(R (R Z2034 u36 36) u56 56),Z3611,Z1060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1089,(R u120 Z2053 120),Z3616⟩,⟨(R u71 Z330 71),(R u121 Z1271 121),(R Z2381 u126 126),Z3926⟩,⟨(R Z651 u69 69),Z1513,(R u101 Z2742 101),(R Z4012 u51 51)⟩,⟨Z859,(R u100 Z1750 100),(R Z3259 u123 123),Z4121⟩⟩,⟨⟨(R u1 Z39 1),Z1123,Z2144,Z3739⟩,⟨(R u65 Z418 65),Z1331,(R (R Z2460 u44 44) u64 64),(R Z3951 u76 76)⟩,⟨Z700,Z1543,(R u120 Z2795 120),(R Z4034 u27 27)⟩,⟨Z903,(R u100 Z1859 100),Z3325,(R (R Z4145 u43 43) u126 126)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1172 71),Z2250,Z3868⟩,⟨Z476,(R Z1392 u123 123),(R u121 Z2519 121),(R Z3972 u43 43)⟩,⟨(R u71 Z746 71),Z1591,(R u121 Z2931 121),Z4058⟩,⟨Z958,(R u101 Z1895 101),Z3386,Z958⟩⟩,⟨⟨Z287,(R u120 Z1215 120),Z2335,Z3904⟩,⟨(R Z544 u76 76),Z1495,Z2632,Z3993⟩,⟨Z798,Z1635,(R u121 Z3143 121),Z4086⟩,⟨(R Z1020 u116 116),(R u101 Z1939 101),Z3548,(R Z1020 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1101,(R u120 Z2057 120),Z3635⟩,⟨(R u7 Z344 7),(R u121 Z1279 121),Z2411,(R Z3930 u51 51)⟩,⟨Z679,Z1518,Z2753,Z4018⟩,⟨Z873,(R u100 Z1754 100),(R Z3263 u123 123),(R Z4129 u126 126)⟩⟩,⟨⟨(R u65 Z65 65),Z1127,Z2165,Z3762⟩,⟨(R u65 Z431 65),Z1337,Z2464,(R (R Z3955 u51 51) u76 76)⟩,⟨Z704,Z1556,(R u120 Z2834 120),(R Z4041 u27 27)⟩,⟨Z907,(R (R u100 Z1868 100) u116 116),Z3331,(R Z4151 u126 126)⟩⟩,⟨⟨Z158,Z1183,(R (R Z2299 u41 41) u61 61),Z3876⟩,⟨Z486,Z1425,(R u121 Z2532 121),(R Z3978 u126 126)⟩,⟨Z754,Z1597,(R u121 Z2939 121),(R Z4064 u63 63)⟩,⟨Z970,(R u101 (R Z1904 u69 69) 101),Z3428,Z970⟩⟩,⟨⟨(R Z298 u69 69),(R u120 Z1221 120),Z2346,Z3909⟩,⟨(R (R Z572 u28 28) u44 44),Z1499,(R (R Z2642 u116 116) u123 123),Z3999⟩,⟨(R Z805 u76 76),Z1656,(R Z3155 u126 126),Z4090⟩,⟨Z1025,(R u37 (R u7 Z1973 7) 37),Z3564,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1107,(R u121 Z2102 121),Z3665⟩,⟨(R u71 Z365 71),(R (R (R Z1310 u25 25) u28 28) u58 58),Z2420,(R Z3939 u76 76)⟩,⟨Z685,Z1528,Z2771,Z4024⟩,⟨Z882,Z1758,(R u120 Z3310 120),Z4133⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1143 7),Z2169,Z3801⟩,⟨Z444,Z1372,Z2475,Z3961⟩,⟨(R u7 Z722 7),Z1582,Z2850,(R (R Z4045 u27 27) u51 51)⟩,⟨Z911,(R u37 Z1875 37),Z3351,(R Z4157 u63 63)⟩⟩,⟨⟨(R u100 Z186 100),Z1194,(R u101 Z2311 101),(R Z3896 u76 76)⟩,⟨Z493,(R (R Z1446 u76 76) u124 124),(R u52 Z2557 52),(R Z3982 u27 27)⟩,⟨Z771,Z1604,(R u121 Z2943 121),(R Z4071 u43 43)⟩,⟨(R u52 Z989 52),(R u37 Z1912 37),Z3439,(R u52 Z989 52)⟩⟩,⟨⟨(R u7 Z312 7),Z1225,Z2362,Z3914⟩,⟨(R Z621 u5 5),Z1503,(R (R u52 (R (R Z2670 u36 36) u51 51) 52) u56 56),Z4003⟩,⟨(R (R Z833 u25 25) u49 49),(R u37 (R u1 Z1666 1) 37),(R (R Z3183 u58 58) u61 61),(R Z4100 u126 126)⟩,⟨Z1051,(R u101 (R u71 Z1999 71) 101),Z3589,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1113,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3689⟩,⟨(R u71 Z369 71),(R (R Z1314 u28 28) u58 58),Z2432,(R (R Z3943 u27 27) u76 76)⟩,⟨Z691,Z1534,(R u120 Z2783 120),Z4028⟩,⟨Z897,(R u100 Z1845 100),Z3321,(R Z4139 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1165 71),(R Z2219 u123 123),Z3823⟩,⟨Z455,Z1388,Z2485,Z3965⟩,⟨(R u71 Z739 71),Z1586,(R u120 (R Z2908 u116 116) 120),Z4052⟩,⟨Z945,(R u101 Z1889 101),Z3380,Z945⟩⟩,⟨⟨Z264,Z1209,(R u101 Z2320 101),Z3900⟩,⟨Z538,(R (R Z1472 u25 25) u61 61),(R Z2590 u116 116),Z3989⟩,⟨Z778,(R (R Z1629 u28 28) u64 64),(R u121 Z2981 121),(R Z4077 u126 126)⟩,⟨Z1010,(R u101 Z1934 101),Z3506,Z1010⟩⟩,⟨⟨(R u71 Z319 71),Z1229,Z2373,Z3922⟩,⟨Z631,Z1509,(R u101 Z2729 101),Z4008⟩,⟨(R u65 Z847 65),(R u101 (R u65 Z1704 65) 101),Z3252,Z4115⟩,⟨Z1067,(R u100 Z2048 100),Z3612,Z1067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1097,(R u120 (R u100 Z2054 100) 120),Z3618⟩,⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1274 121),Z2382,Z3927⟩,⟨Z652,Z1514,(R u101 Z2745 101),(R Z4015 u126 126)⟩,⟨Z864,(R u100 Z1751 100),(R Z3260 u123 123),(R Z4122 u51 51)⟩⟩,⟨⟨(R u1 Z45 1),Z1124,Z2148,Z3754⟩,⟨(R u65 Z424 65),Z1334,(R (R Z2461 u44 44) u64 64),(R (R Z3952 u43 43) u76 76)⟩,⟨Z701,(R Z1550 u126 126),Z2798,(R Z4035 u27 27)⟩,⟨Z904,(R (R u100 Z1865 100) u116 116),Z3326,(R (R Z4146 u43 43) u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1174 71),(R u100 Z2251 100),Z3873⟩,⟨Z483,(R Z1393 u123 123),(R u121 Z2523 121),Z3973⟩,⟨(R u71 Z748 71),Z1592,(R u121 Z2932 121),Z4059⟩,⟨Z961,(R u101 Z1898 101),Z3424,Z961⟩⟩,⟨⟨Z288,(R u120 Z1217 120),Z2341,(R Z3905 u27 27)⟩,⟨(R Z567 u28 28),Z1496,Z2633,(R Z3994 u51 51)⟩,⟨Z799,Z1653,(R u121 Z3144 121),(R Z4087 u43 43)⟩,⟨(R Z1021 u116 116),(R u101 Z1940 101),Z3550,(R Z1021 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1102,(R u121 Z2093 121),Z3641⟩,⟨(R u71 Z361 71),(R u121 Z1280 121),Z2414,(R Z3936 u126 126)⟩,⟨Z680,Z1519,Z2758,Z4019⟩,⟨Z875,Z1755,(R u120 Z3298 120),(R Z4130 u63 63)⟩⟩,⟨⟨(R u65 Z67 65),Z1128,Z2166,Z3763⟩,⟨Z436,Z1338,Z2465,(R (R Z3958 u76 76) u126 126)⟩,⟨Z705,(R (R Z1579 u27 27) u63 63),(R u120 Z2837 120),(R (R Z4042 u27 27) u43 43)⟩,⟨Z908,(R (R u100 Z1869 100) u116 116),Z3333,(R Z4152 u63 63)⟩⟩,⟨⟨(R Z164 u36 36),Z1184,(R u101 Z2304 101),Z3878⟩,⟨(R Z487 u76 76),Z1431,Z2537,(R Z3979 u63 63)⟩,⟨Z758,Z1598,(R u121 Z2940 121),Z4066⟩,⟨(R u52 Z980 52),(R u37 Z1906 37),Z3433,(R u52 Z980 52)⟩⟩,⟨⟨(R u7 Z304 7),Z1222,Z2348,Z3910⟩,⟨Z599,Z1500,(R (R Z2644 u116 116) u123 123),(R Z4000 u27 27)⟩,⟨(R Z806 u76 76),Z1657,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4092⟩,⟨Z1028,(R u37 (R u7 Z1974 7) 37),Z3566,Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1108,(R u121 Z2106 121),Z3666⟩,⟨(R u71 Z366 71),(R (R (R Z1311 u25 25) u28 28) u58 58),Z2424,(R Z3940 u76 76)⟩,⟨Z686,Z1529,Z2773,Z4025⟩,⟨Z891,Z1763,(R (R Z3313 u124 124) u126 126),Z4134⟩⟩,⟨⟨Z87,(R u71 Z1158 71),Z2211,Z3813⟩,⟨Z452,Z1373,Z2482,Z3962⟩,⟨(R u7 Z725 7),Z1583,Z2858,(R (R Z4048 u27 27) u126 126)⟩,⟨Z913,(R u37 Z1879 37),Z3352,(R (R Z4160 u51 51) u126 126)⟩⟩,⟨⟨(R Z188 u76 76),Z1196,(R u101 Z2313 101),Z3897⟩,⟨(R (R Z519 u27 27) u43 43),Z1447,Z2577,Z3983⟩,⟨Z774,Z1605,(R u121 Z2944 121),Z4072⟩,⟨Z997,(R u37 Z1913 37),Z3443,Z997⟩⟩,⟨⟨(R u7 Z315 7),(R u120 Z1226 120),Z2366,Z3919⟩,⟨Z626,Z1504,Z2700,Z4004⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1692 65) 101),(R (R Z3184 u58 58) u64 64),(R Z4101 u63 63)⟩,⟨Z1054,(R u101 (R u71 Z2000 71) 101),Z3609,Z1054⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1114,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3708⟩,⟨Z386,Z1325,Z2435,(R Z3945 u76 76)⟩,⟨Z694,Z1537,Z2786,(R Z4029 u51 51)⟩,⟨Z899,(R u100 Z1846 100),Z3322,(R Z4140 u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1167 71),(R Z2220 u123 123),Z3854⟩,⟨Z456,(R Z1389 u123 123),Z2486,Z3967⟩,⟨(R u71 Z740 71),Z1588,(R u120 Z2909 120),Z4055⟩,⟨Z947,(R u101 Z1890 101),Z3382,Z947⟩⟩,⟨⟨(R Z269 u5 5),Z1210,Z2325,Z3901⟩,⟨(R Z540 u76 76),Z1487,(R Z2591 u116 116),Z3990⟩,⟨Z787,(R (R Z1631 u28 28) u64 64),(R u121 Z2982 121),(R Z4078 u63 63)⟩,⟨Z1017,(R u101 Z1935 101),Z3525,Z1017⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1265 121),(R Z2376 u126 126),(R Z3923 u43 43)⟩,⟨Z632,Z1510,(R u101 Z2732 101),(R Z4009 u43 43)⟩,⟨(R u65 Z849 65),Z1712,Z3253,(R Z4116 u43 43)⟩,⟨(R Z1072 u69 69),(R u120 (R u100 Z2049 100) 120),Z3613,(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1098,(R u100 Z2055 100),Z3619⟩,⟨Z334,(R u121 Z1276 121),(R (R Z2408 u43 43) u63 63),Z3928⟩,⟨Z675,Z1515,(R u101 Z2746 101),(R Z4016 u63 63)⟩,⟨Z865,(R u100 Z1752 100),Z3261,(R Z4123 u51 51)⟩⟩,⟨⟨(R u65 Z63 65),Z1125,Z2154,Z3756⟩,⟨(R u65 Z427 65),Z1335,Z2462,(R Z3953 u76 76)⟩,⟨Z702,Z1553,(R (R (R Z2831 u51 51) u56 56) u63 63),(R Z4037 u27 27)⟩,⟨Z905,(R u100 Z1866 100),Z3327,Z4147⟩⟩,⟨⟨Z141,(R u71 Z1175 71),(R u100 Z2254 100),Z3874⟩,⟨Z484,Z1421,(R u121 Z2525 121),Z3974⟩,⟨(R u71 Z749 71),Z1594,(R u121 Z2933 121),(R Z4060 u51 51)⟩,⟨Z964,(R u101 Z1899 101),Z3425,Z964⟩⟩,⟨⟨Z290,Z1219,Z2342,(R Z3906 u27 27)⟩,⟨(R (R Z569 u28 28) u44 44),Z1497,Z2639,(R Z3997 u126 126)⟩,⟨Z800,Z1654,(R u121 Z3149 121),(R Z4088 u43 43)⟩,⟨(R Z1022 u116 116),Z1957,Z3551,(R Z1022 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1103,(R u121 Z2096 121),Z3661⟩,⟨(R u71 Z362 71),Z1282,Z2415,(R Z3937 u63 63)⟩,⟨Z681,Z1520,Z2762,Z4021⟩,⟨Z877,Z1756,(R u120 Z3299 120),(R Z4131 u63 63)⟩⟩,⟨⟨(R u65 Z69 65),Z1129,Z2167,Z3795⟩,⟨Z440,Z1339,Z2473,(R (R Z3959 u63 63) u76 76)⟩,⟨(R u7 Z716 7),Z1580,(R u120 Z2841 120),(R Z4043 u27 27)⟩,⟨Z909,(R (R u100 Z1870 100) u116 116),Z3337,(R Z4153 u51 51)⟩⟩,⟨⟨Z179,Z1187,(R u101 Z2307 101),Z3879⟩,⟨(R Z488 u76 76),(R (R Z1444 u76 76) u124 124),(R u52 Z2553 52),Z3980⟩,⟨Z764,Z1600,(R u121 Z2941 121),Z4069⟩,⟨(R u52 Z983 52),(R u37 Z1910 37),Z3434,(R u52 Z983 52)⟩⟩,⟨⟨(R u7 Z305 7),(R u120 Z1223 120),Z2356,Z3912⟩,⟨Z602,Z1501,(R (R Z2645 u116 116) u123 123),Z4001⟩,⟨(R Z809 u76 76),Z1658,(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4093 u51 51)⟩,⟨Z1032,(R u101 (R u71 Z1988 71) 101),Z3569,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1109,Z2112,Z3668⟩,⟨(R u71 Z367 71),(R (R (R Z1312 u25 25) u28 28) u58 58),Z2427,(R Z3941 u76 76)⟩,⟨Z687,Z1531,(R Z2776 u56 56),(R Z4026 u43 43)⟩,⟨Z892,(R u100 Z1799 100),Z3318,(R Z4135 u51 51)⟩⟩,⟨⟨Z88,(R u71 Z1161 71),Z2214,Z3820⟩,⟨Z453,Z1375,Z2483,(R Z3963 u27 27)⟩,⟨(R u71 Z733 71),Z1584,(R u120 (R Z2906 u116 116) 120),(R (R Z4049 u27 27) u63 63)⟩,⟨Z914,(R u37 Z1880 37),Z3372,(R (R Z4161 u51 51) u63 63)⟩⟩,⟨⟨Z247,Z1199,(R u101 Z2316 101),Z3898⟩,⟨Z531,(R (R Z1469 u25 25) u61 61),(R Z2588 u116 116),Z3984⟩,⟨Z775,Z1606,(R (R u121 Z2945 121) u123 123),Z4073⟩,⟨Z1001,(R u101 Z1932 101),Z3458,Z1001⟩⟩,⟨⟨(R u7 Z316 7),(R u120 Z1227 120),Z2368,Z3920⟩,⟨Z628,Z1507,(R u37 Z2710 37),Z4006⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1698 65) 101),Z3245,(R Z4102 u63 63)⟩,⟨Z1058,Z2011,Z3610,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1121,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3710⟩,⟨(R u1 Z398 1),Z1328,(R (R Z2456 u44 44) u64 64),(R Z3947 u76 76)⟩,⟨Z698,Z1538,(R u120 Z2791 120),(R Z4032 u126 126)⟩,⟨Z901,(R u100 Z1848 100),Z3323,(R Z4141 u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1169 71),(R Z2221 u123 123),Z3861⟩,⟨Z459,(R Z1390 u123 123),Z2487,Z3969⟩,⟨(R u71 Z742 71),Z1589,(R u120 (R Z2910 u116 116) 120),Z4056⟩,⟨Z948,(R u101 Z1891 101),Z3384,Z948⟩⟩,⟨⟨Z284,(R u120 Z1212 120),Z2329,Z3902⟩,⟨(R Z541 u76 76),Z1489,Z2592,(R Z3991 u43 43)⟩,⟨Z788,(R (R Z1632 u28 28) u64 64),(R (R Z2998 u124 124) u126 126),Z4083⟩,⟨(R Z1018 u116 116),(R u101 Z1936 101),Z3528,(R Z1018 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1268 121),(R Z2378 u126 126),(R Z3924 u43 43)⟩,⟨Z635,Z1511,(R u101 Z2736 101),Z4010⟩,⟨(R u65 Z853 65),(R Z1735 u36 36),Z3257,Z4118⟩,⟨(R Z1075 u69 69),(R u120 Z2051 120),Z3614,(R Z1075 u69 69)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
