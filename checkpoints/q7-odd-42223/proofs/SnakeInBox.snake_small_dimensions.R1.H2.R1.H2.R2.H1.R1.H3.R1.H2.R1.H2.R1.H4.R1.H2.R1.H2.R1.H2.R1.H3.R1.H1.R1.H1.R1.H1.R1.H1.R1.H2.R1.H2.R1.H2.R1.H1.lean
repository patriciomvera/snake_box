import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2185296 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408231) (lf 286725) (lf 286725)) (lf 106113677893777) (lf 35737953509409) (lf 7047028777)) (node (node (lf 42334217805837) (lf 2080775) (lf 42334217805837) (lf 42334217805837)) (lf 89464347826477860678582308) (lf 5167947789) (lf 62129856716849)) (node (node (lf 172037) (lf 12214403126) (lf 172037) (lf 172037)) (lf 16040452267) (lf 119311441649815) (lf 3293443)) (node (node (lf 120409073885339) (lf 126458199326806) (lf 120409073885339) (lf 120409073885339)) (lf 12752183446) (lf 8265145767599913156766) (lf 3408183))) (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (lf 11476983971) (lf 811075) (lf 16040960235)) (node (node (lf 1302673) (lf 131951596797976) (lf 1302673) (lf 1302673)) (lf 32438613270563) (lf 909391) (lf 1007735)) (node (node (lf 84022336846697872777953286) (lf 123157785346106) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 62126769446953) (lf 53332287234073) (lf 3326221)) (node (lf 6936696433977169445004) (lf 105016045559963) (lf 123709622460577) (lf 3506497))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (lf 95119098552483) (lf 98531217785703672605851654) (lf 62129722466349)) (node (node (lf 5436219409) (lf 17046929436) (lf 5436219409) (lf 5436219409)) (lf 11068532859376786243596) (lf 132505178579089) (lf 1900760)) (node (node (lf 13745439023113) (lf 589891) (lf 13745439023113) (lf 13745439023113)) (lf 132503030833297) (lf 6510321755) (lf 3195163)) (node (lf 12819112095) (lf 1564735) (lf 7046996005) (lf 3178833))) (node (node (node (lf 22541666230281) (lf 1105987) (lf 22541666230281) (lf 22541666230281)) (lf 127004935774371) (lf 630851) (lf 132507192090855)) (node (node (lf 10403094675) (lf 100067101294636) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488437388) (lf 6241689621) (lf 17114710238)) (node (node (lf 972865490711134356) (lf 14362001480) (lf 972865490711134356) (lf 972865490711134356)) (lf 169328549183524) (lf 1008927827197264028) (lf 3522857)) (node (lf 53330676293661) (lf 140200686117039) (lf 131407277777063) (lf 3162463)))) (node (node (node (node (lf 548899) (lf 3359083) (lf 548899) (lf 548899)) (lf 123705863905425) (lf 96718788228421268019740704) (lf 15638257833)) (node (node (lf 95117487743109) (lf 94568200896536) (lf 95117487743109) (lf 95117487743109)) (lf 92919941079177) (lf 14832771277) (lf 111225344864161882050265136)) (node (node (lf 83572884127876) (lf 123157516910646) (lf 83572884127876) (lf 83572884127876)) (lf 8781505959783715651750) (lf 122060287959190) (lf 3449251)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 4362543159) (lf 53332690051153) (lf 3522871))) (node (node (node (lf 4630585349) (lf 3228023) (lf 4630585349) (lf 4630585349)) (lf 2751766563) (lf 5167980613) (lf 1941613)) (node (node (lf 1433759) (lf 94568469331996) (lf 1433759) (lf 1433759)) (lf 10994736874783114616866) (lf 1958095) (lf 1007715)) (node (node (lf 118207768879251) (lf 17047175226) (lf 118207768879251) (lf 118207768879251)) (lf 91882494582086001678942224) (lf 15101272217) (lf 3260687)) (node (lf 8117414157133615890572) (lf 104466222637210) (lf 1013431976446263456) (lf 3342663))) (node (node (node (lf 73735) (lf 10469212167) (lf 73735) (lf 73735)) (lf 94569074278532) (lf 44535120453701) (lf 68726792233005)) (node (node (lf 14026940557) (lf 105564391079976) (lf 14026940557) (lf 14026940557)) (lf 103915460059301) (lf 1080978823360118928) (lf 8255266875)) (node (node (lf 84628054252196339615170568) (lf 15033172035) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 132504104607889) (lf 6510321741) (lf 3522845)) (node (lf 14966579355) (lf 35738356211759) (lf 1603338648525766692) (lf 3391829))) (node (node (node (lf 79790579942186610048679940) (lf 1105999) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 127005875298467) (lf 1679555) (lf 140203907735727)) (node (node (lf 15944596496403) (lf 13087637548) (lf 15944596496403) (lf 15944596496403)) (lf 4228259887) (lf 1531274456344330260) (lf 140203706269886)) (node (node (lf 1269787) (lf 1015880) (lf 1269787) (lf 1269787)) (lf 169328549068820) (lf 53332690034719) (lf 3391789)) (node (lf 53330676293649) (lf 140200551866551) (lf 1071984270166769830) (lf 3342687)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (lf 1335331) (lf 106115624304816) (lf 7449976939)) (node (node (lf 95118293049477) (lf 10201096216) (lf 95118293049477) (lf 95118293049477)) (lf 792726454291169416) (lf 15906480325) (lf 132507192107241)) (node (node (lf 30238247673875) (lf 17047142454) (lf 30238247673875) (lf 30238247673875)) (lf 62125695688745) (lf 6510288983) (lf 3383707)) (node (node (lf 88521223397525) (lf 131956831289446) (lf 88521223397525) (lf 88521223397525)) (lf 31339772715033) (lf 106390194929471084095537232) (lf 3277119))) (node (node (node (lf 2483200005) (lf 3219847) (lf 2483200005) (lf 2483200005)) (lf 24741763391493) (lf 630853) (lf 8389501035)) (node (node (lf 1140957193) (lf 10469531676) (lf 1140957193) (lf 1140957193)) (lf 129205167038635) (lf 62128917192777) (lf 811059)) (node (node (lf 100615985488019) (lf 12885549120) (lf 100615985488019) (lf 100615985488019)) (lf 106114751783081) (lf 8255168603) (lf 3211543)) (node (lf 4228128799) (lf 106115557187757) (lf 811043) (lf 3490121))) (node (node (node (lf 1122439) (lf 11543085063) (lf 1122439) (lf 1122439)) (lf 30239724216359) (lf 57729259986953) (lf 131957302050988)) (node (node (lf 11879587985) (lf 11274936360) (lf 11879587985) (lf 11879587985)) (lf 130304007577765) (lf 6107619411) (lf 68727732019293)) (node (node (lf 119307280507029) (lf 16107044931) (lf 119307280507029) (lf 119307280507029)) (lf 417827) (lf 68725987057693) (lf 3359011)) (node (lf 1318945) (lf 11732412989545260630046) (lf 61029808136231) (lf 3539285))) (node (node (node (lf 92918464454789) (lf 15033171975) (lf 92918464454789) (lf 92918464454789)) (lf 8486322024707362447494) (lf 1925339) (lf 9372026984762366017742)) (node (node (lf 172051) (lf 126455380754476) (lf 172051) (lf 172051)) (lf 4228243495) (lf 103367511432038939215151174) (lf 70926084087873)) (node (node (lf 50031738740763) (lf 15435874383) (lf 50031738740763) (lf 50031738740763)) (lf 65425170161703) (lf 12913148743045081579550) (lf 3178801)) (node (lf 106113677910173) (lf 140200551833759) (lf 7584161895) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (lf 6644129827) (lf 106115489988768) (lf 8255299691)) (node (node (lf 385055) (lf 13892780056) (lf 385055) (lf 385055)) (lf 1044931881915957384) (lf 8707854109071898083468) (lf 1085498367919587504)) (node (node (lf 47832447000599) (lf 12482838586) (lf 47832447000599) (lf 47832447000599)) (lf 62125695672361) (lf 48934106505241) (lf 3293449)) (node (node (lf 121508719730843) (lf 17047617648) (lf 121508719730843) (lf 121508719730843)) (lf 35737953443865) (lf 106390194929469984315408416) (lf 3375425))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (lf 2751766533) (lf 112163408068740) (lf 7584194637)) (node (node (lf 3288473609) (lf 123155772080156) (lf 3288473609) (lf 3288473609)) (lf 59926672416781) (lf 101553310987325458780586000) (lf 7986798647)) (node (node (lf 7895918115861830975622) (lf 126456722931776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 97318390276241) (lf 14832853147) (lf 3408153)) (node (lf 6375596055) (lf 105565801365676) (lf 7315677221) (lf 3244363))) (node (node (node (lf 1122313) (lf 12482723847) (lf 1122313) (lf 1122313)) (lf 88858040197222780681601030) (lf 99135754527527676485877828) (lf 62129856929895)) (node (node (lf 1543675923) (lf 126455112319016) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 6241804309) (lf 1711438235534573660)) (node (node (lf 119307280490633) (lf 2080835) (lf 119307280490633) (lf 119307280490633)) (lf 3959840803) (lf 105181121531399715726917660) (lf 3375401)) (node (lf 53330676293663) (lf 140200686117051) (lf 108203214755541699262988326) (lf 3490135))) (node (node (node (lf 756683911430455428) (lf 16107044871) (lf 756683911430455428) (lf 756683911430455428)) (lf 22542605918217) (lf 7315529805) (lf 9372022478413690945710)) (node (node (lf 1677893637) (lf 102266795671606) (lf 1677893637) (lf 1677893637)) (lf 12819243183) (lf 103367511432038939215052822) (lf 3227907)) (node (node (lf 87421711769747) (lf 1695868) (lf 87421711769747) (lf 87421711769747)) (lf 93696104730988573316399126) (lf 123710025162911) (lf 3473717)) (node (lf 123708011454623) (lf 1581121) (lf 62129454243881) (lf 3457381))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 548869) (lf 548869)) (lf 123705863938193) (lf 11806208975238511067168) (lf 62129453998121)) (node (node (lf 9887797112474236461060) (lf 2080903) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 89464347826474012186542088) (lf 7315628109) (lf 62129722499121)) (node (node (lf 86321931657363) (lf 12214460470) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 122609976533143) (lf 3326211)) (node (node (lf 102815008776339) (lf 131955757547606) (lf 102815008776339) (lf 102815008776339)) (lf 12282282134) (lf 9371954918371161129118) (lf 3424567))) (node (node (node (lf 872488965) (lf 3473779) (lf 872488965) (lf 872488965)) (lf 93469629776035) (lf 1614019) (lf 15906726059)) (node (node (lf 1433745) (lf 10201563160) (lf 1433745) (lf 1433745)) (lf 58826892337187) (lf 1712335) (lf 974947)) (node (node (lf 84023517438318590189256710) (lf 126456320278586) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62125695639569) (lf 15101272279) (lf 3162383)) (node (lf 8117288054694580748428) (lf 105015911211163) (lf 1013431976714764496) (lf 3522881))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (lf 95119098552453) (lf 98531217821735768159698950) (lf 8389501005)) (node (node (lf 9731940489) (lf 94569274638376) (lf 9731940489) (lf 9731940489)) (lf 97318390292645) (lf 132506252353681) (lf 8389615723)) (node (node (lf 18143619768329) (lf 1597512) (lf 18143619768329) (lf 18143619768329)) (lf 106114751733905) (lf 68725987057755) (lf 3277083)) (node (lf 14966595743) (lf 35738356244535) (lf 7315431461) (lf 3211601))) (node (node (node (lf 40133852274697) (lf 1597575) (lf 40133852274697) (lf 40133852274697)) (lf 100617059377319) (lf 876621) (lf 140203907735787)) (node (node (lf 10403111059) (lf 102266124582956) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 1531274456747098180) (lf 17114710206)) (node (node (lf 972861642219094152) (lf 15033172040) (lf 972861642219094152) (lf 972861642219094152)) (lf 169328549183508) (lf 121510666272924) (lf 3195179)) (node (lf 35736342700049) (lf 140200686117023) (lf 128108608413863) (lf 3211615)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454617) (lf 11806492703664302850080) (lf 16175145129)) (node (node (lf 95118293082253) (lf 100065759117336) (lf 95118293082253) (lf 95118293082253)) (lf 97318121824393) (lf 15906513101) (lf 111225898279995991998988336)) (node (node (lf 85771907383428) (lf 126456051843126) (lf 85771907383428) (lf 85771907383428)) (lf 1450033) (lf 118761685827734) (lf 3482023)) (node (node (lf 10478164982626875818004) (lf 131956428636256) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 3825655849) (lf 53332690051105) (lf 3359035))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1409392645) (lf 1409392645)) (lf 3020202019) (lf 598085) (lf 7584194667)) (node (node (lf 1695903) (lf 100066027552796) (lf 1695903) (lf 1695903)) (lf 10994736881380318601250) (lf 1712209) (lf 1007699)) (node (node (lf 100615985504407) (lf 12885450816) (lf 100615985504407) (lf 100615985504407)) (lf 97318524526761) (lf 123159866687640) (lf 3293455)) (node (lf 1302559) (lf 855787295844155546) (lf 1013430876934635680) (lf 3375433))) (node (node (node (lf 188423) (lf 10470088732) (lf 188423) (lf 188423)) (lf 94569275629700) (lf 40136939708425) (lf 132507057873069)) (node (node (lf 10805715081) (lf 11274838056) (lf 10805715081) (lf 10805715081)) (lf 95119232770189) (lf 712787) (lf 13946297033705294348346)) (node (node (lf 84628054252200188107194376) (lf 15033983072) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 8855301943827497287824) (lf 8389402717) (lf 3178785)) (node (lf 12819095703) (lf 35738356211743) (lf 1603340847549022244) (lf 3424597))) (node (node (node (lf 79791760533807327459983364) (lf 1695879) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127005875364007) (lf 1794253) (lf 140203773485287)) (node (node (lf 1677893651) (lf 11543314476) (lf 1677893651) (lf 1677893651)) (lf 7449485359) (lf 1531274456746983444) (lf 70926889525345)) (node (node (lf 32437673631771) (lf 2080840) (lf 32437673631771) (lf 32437673631771)) (lf 1499191) (lf 53332690001951) (lf 3440941)) (node (lf 87046200935750735069642768) (lf 140200551866543) (lf 127558852591782) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (lf 2617548835) (lf 106115624304800) (lf 7315742819)) (node (node (lf 112711552966797) (lf 13087473688) (lf 112711552966797) (lf 112711552966797)) (lf 1044931881915957412) (lf 15906611405) (lf 132507192074417)) (node (node (lf 47830433718291) (lf 105565599039546) (lf 47830433718291) (lf 47830433718291)) (lf 62126769446959) (lf 5973401673) (lf 3178761)) (node (node (lf 88521223397517) (lf 15436054630) (lf 88521223397517) (lf 88521223397517)) (lf 4362543145) (lf 106389051217826615441096736) (lf 3309887))) (node (node (node (lf 4630814725) (lf 3277179) (lf 4630814725) (lf 4630814725)) (lf 3020234789) (lf 565253) (lf 7315742765)) (node (node (lf 2214731789) (lf 13087506460) (lf 2214731789) (lf 2214731789)) (lf 1053937981860438178) (lf 53331750363153) (lf 679987)) (node (node (lf 118209782145171) (lf 13893107776) (lf 118209782145171) (lf 118209782145171)) (lf 132503030849705) (lf 6376087579) (lf 3227927)) (node (lf 2080595991) (lf 106115557187741) (lf 7181492323) (lf 3539273))) (node (node (node (lf 1237127) (lf 11543830572) (lf 1237127) (lf 1237127)) (lf 56628540153895) (lf 57729796874309) (lf 130307833036972)) (node (node (lf 14027071633) (lf 13892911144) (lf 14027071633) (lf 14027071633)) (lf 130304812884133) (lf 5839151123) (lf 70926889492573)) (node (node (lf 88520954929289) (lf 16107724912) (lf 88520954929289) (lf 88520954929289)) (lf 417811) (lf 8389369933) (lf 3227943)) (node (lf 18144022470681) (lf 106115691405495) (lf 108203214782563847118798918) (lf 3359063))) (node (node (node (lf 92919001325701) (lf 15033491552) (lf 92919001325701) (lf 92919001325701)) (lf 8486322024707295297670) (lf 1053962173398220994) (lf 8855513644349823500462)) (node (node (lf 1946361877) (lf 131952938975276) (lf 1946361877) (lf 1946361877)) (lf 7449468967) (lf 103366625961301253300994070) (lf 3162371)) (node (node (lf 10404368998033204142098) (lf 16107044943) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 93696104730989123407855654) (lf 123710025195735) (lf 3375413)) (node (lf 123705863954589) (lf 7084410014100092207262) (lf 7047274569) (lf 3375461)))) (node (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (lf 87650737709102135901454371) (lf 565315) (lf 7449960491)) (node (node (lf 647215) (lf 117657945423896) (lf 647215) (lf 647215)) (lf 1044931881915941000) (lf 663631) (lf 1085498367919390896)) (node (node (lf 47830836371475) (lf 12482895930) (lf 47830836371475) (lf 47830836371475)) (lf 35737416605713) (lf 6510288969) (lf 3178765)) (node (node (lf 121508719763613) (lf 2080892) (lf 121508719763613) (lf 121508719763613)) (lf 1531963) (lf 123710025212121) (lf 3408193))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (lf 3020201989) (lf 1630279) (lf 7584194605)) (node (node (lf 5435957257) (lf 126454307012636) (lf 5435957257) (lf 5435957257)) (lf 11068262641749675245580) (lf 101553901283135817486237712) (lf 7986667575)) (node (node (lf 7896026205551422750854) (lf 131954281152576) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 132503030833321) (lf 14967070875) (lf 3424537)) (node (lf 6375858207) (lf 105565801365660) (lf 6644342821) (lf 3260747))) (node (node (node (lf 22541666164741) (lf 12483354682) (lf 22541666164741) (lf 22541666164741)) (lf 88859811084653856798556166) (lf 99135754527523827993837576) (lf 62129856897071)) (node (node (lf 1812127763) (lf 131952670539816) (lf 1812127763) (lf 1812127763)) (lf 8707655931444491223180) (lf 5570600981) (lf 1711436586065690716)) (node (node (lf 119307817394313) (lf 2080963) (lf 119307817394313) (lf 119307817394313)) (lf 3825623061) (lf 123709890977949) (lf 3408169)) (node (lf 35736342732825) (lf 106115691372719) (lf 108203214782563847118569510) (lf 3539287))) (node (node (node (lf 1155085) (lf 16107233392) (lf 1155085) (lf 1155085)) (lf 57727649128487) (lf 5436448781) (lf 1974385)) (node (node (lf 204821) (lf 105565330604086) (lf 204821) (lf 204821)) (lf 16040468655) (lf 103367511432038389123694614) (lf 3252619)) (node (node (lf 102815008792731) (lf 2080847) (lf 102815008792731) (lf 102815008792731)) (lf 105015642742935) (lf 140202833862815) (lf 3506485)) (node (lf 88521223381137) (lf 35738356162593) (lf 57731273269289) (lf 3506533))))) (node (node (node (node (node (lf 286727) (lf 3506535) (lf 286727) (lf 286727)) (lf 123708011454621) (lf 11806492703664705568816) (lf 16175145191)) (node (node (lf 9887797121270329483268) (lf 85772107743256) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 89464347826477860678582280) (lf 7315496973) (lf 111225898279995991999184976)) (node (node (lf 86321931657349) (lf 13893025846) (lf 86321931657349) (lf 86321931657349)) (lf 16040452263) (lf 122060287959238) (lf 3350935)) (node (node (lf 981871590655615122) (lf 14362312790) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465886920854) (lf 9371950412022486253726) (lf 3473719))) (node (node (node (lf 1409359877) (lf 3506547) (lf 1409359877) (lf 1409359877)) (lf 1351717) (lf 1630403) (lf 16040943787)) (node (node (lf 1302663) (lf 17046896664) (lf 1302663) (lf 1302663)) (lf 58827831877675) (lf 1695943) (lf 974931)) (node (node (lf 84023517546408279781031942) (lf 131953878499386) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 62126769446929) (lf 123709622509721) (lf 3211535)) (node (lf 8117414157133615939732) (lf 855787295844155546) (lf 1013431976714764448) (lf 3547567))) (node (node (node (lf 7231862348606289805445) (lf 10200743943) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 94569275629730) (lf 963883583311200390) (lf 8389500973)) (node (node (lf 10805715085) (lf 100066832859176) (lf 10805715085) (lf 10805715085)) (lf 97318390292621) (lf 1080987069898670284) (lf 8389615707)) (node (node (lf 84628054144109948558278664) (lf 14362001475) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 132504104607913) (lf 8389369947) (lf 3326235)) (node (lf 10671579287) (lf 35738356244527) (lf 1603340847951921220) (lf 3244369))) (node (node (node (lf 40134926016521) (lf 589831) (lf 40134926016521) (lf 40134926016521)) (lf 127005338443943) (lf 876611) (lf 140203907735783)) (node (node (lf 84672462880915) (lf 105564659515436) (lf 84672462880915) (lf 84672462880915)) (lf 3288719403) (lf 1531274456747098132) (lf 17114579134)) (node (node (lf 972865490711134344) (lf 15435874376) (lf 972865490711134344) (lf 972865490711134344)) (lf 1387139474911428628) (lf 1826911) (lf 3309867)) (node (lf 53328528744465) (lf 105015911309487) (lf 130857454854342) (lf 3277151)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (lf 123708011454609) (lf 106115691421873) (lf 131957033582760)) (node (node (lf 112710479126669) (lf 102264782405656) (lf 112710479126669) (lf 112710479126669)) (lf 128104984289447) (lf 14027432077) (lf 111225898279995991730552880)) (node (node (lf 85772108734596) (lf 131953610063926) (lf 85772108734596) (lf 85772108734596)) (lf 35737416622125) (lf 122060220711062) (lf 3514795)) (node (node (lf 10478164980977407000588) (lf 15033401440) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 3825655833) (lf 53332555735073) (lf 3391803))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (lf 303139) (lf 4899512325) (lf 68727060930667)) (node (node (lf 927837191354318982) (lf 102265050841116) (lf 927837191354318982) (lf 927837191354318982)) (lf 102816082665643) (lf 62127843418185) (lf 1007667)) (node (node (lf 118208171548823) (lf 13087801408) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783085) (lf 1794139) (lf 3326223)) (node (lf 2214846491) (lf 103366643761306) (lf 843875) (lf 3408201))) (node (node (node (lf 319495) (lf 11274616839) (lf 319495) (lf 319495)) (lf 1368103) (lf 57729796874311) (lf 132507057627309)) (node (node (lf 11879456905) (lf 13087604776) (lf 11879456905) (lf 11879456905)) (lf 130303739125925) (lf 745555) (lf 70926889607277)) (node (node (lf 88520954929301) (lf 15435874371) (lf 88520954929301) (lf 88520954929301)) (lf 450611) (lf 6510321693) (lf 3244321)) (node (lf 14966579351) (lf 34638576148527) (lf 1603340847951675428) (lf 3473749))) (node (node (node (lf 79791760605864921497911300) (lf 14362001415) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 6715398561535624495238) (lf 1925325) (lf 140203773485231)) (node (node (lf 1946329107) (lf 117659287601196) (lf 1946329107) (lf 1946329107)) (lf 3154468903) (lf 1761367) (lf 70926889525313)) (node (node (lf 32437539397651) (lf 14362001487) (lf 32437539397651) (lf 32437539397651)) (lf 31339772698647) (lf 52232909938719) (lf 3457325)) (node (lf 87046201075363972919820304) (lf 140200551866527) (lf 130857387475110) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (lf 2885984291) (lf 869299194305052832) (lf 7315742763)) (node (node (lf 139271) (lf 10201137176) (lf 139271) (lf 139271)) (lf 8560081976655523119240) (lf 14832738445) (lf 132506789224625)) (node (node (lf 30238650343447) (lf 12482797626) (lf 30238650343447) (lf 30238650343447)) (lf 35737416605737) (lf 5973401625) (lf 3211529)) (node (node (lf 121506840682651) (lf 17047535718) (lf 121506840682651) (lf 121506840682651)) (lf 4362543129) (lf 106390194929471084095537184) (lf 3326271))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (lf 2751766533) (lf 13691822274) (lf 68726792478765)) (node (node (lf 3288473613) (lf 10469572636) (lf 3288473613) (lf 3288473613)) (lf 1053944579064422562) (lf 62127843385361) (lf 13651140118577370775602)) (node (node (lf 118209782210711) (lf 117660629778496) (lf 118209782210711) (lf 118209782210711)) (lf 132504104607919) (lf 104576584825608357357961242) (lf 3277079)) (node (lf 6375596059) (lf 103916399599773) (lf 6913024035) (lf 3162443))) (node (node (node (lf 1368199) (lf 12214255623) (lf 1368199) (lf 1368199)) (lf 56628540137507) (lf 48933166948361) (lf 131957301805228)) (node (node (lf 14027202705) (lf 117659019165736) (lf 14027202705) (lf 14027202705)) (lf 130303739076749) (lf 5973368853) (lf 14020102025499227553884)) (node (node (lf 119307817394327) (lf 1015875) (lf 119307817394327) (lf 119307817394327)) (lf 3959873587) (lf 8389369885) (lf 3309863)) (node (lf 35736342749213) (lf 106115691405487) (lf 108203214782563847118798886) (lf 3408215))) (node (node (node (lf 92919001391241) (lf 15435874311) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 1679437) (lf 9372026984762365821102)) (node (node (lf 1946361877) (lf 11543740460) (lf 1946361877) (lf 1946361877)) (lf 7449600047) (lf 103367511432038939215151126) (lf 3187075)) (node (node (lf 10404369013426501156891) (lf 16107823216) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 93696104730989123407855638) (lf 140202833862875) (lf 3391797)) (node (lf 106113677910169) (lf 9371810785588483047582) (lf 7047274537) (lf 3391845)))) (node (node (node (node (lf 1597603) (lf 3359091) (lf 1597603) (lf 1597603)) (lf 11208532131) (lf 581699) (lf 7181459499)) (node (node (lf 9961593105864873607174) (lf 123155503644696) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1400875) (lf 647239) (lf 1085498367650955440)) (node (node (lf 47832446984211) (lf 13893058618) (lf 47832446984211) (lf 47832446984211)) (lf 62126769446957) (lf 6510288921) (lf 3195149)) (node (lf 121508719730837) (lf 11585104751532957909034) (lf 123710025179345) (lf 3440961))) (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (lf 368677) (lf 56630687899719) (lf 68727060930637)) (node (node (lf 3288604689) (lf 131951865233436) (lf 3288604689) (lf 3288604689)) (lf 11068532859376786292772) (lf 132506252353741) (lf 1684411688424226870)) (node (node (lf 1253401) (lf 12885917760) (lf 1253401) (lf 1253401)) (lf 106114751766673) (lf 122060556427418) (lf 3490073)) (node (lf 10805829787) (lf 103916332482716) (lf 7315726405) (lf 3293515))) (node (node (node (lf 40133852209157) (lf 12885426183) (lf 40133852209157) (lf 40133852209157)) (lf 88859811120685952352403462) (lf 99135754527527676485877768) (lf 13503521126143666798638)) (node (node (lf 82814444134824463330082835) (lf 11275305000) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8707709976289488486540) (lf 6241853509) (lf 1711438235534458972)) (node (node (lf 720660063086346376) (lf 647240) (lf 720660063086346376) (lf 720660063086346376)) (lf 3422855189) (lf 123709890863261) (lf 3424553)) (node (lf 53328528777241) (lf 106115691372703) (lf 108203214782563297027211302) (lf 3490139))) (node (node (node (lf 24740957888517) (lf 1015815) (lf 24740957888517) (lf 24740957888517)) (lf 31339370061833) (lf 6241755205) (lf 62129856946257)) (node (node (lf 1946329093) (lf 12214362166) (lf 1946329093) (lf 1946329093)) (lf 11745452199) (lf 122610110881991) (lf 3260675)) (node (node (lf 102814874558611) (lf 2080975) (lf 102814874558611) (lf 102814874558611)) (lf 104465886920854) (lf 140202699612375) (lf 3522869)) (node (lf 106113677893785) (lf 70922862583857) (lf 7584161865) (lf 3539301))))) (node (node (node (node (node (lf 286739) (lf 3539303) (lf 286739) (lf 286739)) (lf 106113677861009) (lf 11806492703664705568800) (lf 132506789404841)) (node (node (lf 86321394720901) (lf 92369177608216) (lf 86321394720901) (lf 86321394720901)) (lf 89464347826477860678565896) (lf 14027432133) (lf 111225898279995991999184944)) (node (node (lf 85772108734610) (lf 117659958689846) (lf 85772108734610) (lf 85772108734610)) (lf 16040583343) (lf 999917878962077846) (lf 3416479)) (node (node (lf 981886983952621714) (lf 17047404630) (lf 981886983952621714) (lf 981886983952621714)) (lf 104465886920854) (lf 1843297) (lf 3506487))) (node (node (node (lf 2483101701) (lf 3539315) (lf 2483101701) (lf 2483101701)) (lf 2751766563) (lf 1613893) (lf 130857723322538)) (node (node (lf 1433735) (lf 92369446043676) (lf 1433735) (lf 1433735)) (lf 10994520702001000833058) (lf 1827023) (lf 974899)) (node (node (lf 100615582834835) (lf 12483264570) (lf 100615582834835) (lf 100615582834835)) (lf 91880723694654925561987088) (lf 14564384921) (lf 3244303)) (node (lf 8117414157133615939724) (lf 104466222637226) (lf 1013431976714698912) (lf 3227975))) (node (node (node (lf 1105927) (lf 10201653272) (lf 1105927) (lf 1105927)) (lf 92370051022980) (lf 1035941177349128326) (lf 7315497005)) (node (node (lf 11879456909) (lf 102265856147496) (lf 11879456909) (lf 11879456909)) (lf 130304007577771) (lf 1008921229322190992) (lf 8389615675)) (node (node (lf 84628054252200188107210772) (lf 14362894422) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 132503030800529) (lf 68725718605853) (lf 3440925)) (node (lf 12819095707) (lf 35738356244511) (lf 1603340847951921188) (lf 3375445))) (node (node (node (lf 40134926082057) (lf 1105992) (lf 40134926082057) (lf 40134926082057)) (lf 127005875314855) (lf 12175328519692063703106) (lf 132507192058031)) (node (node (lf 1220629) (lf 11543273516) (lf 1220629) (lf 1220629)) (lf 3288719399) (lf 1531272257321074708) (lf 140203706269886)) (node (node (lf 972865490711117960) (lf 16107044936) (lf 972865490711117960) (lf 972865490711117960)) (lf 169328146415636) (lf 53332690034775) (lf 3375405)) (node (lf 53330676293657) (lf 105015911309471) (lf 130857454854310) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (lf 8264866511433774596240) (lf 869299194305052832) (lf 1925227)) (node (node (lf 112711552868493) (lf 105563317338136) (lf 112711552868493) (lf 112711552868493)) (lf 128104447385737) (lf 14832738501) (lf 111225898279994892218925104)) (node (node (lf 1237015) (lf 12214829110) (lf 1237015) (lf 1237015)) (lf 35737416622121) (lf 1777753) (lf 3547567)) (node (node (lf 10478164982626875768844) (lf 17047486560) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 35737953558569) (lf 53332287299617) (lf 3440955))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (lf 3020234789) (lf 4899512325) (lf 62129722712109)) (node (node (lf 1187857) (lf 105563585773596) (lf 1187857) (lf 1187857)) (lf 102815948431523) (lf 62128917192781) (lf 811091)) (node (node (lf 118209782161559) (lf 12885491776) (lf 118209782161559) (lf 118209782161559)) (lf 132503030849709) (lf 6376104027) (lf 3358995)) (node (lf 2214846487) (lf 104466155389082) (lf 876643) (lf 3457353))) (node (node (node (lf 581639) (lf 11275395112) (lf 581639) (lf 581639)) (lf 30239321546787) (lf 44535120453641) (lf 131957302051020)) (node (node (lf 14026940553) (lf 11274879016) (lf 14026940553) (lf 14026940553)) (lf 130303739125901) (lf 679955) (lf 70926889607261)) (node (node (lf 84122774184073) (lf 15436636262) (lf 84122774184073) (lf 84122774184073)) (lf 483379) (lf 68725987057741) (lf 3277089)) (node (lf 14966841503) (lf 34638576148511) (lf 1892455) (lf 3490133))) (node (node (node (lf 84122371432581) (lf 14362402902) (lf 84122371432581) (lf 84122371432581)) (lf 8486285992611741450374) (lf 1794243) (lf 140203773452463)) (node (node (lf 1946329107) (lf 123156845821996) (lf 1946329107) (lf 1946329107)) (lf 4228243499) (lf 52232641372183) (lf 70926889394241)) (node (node (lf 50031738724379) (lf 15033172047) (lf 50031738724379) (lf 50031738724379)) (lf 34638307581975) (lf 12913153249393756454942) (lf 3522861)) (node (lf 88521357631641) (lf 140200551833775) (lf 1908841) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (lf 2886000675) (lf 106115624206496) (lf 7449960547)) (node (node (lf 385041) (lf 10201194520) (lf 385041) (lf 385041)) (lf 1044928033423917192) (lf 15906480269) (lf 1085498367919587536)) (node (node (lf 47830836387863) (lf 13087752250) (lf 47830836387863) (lf 47830836387863)) (lf 26941055115281) (lf 53332287348809) (lf 3227913)) (node (node (lf 121506572230805) (lf 16107143280) (lf 121506572230805) (lf 121506572230805)) (lf 3825541145) (lf 106390194929471083827036192) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (lf 335909) (lf 13222035588) (lf 8389533805)) (node (node (lf 2214731785) (lf 117658213859356) (lf 2214731785) (lf 2214731785)) (lf 1417261) (lf 62128917192721) (lf 7986798679)) (node (node (lf 6715326495144419672198) (lf 123158187999296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751766697) (lf 14967087323) (lf 3375385)) (node (lf 4228112407) (lf 106115557073053) (lf 7047241797) (lf 3195211))) (node (node (node (lf 1630343) (lf 12214919222) (lf 1630343) (lf 1630343)) (lf 56628540203047) (lf 57729796874249) (lf 1957999)) (node (node (lf 7674638256168252833928) (lf 123156577386536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 6936768500368374268044) (lf 6241804357) (lf 1711438235534573676)) (node (node (lf 119307280507017) (lf 1597564) (lf 119307280507017) (lf 119307280507017)) (lf 3691405331) (lf 68725718491165) (lf 3326247)) (node (lf 35736342749209) (lf 106115691405471) (lf 108202919607636519910162470) (lf 3473751))) (node (node (node (lf 684626317392527492) (lf 15436144742) (lf 684626317392527492) (lf 684626317392527492)) (lf 26940786663461) (lf 6241787981) (lf 9372026984762097385646)) (node (node (lf 1677893637) (lf 17047060524) (lf 1677893637) (lf 1677893637)) (lf 11879702695) (lf 103367511405016791359471638) (lf 3195139)) (node (node (lf 10404369013426501148690) (lf 1015887) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 93696104703966975552176150) (lf 140202833862871) (lf 3424565)) (node (lf 123705863954585) (lf 9371806279240076607646) (lf 62129454243913) (lf 3424613)))) (node (node (node (node (lf 873787397950718084) (lf 3391859) (lf 873787397950718084) (lf 873787397950718084)) (lf 11476967587) (lf 680003) (lf 109412288176133265261609002)) (node (node (lf 1187975) (lf 126454038577176) (lf 1187975) (lf 1187975)) (lf 32438747504683) (lf 778319) (lf 1085497268139327664)) (node (node (lf 47832447049751) (lf 117660227125306) (lf 47832447049751) (lf 47832447049751)) (lf 35737416572945) (lf 5973286937) (lf 3244301)) (node (lf 121508719730829) (lf 11585104751532957909018) (lf 123710025179297) (lf 3473729))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (lf 303109) (lf 98530627489893313900199942) (lf 68727060930605)) (node (node (lf 5436088337) (lf 10469998620) (lf 5436088337) (lf 5436088337)) (lf 11068532859376786292748) (lf 123709085556881) (lf 1908953)) (node (node (lf 18143619768341) (lf 17047224384) (lf 18143619768341) (lf 18143619768341)) (lf 132504104607917) (lf 1810525) (lf 3522841)) (node (lf 10805829783) (lf 105565801250972) (lf 7315726373) (lf 3342667))) (node (node (node (lf 40134925950981) (lf 12886007872) (lf 40134925950981) (lf 40134925950981)) (lf 100616656707747) (lf 99135754527527676485861384) (lf 13503516619794991923246)) (node (node (lf 10134659219) (lf 17047027752) (lf 10134659219) (lf 10134659219)) (lf 8707709974640019669132) (lf 6241853461) (lf 140203773386943)) (node (node (lf 7969714099905612644488) (lf 1695816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3825508373) (lf 123160135155916) (lf 3457321)) (node (lf 35736342732817) (lf 140200686117047) (lf 131407277777095) (lf 3277149))) (node (node (node (lf 42334217674757) (lf 1106044) (lf 42334217674757) (lf 42334217674757)) (lf 89462576903014139050622984) (lf 7315497029) (lf 70926084202577)) (node (node (lf 237589) (lf 13087719478) (lf 237589) (lf 237589)) (lf 12819226795) (lf 122610110881943) (lf 3285391)) (node (node (lf 120407060603027) (lf 123159664394326) (lf 120407060603027) (lf 120407060603027)) (lf 12752183462) (lf 140202699579551) (lf 3359031)) (node (lf 123705863938201) (lf 70922862583841) (lf 7584161833) (lf 3359079))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdca4cec31d0809 0x94c1c785d50d62 0x268621584e2933f 0x99c14c49a39232) (w 0x7cc05649a58c0e 0xe8c16e41f38406 0x20bc3b849a7876a 0x20e43ba49a98e46)) (q (w 0x130c1a3869c9357 0x26be36386d6935b 0x9ca4d8c7090eed 0x26ce14c829b043a) (w 0x1ee24dac4710ac5 0x2c23386f91056 0x26e641c87c8936f 0x1e8a4ddc50d12c1))) (q (q (w 0xd341b147a38e1e 0x43c08c89ba937b 0x26ee388877f06ea 0x1de44dfc8190ff1) (w 0x1be24e1c5c71383 0x1c7c37cc00b0df6 0x24641f489008df7 0x1c924e2c34f069a)) (q (w 0x2c04e86f71062 0x2726416879c938f 0xa6c4e5c0cf0d3d 0x273e421877e939b) (w 0x210c3ff49d18f32 0x169a4eac7f313a7 0x22d40f989d78986 0x257c2a5855512c6)))) (q (q (q (w 0x20da4ecc53f10ce 0x27763cd89db9072 0x101a4efc4070db2 0x79c4ef49e193ba) (w 0xb7410f82b493bf 0x16406b421f85c2 0x87e1dd821e93c7 0x182c467831511d6)) (q (w 0x1e6c201830b0d3e 0x25824f2c4c3125e 0x143c29184e50996 0x27a61a7836293cf) (w 0x3d44f287070eea 0x16a24f2c8b51232 0x27924f5c2090a52 0x12542ae88b503b6))) (q (q (w 0x27b649783950926 0x1d244f3870f0fa1 0x1ec062818f0b52 0x27be4f5889501ea) (w 0x279c4f8c70d0f9d 0x1a4436d86c1107e 0x246436389e50c52 0x24bc0ed839512d2)) (q (w 0x20ea4f2c8b501ea 0x1b6c1b189f39362 0x27bc4f249f5869e 0x11cc2ad88b503b6) (w 0x22544af894313da 0x279649784c313d6 0x233c391830f0139 0x1a7c38d860b0dea))))) (q (q (q (q (w 0xae42428629010a 0x63c36d81170046 0x20ec0a3814b0806 0x1c2439c879b0e8e) (w 0x279c3e487cb0e0e 0x148c45a896101ea 0x74406881f30a1e 0xe544f289d70b46)) (q (w 0x219426189eb112a 0x2bc433895f12ba 0x25a449789190d8e 0x1d1e1ca84068573) (w 0x149c4b049e583ce 0x182c1c988ce93cf 0x1adc26586b493db 0x149c4b085ad069e))) (q (q (w 0x8dc1b049ef8d82 0x27b44fcc34f13ef 0x22544f7860b119e 0x20743cd877713ca) (w 0x20ec38887070e12 0x1bbc36c8835106e 0x1b1c4ec82b912c6 0xfc44978919015a)) (q (w 0x1b941e083df07d2 0x219c4af86630cd2 0x25a4370866512ca 0x27661a683728573) (w 0x1754401870b0f0a 0x182c46785ad04a6 0x1b724f2c3c10d72 0xd8427189ed8b86)))) (q (q (q (w 0x27ee3b987c7106a 0x2b41a380750531 0x233c363891907da 0xdcc4cf86b5049a) (w 0x1c443bf87ff103a 0x132c377854b13f6 0x25844b185ad069a 0x1b0428785270a52)) (q (w 0xf0435c886712be 0x1c443b989f68fff 0x267e12983730efe 0xd8a3ffc9e50ffd) (w 0x26ec3b989e581f6 0x1ae43ff8895069a 0x267a3ffc3890782 0x22524cfc6b90716))) (q (q (w 0x207c1b189ef01f6 0x1e0438887070ee6 0x46444a47078efe 0xa64286807512c2) (w 0xdcc1ba824d021e 0x257c4a184470e0e 0xd544b286b910ce 0x1c4603a89b28e0f)) (q (w 0x182c383838d112a 0x1b1c1aa899f119e 0xf6405689190692 0xf043ff892f07c6) (w 0x111c33486570dca 0x2594433895f1286 0x24044b486e10cca 0x1c4405642b98572)))))) (q (q (q (q (q (w 0x2b2383c3e3068a 0x2b2388c1f9041a 0x884139477f8402 0x267e11e83608fff) (w 0x2b24d9c22f06c1 0x1c1439649bb840e 0x22c1704705813a 0x27be0bd83a88e5b)) (q (w 0x1b4391882f0e25 0x7d420b4713813a 0x207435a49fb868a 0x1c1e1ef870693fb) (w 0x1c1c4fd89bb082d 0x17d446749bb868a 0x2594433895f1376 0x17d44b2495f8bde))) (q (q (w 0x27fe112829a9377 0x138c500c9f10ef5 0x1ab42df85bd06c2 0x138a2dec6d90dba) (w 0x1ddc3e583610b82 0x16f62de883b0e12 0x20742dfc8431069 0x1b1c40ec6b50db2)) (q (w 0xe2448083e91232 0x1bbc2a589c50b7a 0x258c26585ad0d6e 0x143c293852912c2) (w 0x257c49786c10dca 0x1b8433289650cd2 0xae615c85ef12d2 0x1ce24afc3df0dc9)))) (q (q (q (w 0x1dd63ba89c59072 0x1c3c3be4a038292 0x281613385ea8efb 0x16523c1c82d0f05) (w 0x1e22503c54d03c2 0x276c40947898e1e 0x282e41c87ea9413 0x283e2ca8a0d906e)) (q (w 0x1e843f7c7f10fdd 0x284e4ee840a9423 0x28560b4810f01c9 0x285e1e085650dc9) (w 0x28561ba8a15073d 0xdfc1c181cb0271 0x286e0e686e49433 0x1eda50ec4710ac1))) (q (q (w 0x27423387251062 0x288632d8659143f 0x1d62511c1c90309 0x15dc3704a25939e) (w 0x245c42d801e944f 0x1fde41687f6922f 0x1d8a514c3370521 0x26ac3cd47639062)) (q (w 0x23941a288f29457 0xcdc19d893a945b 0x282c3e44a2d945a 0x1ddc416876a9417) (w 0x1da641c8768945f 0x1b6a3a0c8310e81 0x132c2734a318aaa 0x63e2a8818e9467))))) (q (q (q (q (w 0x92251ac3d90751 0x28de14d8299043a 0x204c51cc8390fe9 0x28f634785cd1477) (w 0x1db251fc3310159 0x290641e876d9032 0x1de23a4c70f0e91 0x98c14c4a438e16)) (q (w 0xf6c1be4a458662 0x29260e080ac948f 0x97c1be4a4b85f2 0x291e1318a46949b) (w 0x293e3fc88190f99 0x1722528c3d70159 0xf7c3714a539382 0x82c294816494ab))) (q (q (w 0x296612f838294af 0x1b5a52dc8191079 0x1b6252ec2c11482 0x172252fc4e90d56) (w 0x1b1c36c4a6193aa 0x29964ea85d894c7 0xa6a533c6650dc5 0x28ac1b44a698676)) (q (w 0x28ac2054a6b8816 0x29be17f80ac94db 0x139a538ca0106cd 0x98c0564a739402) (w 0x29de1e9838094eb 0x29e6375854b0b31 0x29ee14c821d0535 0x29f61f083e30159)))) (q (q (q (w 0xf742074a7f8826 0xb0430a82aa9503 0x7f40ae4a838576 0x2a1e1f48380950b) (w 0x2b2544c5ad12c9 0x7045374a8b8656 0x7060de83a9075a 0xea2528c3d514a1)) (q (w 0xeb2537c17b07ce 0x9041484a8d855e 0x2a462bb86e4951f 0x2a4e1f583ed0159) (w 0x119a54ac3e5074d 0x28ec34747b78f6e 0x2a660be80e4952f 0x2a5254dc205082d))) (q (q (w 0x29bc0564a95855a 0x1ab436c4a95952a 0x2a3e19b8a8e953b 0x1c3441d87cf14bd) (w 0x1c363bb877b0e12 0x20ec3e5c82d0f95 0x1acc36c84e914bf 0x2a7e38683670d5a)) (q (w 0x2a8618282fb0531 0x2a8e0fe81ff126d 0xd8254fc54b153d 0x2a9e2e48aa59382) (w 0x139a554c6a90d5a 0x3ec28f83630d66 0x116c05d84589557 0x2abe26584f4955b))))))) (q (q (q (q (q (q (w 0x2ac630886170b89 0x2ace13c821304b1 0x19d41838301074d 0x27cc36b4ab58c42) (w 0x2ae61a78367156f 0x2aee19284b70d1d 0x171a55ec8310ded 0xd3c1b04abf8b5a)) (q (w 0x1bd43da84669583 0x34417d80ac8deb 0x2b0e26185a88f6b 0x2b161a483350159) (w 0x1e2a199c3330159 0x4ac05645bf8b7e 0x70c06880ac958f 0x1ca440687909593))) (q (q (w 0x105a565c09d07a2 0x92a566c2070686 0xea2122c2450022 0x210c3e9424b87a6) (w 0x2b3e07d83688fa7 0x2b4620b857b1589 0x2b4e12985fb0505 0x2b562fa82530501)) (q (w 0x171c56bc6a90dad 0x1fd63fa883715b3 0x20de025804d06ed 0xf0c36b89dd0809) (w 0xf8c3bf49dd8d8e 0x1dfe1db84110832 0x8dc47886091185 0x17142e685ad047a)))) (q (q (q (w 0x94c1b94adb8bde 0x4bc1c14add8d72 0x2b861a789b295bf 0x1fe436d86a90b8d) (w 0x1de4384870b1076 0x272439d47098eee 0x1cf63f8873c8eef 0x272612883cd06e5)) (q (w 0x1eea571c24d0bb1 0xa1a37fc4670dfe 0x97c1bf42318462 0x54e0a982908f77) (w 0xd92572c0fb09cd 0x4bc1c04ae7844a 0x2bae033814a95d3 0x7745754aed8a3e))) (q (q (w 0x2bbe21584ea95d7 0x2bba578c42b1465 0x1abc2734af38a36 0x15345794af58b92) (w 0x51a57cc0ff15ef 0x173257dc51d03ce 0x51a57ec42b0bfa 0x4bc285458b8b16)) (q (w 0x2c062d685c495ff 0x1d6a581c4cb09c5 0x2c1e2e68b059472 0x119a4e2c9c50f91) (w 0x12c42cc47b98f72 0x2c2e50885989613 0x1d72575c0f515d5 0x99c1bf475d905a))))) (q (q (q (q (w 0x1c2e385875e961b 0xd9a587c1c9030d 0x1dd40a54b119382 0x1c96392809c9627) (w 0x1cfa58ac395127d 0x20b439d470f8e1e 0x1cfe31b86d68e77 0x1b543fcca5b0ff1)) (q (w 0x2c5e3fc85c494b7 0x26a404e4b198dae 0x2b2193c3271353 0x176258dc33d065a) (w 0x5ec1d24b1d887a 0xdd21ebc3d7074b 0x1a3a58fc1190d76 0x2c8e36b8b219412))) (q (q (w 0x182c592c6371331 0x2ca63fb85c4964f 0x1b6c595ca5f09c9 0x1d7e521875e965b) (w 0xd94521c6b309c9 0x2c062158b00965f 0xe0a598c39506d1 0x20e43d64b33849a)) (q (w 0xd923e4c7c908b6 0x2cde11b8b35869a 0x2ce608a8111138d 0x139259dc34d06c1) (w 0x274458f4b3d8d56 0x2cfe2a584e493a3 0x2d062d985b5136d 0x139c5a1ca4f0b89)))) (q (q (q (w 0x2d1626585130856 0x1b6c5a3c7f90b8d 0x16625a4c6ad0d62 0x297c36c4b4b8fda) (w 0x29225a7cb3f169b 0x29261c183810606 0xd8a5a8c34d06ed 0x1fd25a9c14b0eea)) (q (w 0x2c142e347f59072 0x2d562d685f515aa 0xa1a5abc24d070d 0x2d4a5acc2370bfe) (w 0x119a5adc51d01f6 0x182c36047bf8f7e 0x2d7e50084e496bb 0x274c3ac4b6186c6))) (q (q (w 0x2d96291850896c7 0x2d9e4c386bb1221 0x2da64ca86b91221 0x116427887d30f55) (w 0x2db62fb843d16d7 0x1b725b7c6650bc9 0x1f3e3e787f1107e 0x132c288854b09c6)) (q (w 0x1c5a5b8c6370dd6 0x18dc36e47179056 0x2dd608784f696e7 0x24ec5b8842b125d) (w 0x1bcc0054b71926e 0x7ec0d446f3905e 0x159c2784b778116 0xd3c1b34b7989a2)))))) (q (q (q (q (q (w 0x99433385e696f7 0x984157822296fb 0xabc16b4b7f8482 0x18941594b818482) (w 0x1acc1ad84e69707 0x2e1e33286e0970b 0x2e2635386a516c1 0x2e2e132866f0bcd)) (q (w 0x157a5c6c4b10d1d 0x132c27b4b8f88e2 0x2e4e1a180ac9723 0x2e5636c86ab09c5) (w 0x1a725cbc3b30751 0x26d25ccc4a90946 0x1d406b49b588da 0xfbc1f880ac9737))) (q (q (w 0x28fe1a18a3e973b 0x2e7e53e857b0dcd 0x26ca5d0c5770a09 0x1c241b04ba3869a) (w 0xf6c0564ba59692 0x43c27a4ba787ba 0x2eae0e580ac9753 0xdfa1ebc3b307ad)) (q (w 0x4ac53a4bad84c6 0x139253ac38106fe 0x4a42844baf8996 0x1abc26d85c89763) (w 0x2ed63af82809767 0x192c34d4bb786ca 0xf6420a4bb98cc6 0x10e25dec3b11777)))) (q (q (q (w 0x3fc46044398846 0x2f06326869a977f 0xea25e1c08b0341 0xd3456e4bc58a72) (w 0x2f26249855e978f 0x141a394c80d0e51 0xfda5e5c12d0af2 0x1d2a5e6c0a30142)) (q (w 0x13c23a5c723105e 0x272224c5910892 0x27bc562474b8e96 0x138a4f7c3d90766) (w 0x2f462158bcf9766 0x27be1d989ef1775 0x1a6a311c623074d 0x221a5ddc4890926))) (q (q (w 0xac41d34bd3846e 0xdf25ebc3b517ab 0x2b45ecc05300aa 0x2f76097850697b7) (w 0xb72595cb2b0db1 0xd8a5efc493092a 0x14dc3724a439486 0xdfc131871097c3)) (q (w 0x2f9609a838097c7 0xb5a5f3c83b0db1 0xabc1d343a38746 0xd0419780ac97d3) (w 0x27f642189fc865f 0x171a5f5c1330701 0x3445254bed8d62 0x1e2e421878a9497))))) (q (q (q (q (w 0x1ba25f7c39f0ee6 0x1d45474bf18aca 0x2fce215845a951f 0x2a5fac0710521) (w 0x8d437c46f78dee 0x1cc25fbc35306a2 0x27255ec00b157a 0x46427a47298e52)) (q (w 0x15dc2d24bf98996 0x2ff61ef841697f7 0x17525ffcb3d0db1 0xc045c14c018b5a) (w 0x111e21284469707 0x111233cc4a90cf1 0x129c2c04445884a 0x161625385848b03))) (q (q (w 0x19d233bc4a90ced 0x12a433846758952 0x10de21184368ce3 0x160a21ac4230869) (w 0x1541394583894e 0x9b602a826c84e7 0x9ba339c4a90ce5 0x154138426f80aa)) (q (w 0x1ffe17e87fe84e3 0x4ea09bc053026d 0x14c09c413b80a6 0x131625184c48273) (w 0x1322263c4a3098d 0x14403b44a38946 0x1e6028807880ef 0x1ed2264c4a71591)))) (q (q (q (w 0x181c5be47b58952 0x48e02581229593 0x12e2092c04b0249 0x13c21f44b98936) (w 0x11060278440887f 0x1a2221c04f0885 0x12403540698092 0x1b6024806c80d7)) (q (w 0x15c22b7c49f0add 0x128432f4571893e 0x12ee24d84ba8cbf 0x96a32ec4a10cb9) (w 0x12c090425b809a 0x96602682588243 0x2aca12ec04d04b9 0xf4c5cb4ab38092))) (q (q (w 0x2aee3788aba96fb 0x1c4a5cbc51517f1 0x2ac0e047138092 0x7062548ab48157) (w 0x2d0255ac51b15d5 0x12c59c4aeb8842 0x2d0635b8b6c9673 0x2a224c5170891)) (q (w 0x1bf400547038e06 0x2e380800a8dfb 0x272380c7270139 0x1cac04e47238e46) (w 0x37639780dc813b 0x119a10dc7510435 0x1f7429a44678f7a 0x187e404861e8a6b)))))))) (q (q (q (q (q (q (q (w 0x1ad2393c81f0d69 0x209c35a472b9042 0x1d4641286b48e5f 0x1af235ac8230d69) (w 0x20cc36546bd9052 0x37642180dc8d97 0x187a10dc8430435 0x20643d7461f9086)) (q (w 0x1ef640c88028f5f 0x1ec23eec819102d 0x1fc43ec47b18fe2 0x14d63f885348fb3) (w 0x1c9a3c6c8390f19 0x20b439547279072 0x1dbe3d2876e8e57 0x1f823b0c7a50ec1))) (q (q (w 0x20bc39147a5905e 0x1c76418871c8e47 0x1eda37bc8310ded 0x20ac3d347b79062) (w 0x1cce41587328f4f 0x1af23a9c82b0ea5 0x203437e46bd9056 0x1c663f387188dfb)) (q (w 0x272005c7e70015 0x1f9c233409d8fce 0x1c863cb872088cf 0x1d5a3a2c7970e89) (w 0x1e5c3ca47578f2e 0x1c0e3cb87028f2b 0x7a211c423003d 0x109400f446988d2)))) (q (q (q (w 0x11be237801e884b 0x7a3cbc943003d 0x233400f47e191d2 0x1fc64ad801e8fcf) (w 0x7a401c8b3003d 0x251c00f4809929e 0x205e496801e901b 0x7a40cc8ff003d)) (q (w 0x255c00f481f9126 0x208e4a5801e9043 0x11ca00fc953003d 0x4c239401b8036) (w 0x7600e84728027 0x10fa239c86308e5 0x1074220443f883a 0x110e20e84428883))) (q (q (w 0x110221fc49d087d 0x12742214441893a 0x111e25284468887 0x1ffa222c4a50889) (w 0x15c21244a580aa 0x11ce4358472884b 0x1f823cbc8670f2d 0x213c3f347e190a6)) (q (w 0x1fc644187f08fcf 0x20223ffc84b1005 0x21bc406480390ee 0x203642f88169013) (w 0x207a40bc8571031 0x21fc4104819908e 0x20864398822903f 0x2e5a00fc87b003d))))) (q (q (q (q (w 0x29405548238d76 0x20963638ab88157 0x2f12413c3b51529 0xf843834829876a) (w 0x7400982468e0f 0x20ae16e82d70c96 0x20b637c86430f71 0x229a417c34d06e9)) (q (w 0x14e41d64831846e 0x29441d280ac9067 0x20e631b88da874b 0x27f2421c5b113f9) (w 0xcf41d2484b8b5e 0x35a1d2c3b1065a 0xfa41d3486380e2 0x5ec1f383aa90d7))) (q (q (w 0xd441a986f887cf 0x22ce0c08b7c9127 0xb3e16782cd0089 0x1e02466c3e9075d) (w 0x20bc1b188e99356 0x5f41d448ff869a 0x250e5ea801a925b 0x2f6a4a3c337081d)) (q (w 0x189a4a5c3390656 0x1c143f4494f8cd6 0x255e1da872c92a7 0x287a4adc4c30d3d) (w 0x16aa54ac3130c5a 0x21c44e34ab98986 0xb5a5b6c94912de 0x4ea5bec3b50116)))) (q (q (q (w 0xa1a5cbc1c501c6 0x1ddc0a54bc58466 0x2fe6310867497b7 0x2052601c31d0d1d) (w 0xc64347475d8eba 0x301e1278b38980b 0x285e58f8a171045 0xaa2603c251180d)) (q (w 0x2fca154c00b0eca 0x12bc50f4bf38c02 0x302e31d8afc9813 0x30363cd89ab1365) (w 0x2fea607c4cf09c9 0x180c1434bfb8a46 0x7940a54c1180ce 0x23a41b241e580c2))) (q (q (w 0x18042158af49827 0x208c2c584e4982b 0x305e2d685d88b17 0x1f4c39e89f10b15) (w 0x132c28e87730ef6 0x13f4370458b8232 0x110260dc5e51833 0x1efa60ec7010f4e)) (q (w 0x172260fc5410a92 0x12c451e4c218856 0x26da51ec3190c76 0x30960788c238202) (w 0x147407a854d09c9 0x30a651d8686984f 0x205a615c7d30e6d 0x241400e80130036)))))) (q (q (q (q (q (w 0x30b606f8138902f 0x522617c6210ce5 0x8cc2e34c31821e 0x1ce44dc8af29867) (w 0x30de4df85c8986b 0x30ee2158c398f9a 0x2ad261eca390f59 0x2ad607a854d186a)) (q (w 0x30d625d86f50f81 0x30fe2d685f50b8d 0x1de2620c22f14d5 0x29b44f44c438f7a) (w 0xbc2408082988b 0x1d7c1434c4795ca 0x12c02481489893 0x2b3c3ba8aec9897))) (q (q (w 0x313628f8c1495db 0x313e126810f070d 0x106420983dd1635 0xa9437a871a98a3) (w 0xa9616082bd0106 0x314e126810f0705 0x27c41b286b315c9 0x17243fe87fb0efa)) (q (w 0x315e515836098ab 0x316605480a10695 0x316e266854109c9 0x317631585af0b8d) (w 0xdfa12ec75304b9 0x313c0a44c5f849a 0x8dc6264285850a 0x6c3f34c4d81f6)))) (q (q (q (w 0x1ee2630c013003a 0x234c6304c638c72 0x173421887b691a7 0x10cc37b4c6198ba) (w 0x2ecc4fe4c6589ce 0x27f2633c2290b62 0x7b2634c41f0842 0x2af409241ed8e96)) (q (w 0x31ae07d89e8824b 0x14be266852f09c9 0x31b618783c50809 0x31be20f841b09cd) (w 0x156637f87df0ab1 0x1f7e272847d09cd 0x127c2cb4c718f6e 0xd644214c738936))) (q (q (w 0x1a32421c7bf0e06 0x23f263ac49b0942 0x156263bcc6906aa 0x14be29784e50fbe) (w 0x52a2acc1e1080d 0x2d5a63cc06103c6 0x8a42e34b578782 0x31f644987b898f7)) (q (w 0x175263fc3c10dc5 0x12f42d34c81849a 0xc5e18b82869907 0x74009801b103d) (w 0x18e43db497992f2 0xdd2630cc5d18c2 0x24c24c43cf879e 0x321e0f18700990b))))) (q (q (q (q (w 0x301e1b98c0706e9 0x174a02dc05b0461 0x78c62242318cb2 0x312c6378a1e988b) (w 0x31ee2d88c7a9913 0x138a645c83710a9 0xe02646c41f0836 0x78c2054c8f87be)) (q (w 0x287a649c31f1923 0x287a64ac8711292 0x138a64bc88112b2 0x89c37b4c99899a) (w 0x8e457a4c9b8e4a 0x327651c89b90866 0x154c0eb82f5143d 0x102c20286c30d8a))) (q (q (w 0x327e64986d70dba 0x32863dc85b10df1 0x1762651c6630dc1 0x4541e74ca58d5e) (w 0xd544e443cf86aa 0x101c0d6839e9393 0x6e42ca4ca7878e 0x16bc6194ca9835e)) (q (w 0x32b626784e69957 0x327e1908c9f0d0d 0x3252396c33d0e59 0x1f2c2714c9592de) (w 0x1f2c2754caf9076 0x152c4ef4cb19076 0x32ce28e8b3e93bf 0x106265ac3df0825)))) (q (q (q (w 0x12bc5104cb7867a 0x28863478687096e 0x5ae0b581d30315 0x1f320e9c515175d) (w 0x1f245724cb98f5e 0x147c20e841f0836 0x152c65886d48f93 0x14545194cbb8a3a)) (q (w 0x23bc1db88b89467 0x32fe3ec8786997b 0x13342a28caf0db1 0x5cc3a287be9983) (w 0x18561ce839f0c2a 0x1d162e286af09c5 0x30ca661c42b0c02 0x27cc5314c338c8a))) (q (q (w 0x319c11c8702998b 0x1a942678bb30f7e 0x138c32186310d66 0x18045798cc31982) (w 0x1fdc3e588350856 0x146c2a586d91076 0x330e4f9836098cf 0x331e31b82370dae)) (q (w 0x332636b8a090d09 0x332e4df883d0dad 0x1052666cc330c8a 0x174a667c33f076e) (w 0x20ec64f4cd18cae 0x26ac4d887dd0f36 0x18dc11b8acf0ef2 0x28243434c9f8732))))))) (q (q (q (q (q (q (w 0x26fc41e86dc9413 0x19b633686e299a7 0x2f02509ca130db9 0x2d525e0c3410982) (w 0x335611983190c76 0x15ac37c811b155d 0x271a08dca1f0f72 0x1c0208bc1170226)) (q (w 0x26da2b6c7b90ada 0x32aa66bc4d109a6 0x9ac5634cab8c66 0x2b1e5d3837f0702) (w 0x266a66cc7bd0f09 0x1594378893d12be 0x282c4cb85930b32 0x1594283898499b7))) (q (q (w 0x51c2c9810f0232 0x1f443e5870f0fda 0x25a422384b115e6 0x21fc3058609132e) (w 0x25a2283c38d0a3a 0x141c46e8ab5956a 0x7742a686bf071a 0x309a283c0f5131a)) (q (w 0x274c4dc85d50d4a 0x195c0a387370e72 0xdfc52a810f049a 0x24f44cd83df0702) (w 0x77428e80f50de2 0x2ad655a898c8e6f 0x16b43e587371695 0x25a44c984b115e6)))) (q (q (q (w 0x23743058609132e 0x147407a85ef156a 0x243c4c6854d03ba 0x336c57947378a0e) (w 0x237255ac67b0962 0x2ad44b44b4b872e 0x15340ee851d01ea 0x141e283890f131a)) (q (w 0x141c4cb860b1695 0x8dc62a45078e6e 0x147c07a83970e6f 0x23744b485ad0856) (w 0x17bc302860b1326 0x309e4e08ace9697 0x29cc1b24c558b92 0x1cdc35886af19b7))) (q (q (w 0x10ac39bc397046e 0x3d42f789690a3e 0x326e11a8c9a99bb 0x2aae4d589b91555) (w 0x1ebc2e9867d08b1 0x28cc3e387cd13a6 0x147c35b843d168a 0x2e8233ec42b0b5a)) (q (w 0x2f8c20b4cdf8a46 0x51c555873897c7 0x147c07a81db072a 0x261466f899a99c3) (w 0x25a44c984470cfa 0x265c66e88dd0c12 0x21fc07a85071696 0xd1c19945078bde))))) (q (q (q (q (w 0x2d2e11082b28667 0x32fe58f8cbf1045 0x33764968be9103d 0x336e013802919b5) (w 0x2b92671c23f06c9 0x26ac4dc83650066 0x3dc66d814b0e72 0x2d2e17e8b4a99b7)) (q (w 0x29ac205802717b5 0x293c2e64a6b81ee 0x2f6e215860115e6 0x1b8a672c39311a5) (w 0x31aa673c303060a 0x33a61ca84071456 0x2d6e0f3839516b5 0x2cfc675ca0106c5))) (q (q (w 0x33b60ec8406967f 0x1cac41d4cef8796 0xe9c1d9818499e3 0x33443704cf3875e) (w 0x33de3ec880499eb 0x33e627a8c2b028d 0x33ee27486af0b91 0x132c48c85131345)) (q (w 0x33fe4fe877299fb 0x76c27289c5028d 0x1cde07d8736938b 0x2232680cafd1231) (w 0x12ac0a085a30a52 0x13c422c845b0aca 0x1fec3e987b109ee 0x10ac5a285c50fe6)))) (q (q (q (w 0x10f435b84cb0b5a 0x1d7c60841418a26 0x341652784e29a07 0x10ac29f8d078b8a) (w 0x16b426585130282 0x342607d88fe8283 0x2b6a0a0c5f30281 0x1f643bd4d0b937e)) (q (w 0x343e4dc87d49a1b 0xd0c20c4d1189e2 0x43268ac2011a27 0x2bca083c107001e) (w 0x9e42ec410d9402 0x1ebc3de85c908b6 0x345e3ea87d71472 0x139268cc2f51595))) (q (q (w 0xd344fb4d1b9372 0x347e31d86869a3b 0x3fc2058a2b06c5 0x180c3464d2183c2) (w 0x15943704d238962 0x17cc2d68d169a4b 0x30fe11b8c3e9a2f 0x2b2a576c0fb15d9)) (q (w 0x1abc2e54d2785de 0x302625b8c089a53 0xa42695c6af0ba5 0x18ac6314d2d8616) (w 0x174c4e987aa98c7 0x132c2784d2f88b2 0x282e50584e29a63 0x1c8c699c71b0105)))))) (q (q (q (q (q (w 0x34de50885969a6b 0x104269cc4b10b2d 0xf7c0f88d3b9636 0x170c36d4d3d996a) (w 0x1f1c41a836709d2 0x34fe39789fd0efa 0x1b726a0ccf709f1 0x3640904d438a96)) (q (w 0x29e43f787fa9a8b 0x351e31b84b11602 0x117a68dcd1b0fd5 0x283c36c4cb99972) (w 0x132c2a58b4e941f 0xda45fb8362969f 0x352636186d697ef 0x352e1898a95143e))) (q (q (w 0x1a326a4c62d1a91 0xda26a6c5f90cb6 0x8dc1404d4f94e6 0x2aa46654d518bfe) (w 0x354e1c982370b9a 0x249c2a584cb1345 0x152c37586370f9e 0x16b461d4d55924e)) (q (w 0x248c48c8cfd046e 0x30ee3058605118e 0x249c2a58d55124a 0x17bc61d4d558bde) (w 0x5060a089229877 0x268a6abc6091232 0x8dc68087fb13e2 0x249431b8d57118e)))) (q (q (q (w 0x132c36089271876 0x356607381669877 0x2b942738059111a 0x27c448c842b08be) (w 0x8dc68087fb0f62 0x17bc31b8d57118e 0x16ac25584cb0d82 0x249c2aa88ad040a)) (q (w 0x2a6a680cc3b0a7e 0x249434a84c3174e 0x22b410285ab1a02 0x248461d853f0aaa) (w 0x249c48e885b1aaa 0x320261dc9130d82 0x29541bf8c818cae 0x144c48c4d0187be))) (q (q (w 0x147c39b4c3b9876 0x111c2158aff111a 0x182c463885b1232 0x351a6aac6c10bde) (w 0xa3448c841703a2 0x355428e89250c1a 0x4bc2f0888d1246 0x2a441c0837f1242)) (q (w 0x247c49483df14aa 0x17bc49389131876 0x2e8448f4c3b8d82 0x24844948d571ab7) (w 0x2c043fb883b1a86 0x17bc42d8919088e 0x1bb431b89230d82 0x1b04492860d124e))))) (q (q (q (q (w 0x2b8c1c14d439876 0x2e443f9810f13a6 0x144c21e85c91a2e 0x247c11b842b0d6e) (w 0x182c6aa88c71232 0x17bc49185ad1a86 0x10ac6a94ae38d82 0x231c48c86370dda)) (q (w 0x2b8c3028609124a 0x249c36085ef1876 0x26fc626891895c7 0x2b3c3bd877913e2) (w 0x17fc64f4c3b846e 0x13fc1c04c4d8dda 0x350e1ef8c9f8dca 0x35562c3852b1252))) (q (q (w 0xf7c372859f15a1 0x3554490892915a3 0x4f4571891d10b6 0x176417981169aab) (w 0x10f42fd82350ba6 0x195c12685dc822f 0x45c46389ad0706 0x246c21e8b91021e)) (q (w 0x1f4c2878859122a 0x2b8c291891f13a6 0x2dbc4914117815e 0x1b945ce81171abb) (w 0x357208bc91d10b6 0x45c2b284f1087a 0xd44291891f088a 0x24a435386b10d66)))) (q (q (q (w 0x1bbc59889e51242 0x216c6aa8913072a 0x3ec571850f124e 0x1df43e387d31232) (w 0xe5c61d41178fa2 0x30ee30588c7123b 0x24826aec42b0e6d 0x13ac48f854b0a46)) (q (w 0x357e28789271466 0x2b8c61d81170856 0x246208bc91901f6 0x1ee261dcd5f0856) (w 0x1ab444986d70c62 0x20ec5988363047e 0x357c3e887cb0efa 0x15142a989190856))) (q (q (w 0x249c42c89151236 0x2d7a6afc39501f6 0x2a7436c89e50d56 0x1f2c5214b5f81f6) (w 0x2d7c420883b0efa 0xe546af8b5f81f6 0x249c08b8d551226 0x24a208bcae30a1e)) (q (w 0x16b4491891396de 0x10ac11b86010b92 0x8b4179811a9aab 0x17643218631047e) (w 0x17245bc8aad0ba6 0x16b435b843d1602 0x231a08dc42b0be6 0x248c3028a051aaa))))))))) (q (q (q (q (q (q (q (q (w 0x274c3d789bf0236 0x268c3e387cd0fa6 0x111449084cb0a96 0x149c2948919123e) (w 0x245448d8117111a 0x143c493885b10b2 0x1aa436a411795c6 0x1f2c4df883b0b8a)) (q (w 0x152c37589a30f9a 0x268e21585fd0c6e 0x5046aac6091409 0x14a44468d5d118e) (w 0x111426589a31242 0x2b8c287885b123e 0x24942fe89270c6e 0x1aac65d4141822e))) (q (q (w 0x248407d86eb1346 0x5042938523111a 0x18dc571850f0856 0x24644938117124a) (w 0x50659086dc822f 0x8040f88ba71a75 0x2c860df838095c7 0x2afa69dc69314a9)) (q (w 0xd8255fc637046e 0x26ac51c8bed97da 0x18dc11b8b590eb6 0xd8407b88929abf) (w 0x152c67e4d619662 0x359618c81409ac7 0xf7c52a85e106fd 0x33d62b28cf49acf)))) (q (q (q (w 0x17646b4c7bd0f99 0x2daa67ec5ad19fa 0x16ac2b284ab0856 0x45c47c86bb0b4a) (w 0x14a40ff85130996 0x152c2aa8921115a 0x10f42fd89270a7e 0x23e435d8cfc9ad7)) (q (w 0x7a42054cfd822e 0x35ac67e4d6d863e 0x23e412985fb087a 0x18144894cfd822e) (w 0x248426589a3124a 0x1114493850f0a52 0x1b02489c85b09da 0x1df468e4d6b8c0a))) (q (q (w 0x8dc57e87fd1adf 0x181449286370716 0x33f449189130d82 0x33f608b88f9124e) (w 0x23e46b7c38b1add 0x18144914d71822e 0x172431b85ad124a 0x10ac6b887fd0b9a)) (q (w 0x249c36085ef046e 0x33f667e891f0a4e 0x33bc1e481e9143d 0x319a6b8c4050816) (w 0x180411b842b1552 0x33f667e888c98cf 0x94c569844b0bb1 0x26e42714d738d72))))) (q (q (q (q (w 0xd826bbc8011aeb 0x1ee213bc37304ee 0x1b6436b84830a86 0x35ee36286d89af3) (w 0x14a448f8d631241 0x1b026b1c9270a4e 0x8941494d7d8c12 0x18dc4924d7f849a)) (q (w 0x2c5a6c0c9270c16 0x268c6c1c6dd0d5e 0x10ac2a5851b0dd6 0x356a4d1c5fd0c6e) (w 0x1b043048d57088e 0x18dc4d189210a52 0x248a42dc92710b6 0x274c3d789bf0236))) (q (q (w 0x1f1c3e689130fa6 0x14a46b1891f1242 0x182c360850f0a4e 0x245448d885b124a) (w 0x116208dc92710b2 0x24a242cc5c5187a 0x223467e88c70236 0x216e29386c08237)) (q (w 0x101208dc11b1231 0x1e8c3be878904ee 0x1bda13bc34d071e 0x2e42446c0eb01f2) (w 0x1ae408c8913887a 0x18c411489b6922b 0x246e35984f68453 0x79c28e854b0b29)))) (q (q (q (w 0x268e3028b6e924b 0x1ef41bb86b10bb1 0x1ae43ed87d70f12 0xddc66c85d8987b) (w 0x30f427b86b30d5e 0x1ae408c8519087a 0x33f6263869e987b 0x52248ec91d0235)) (q (w 0x93c4e34d5784f2 0x153c3db424f84a2 0xf843884d5b8a86 0x36163f1856e9ac7) (w 0xc9454ac63d1529 0x3ec50189e49b0f 0x280e28a8119069a 0x36044918b011231))) (q (q (w 0x247446385ef0c12 0x104c26486e49233 0x13261a1833114fa 0x24760f386ef0815) (w 0x2a5450f86490651 0x1b6436e86c30d8a 0x1b5a54ac7230ee2 0xca46c0c6c30c6a)) (q (w 0x150c2a78d4b0f7e 0x1c143918771152a 0x1dc637783c90796 0x26fc48c8c3b0d81) (w 0x27943bd877913e2 0x23e41a6811b01f6 0x23e408d838d022e 0x14fc36d4117822e)))))) (q (q (q (q (q (w 0x138c35586da8237 0x2e7a48cc9db1372 0x2a561a48ac50d26 0x1ed25cfc6a90db5) (w 0xf7c20984111642 0x36260fe84189877 0x179a6c5c1f10159 0x8046c54d8d8cc2)) (q (w 0xb5c32582b49b17 0x8dc2e642b585c2 0x364611686f89b1f 0x364e1b086b10b91) (w 0x1bdc076c0ed06c5 0x3656116823f1126 0x365e17582e70ba9 0x165406081bb0e01))) (q (q (w 0x58a060c2e90b32 0x1b8a6ccc167037e 0x1b5a6cdc66f07c2 0x19141b08d9d8d5a) (w 0x151c6bd4d9f847a 0xe1609583849af7 0xd0c1988ba7015a 0x32862d78ca09b43)) (q (w 0x17126d1c24d0521 0x369e2738da58d5e 0x36a636186310dad 0xdda6d5c3df0821) (w 0x149409b4d579aae 0x20242bb850d0a0a 0x36b600d801d084a 0x36be17f83030445)))) (q (q (q (w 0xd3c3638bef06c1 0xc841c9840497df 0x282e50585909b63 0x276c1b086ad0db5) (w 0x18242f54db39356 0x26e451c8af49b6b 0x10ac2fe868d1026 0xe0c28084448d1b)) (q (w 0x28143608db780ae 0x36ee3048db984ce 0x36f614980cd052d 0x36fe0078019048d) (w 0x370637786f1132d 0x2dc449e4dc3927e 0x18046ae4b71926a 0x15540e94d5d8a3e))) (q (q (w 0x27c441d8bfe9b8b 0x24ba6e3c77b1362 0x23526e4c8cf0726 0x23ea6e5c8d70a22) (w 0x23126e6c3930716 0x373e6e688c90712 0x37461c98397111d 0x37444648395110d)) (q (w 0x374e2f184469ba3 0x37560b0803702c9 0x1b926ebc07902c9 0x1740a54dd98aea) (w 0x71409c40f781ee 0x85417289c69bb7 0x8560f483fb073a 0xb9660486810c3d))))) (q (q (q (q (w 0x111c5d0851b1139 0x223a340c50f112a 0x144444d4ba1871a 0x14544bf4c09913a) (w 0x30266048ddd8a3a 0x377e2d685f10ba9 0xc146f0c6210cf1 0x24326f1c69f0d3a)) (q (w 0x70c3724de5871a 0x379e0568a7d082e 0x37a625484a70dc1 0x23ea6f5c3951019) (w 0x24ca6f6c3951742 0xe344834933872a 0x37c61ca89349bdf 0x24ea6f9c3951279))) (q (q (w 0xe244454df5872a 0x37e653d82729bef 0x171a68dcd1b0b29 0x18dc6fdc5ad0be2) (w 0xe042b28ba89bfb 0x37fe1ef8ba98dca 0xf84700c6690dc5 0x105c1318d8a9c07)) (q (w 0x1b6a702c3df06fe 0xecc32281170d8e 0x379c3bf8d151112 0x1042703c899108e) (w 0x1ab41b34e0987a6 0x383613384469c17 0x383e02880550531 0x38461ec897d14a1)))) (q (q (q (w 0x2422709c38d1221 0xc246c54e15871a 0xc744784309881e 0x1f3c2724e179272) (w 0x45a3e7c0f50aaa 0x153468d4e198d8e 0x286c1c04d1b83c2 0x386e5ce80ad1437)) (q (w 0xd1c1998b9d1435 0x38761ca89389437 0x1be26edc0e31bb5 0x1bac36e4e1f8456) (w 0x388e1ca89369c43 0xa6a652cca509ed 0xce40388e258486 0xa4c01c82989c4f))) (q (q (w 0x18dc6658dfc9c53 0x1b5c35584f69c57 0x200440289db0fb2 0x1adc31b85ad0bb2) (w 0x38be1ca892e9c5b 0x38c613183ef06fd 0x15442cc8a0d0db9 0x24643f54a0d83ba)) (q (w 0x1541c14e3394f2 0x5c6f54e3580a6 0x1b5a6f5c015001a 0xe044ed83e91c32) (w 0x38b42ec810f1002 0x934716c6b70b5a 0x29e250cc6371432 0x1b74200883f0fde))))))) (q (q (q (q (q (q (w 0x2e52200c54b0282 0x10025cac9b913b6 0x2c02200c4b10a36 0x174a669c54b19a6) (w 0x1fcc42c89d30cfe 0x19fe21585ad1602 0x132420c81d11c65 0x152c31b8899108e)) (q (w 0x38cc200888e9c67 0x10ac258851b0dd6 0x228c31b88950bfa 0x3fc65886dc9c67) (w 0xd7c57e4cb18aaa 0x1f2c3fb84eb1c6f 0x38e621586dd1076 0xe0a71dc6ed0c6e))) (q (q (w 0x39c12681a501c6 0x10f450c8b451c5a 0x11146aa889f0b5a 0x38ec29f8bfb1136) (w 0x211c658888503e6 0x22542fe842b1132 0x1bb4719889d0c6e 0xe244458e311146)) (q (w 0x226c304868081c7 0x211c28785130d82 0x358c20c4681912a 0x38c44784c90822) (w 0x211c719889d0d02 0x199413940e39132 0x32c34e829914f6 0x380c20c8de701a6)))) (q (q (q (w 0x286630584c91b56 0x1b5c29186ef1139 0x175421e86a11136 0x1fdc4e9883b0bae) (w 0x17cc2d68b010fe6 0x195c314824d113e 0x1a7434f8299134a 0x182c36080d30196)) (q (w 0x29240df80ac8baf 0x175e44c88470bae 0x17cc2d68cf70ba9 0x227c35b843d1722) (w 0x195c332824d1136 0x1b94371837f09fe 0x32c608786c10a1e 0x3fc29f81a71109))) (q (q (w 0xe7c5bd86db02d2 0x1fdc3c5877d1076 0x18a42e487f30ffa 0x227c34f85f30b5a) (w 0x355411280c3019e 0xa4c14c86c7069e 0xfa41bd81171b6e 0x1b042158cb10782)) (q (w 0x28644478a1b0bae 0x22643058e311c36 0x275c2954cf7908e 0x1b7c329850d0926) (w 0xad434e869f0cc6 0x30e14480c3019e 0x221440c80870341 0x5a407380ff01ca))))) (q (q (q (q (w 0x1e2c3be839f16f6 0x8942e487f30ffa 0x1b1c1a780c30536 0x111c08b85f30b5a) (w 0x97c1e083e9113e 0x33dc1c1838104ce 0x38c450d85d71c36 0x286444783891116)) (q (w 0x38c450860b0d82 0x10ac4518899108e 0x1b7c28640c3912a 0xb4c26186990a56) (w 0x14f2071c29b01ae 0x14340bf852b0ab6 0x2ee436f864d0036 0x38c067869d0d3e))) (q (q (w 0x175c713808b1032 0x111c44783bb0772 0x99c12f83df07d2 0x228c44a83830702) (w 0x182c70d86c11436 0x38e42388991c62 0xa4c14c82d31395 0xf7c1f4837b0772)) (q (w 0x286c70d80e31962 0x225444c88470c16 0x38ac44f40e39c62 0x1bb43638d55044a) (w 0x223c08b8db71b7a 0x1b041ef83e906f6 0x211c44c8e311c36 0x10f433f8e2c82ff)))) (q (q (q (w 0x99c44d889f0d6e 0x1b941bf84ff049a 0x17f4360850f02fe 0x337c44e417f8c6e) (w 0x1adc36b889b0dd6 0x244c44d42b58d42 0x100444e868119be 0xad4680888f0dda)) (q (w 0x1fdc3e989d31076 0x111c2d68b010fe6 0x43c0bf8609113e 0x18dc44a85fd108e) (w 0x228c06180e31142 0x1bb43638cca82ff 0x227c44781171602 0xe0413383df07d2))) (q (q (w 0x17f431b817f0706 0x228c44a80e31142 0xecc08b40e38186 0x1554363888502ff) (w 0x226a15ac6dd0dae 0x1a0466f867f087a 0x20ec15a86eb113a 0x17cc31b8b010fee)) (q (w 0x33444d643bb912a 0x225444d852b087a 0x2be470388848803 0x1004291889d0a96) (w 0x1fdc4e989f11076 0x22542f987f30ff6 0x379c30586c10b5a 0xd1442388991c06)))))) (q (q (q (q (q (w 0x18a411289cc8803 0x379c2008b010b92 0x228430583451c06 0x17cc2d686b90776) (w 0x2264423889f088e 0x11121ddc8950856 0x10065b786651832 0x195c42c86a91991)) (q (w 0x227437084b10dd6 0x10ec222852309fa 0x22542fe850f108e 0x246440945d78c6e) (w 0x12c42a586eb0d0a 0x1fdc71b8da68d03 0x22662fe842b0f96 0x1b6c1db85551109))) (q (q (w 0x171411e86a91112 0x18dc2fe842b15fa 0x3c465089fc9227 0x154c2a286cf0202) (w 0x1fec4f884e309ce 0x20ec15a89130fe6 0x226c35d84cb1132 0x195c340889d19be)) (q (w 0x17f431b85d70bca 0x1b0428784011142 0x2e841a683bb0c12 0x30c071888b0712) (w 0x224444a88a30856 0x30e44b8845108e 0x38e45b83b711d9 0x111c15ac5df0dc1)))) (q (q (q (w 0x337c2bb86c100ae 0x32f407183bb8a46 0x38c40f98bfa8baf 0x37b46f58df1115e) (w 0x244e6f480c3126e 0x175c48cc23d06cd 0xcdc42984c89397 0x385442b871090a7)) (q (w 0x104420c83df07c2 0x272c48c885390a6 0x14fc2a585551226 0x27c45198b8509d6) (w 0x37a43fe87fb0efa 0x30c07d838d072a 0x214e6f488529397 0x24e427684451aa9))) (q (q (w 0x30c6f68deb1226 0x22ac1db88e09227 0x214c2eb8dff139b 0x1bac29f85551226) (w 0x1f1c36b86db0fa6 0x8f435186a90d5e 0x2c0457e85c51b4e 0x3ec44c883b1396)) (q (w 0x17f431b8395071a 0x175e21580c30a3e 0x20ec3e587f70e89 0xf0437248538db6) (w 0x12c43758a0c9227 0x1aac3e749d78a42 0x152c375851d141e 0x38140e88963116a))))) (q (q (q (q (w 0x2b41a1841717c6 0x1b941c08565039a 0xe344808e3107be 0x18dc2eb88671c5e) (w 0x2ad22ebcde90186 0x7444c688bf0a9a 0xd0c20b8be31c0a 0x1b941c081cd015a)) (q (w 0x147c4878e3107be 0x37cc4b4838d01f6 0x30c6f485d710fe 0x1f3e16d83bc8baf) (w 0x167c2bd8b9317f9 0x283e1ef86e5094e 0x10f408c8d410ba5 0x3d433e4ab58d72))) (q (q (w 0x8f45888dfa970b 0x195c6924b118c76 0x2e862e984f91727 0x2bca658c7d90ff5) (w 0x32e621584b11972 0x132c2aa80f51659 0x10441f08d8a9993 0x1f643a84cd18832)) (q (w 0x1bb449b475189ee 0xfa43714cf78dd6 0x2c044ea85d29a03 0x10f44d686290cae) (w 0x256c2f985ad0d6e 0x286c70e8df11c36 0x1b0420085231c62 0x38bc6f58df50c16)))) (q (q (q (w 0x175c06189331bda 0x1b1c07d8b2c9a83 0x18a426581170a7e 0x37bc1ec86df0b4e) (w 0x105c4d684c312b6 0x379c2878ad10a46 0x1b047078de90e22 0x26b630583451c06)) (q (w 0x2f8c507828d0d81 0x25d41ef8e3106fe 0x30c4d68de510f6 0x23ca4d6cd410bae) (w 0x191411280c505b6 0x16b458085c9082e 0x18844e583430be6 0x10ac05689910c4a))) (q (q (w 0x1b940e682670ce6 0x38c41c0837f14aa 0x25d44b383df0a42 0x30c6f2898b10f6) (w 0x9ca1a1c9ad0bae 0x34c14c8a7b17fa 0x105a4bac345019e 0x4dc065850d0dbe)) (q (w 0x4de050801914f6 0xa6416980390491 0x350c09b82730526 0x111c4ba869f0d3a) (w 0x379c200852b1432 0x380c3608e0f1bd2 0x26b41a1860b068a 0x143c4e585c4826f)))))))) (q (q (q (q (q (q (q (w 0x16b471785f30856 0x182c36084011c3a 0xd0e06181371bd6 0x27c42ea86a509c5) (w 0x17243f987fb13a6 0xa6c14c8225049a 0x1a6434f8657019e 0x17cc2d683430c52)) (q (w 0x286c70e854b0856 0x143c2008e311c36 0x37b47178deb1c46 0x26b430586c11266) (w 0x4dc6fa80c3026e 0x265c09bc5d70186 0x13fc29543438bae 0xf7c56886e50702))) (q (q (w 0x37a443f838d121e 0xd0c30586c11be6 0x194a061c0c3026e 0x106433c869905a6) (w 0x130406984710536 0x2e9c6f18583019e 0xe041c18d5507ba 0x1b0427f84fd148e)) (q (w 0x182c1a28e0f1732 0xe0c706850c826f 0x13f66f0869c8687 0xa642f580cf0d3e) (w 0x2e641ed8ba706f6 0x2b22ebc3451c1e 0xdfc6f1826301a6 0x175c09a8d55082e)))) (q (q (q (w 0x14ac09b83430a02 0xd147078b990d82 0x378c1c141378c16 0x2e9c6aa85d70986) (w 0x4dc2918be3088a 0xd147078b990d82 0xe3448741378c16 0x4dc70988a48687)) (q (w 0x34c26341378186 0x140634c869d0916 0x228a2ebc0c31149 0x37dc44743438686) (w 0x72c1bf49339bda 0xdb42ec49758706 0x272e6d48d78935b 0x283e2f985ad1639))) (q (q (w 0x12ce25981e90b31 0x2c5250cc5f3182d 0x175c09b8a1b8186 0xe341cb88c4826f) (w 0x104c1988d8a8baf 0x18ec6fd4ad18822 0xf941bf4b1d847a 0x2f940564b9984c6)) (q (w 0x1dc5224be3974e 0x15c2224be58146 0x2f9401c8292888b 0x291652282630662) (w 0xdfa5f2c24317e9 0x10ac2734bf587a6 0x274c69584f6982f 0x2f43454d2b8fa6))))) (q (q (q (q (w 0x7146794d41817e 0x6540c241c5875e 0xb341d480d70932 0x10c01c82c90586) (w 0x171a164c089001e 0x354a679c5ad0be6 0x152c5af4d638c6e 0x36de377899a9af3)) (q (w 0x378628e86ef1af1 0x1fc2172c68305c9 0x1a0e4be801d0036 0x172261ec5fb1879) (w 0x592217c42f047e 0x378e05080750276 0x30f26f5c9f30db9 0x1fe436d4c3d84a6))) (q (q (w 0x12c42fb84589bdb 0x37ce1e184069be3 0x28626fac2b10759 0x2d744cc4df793a6) (w 0x35d66ba87ac9bff 0xa02703c9fd0fe5 0x39c0b14e0d8ec2 0x139c707c10f00b2)) (q (w 0x1ec44f884f708b6 0x17243f987fb0fa6 0x132c2d685f30856 0x139a70ac513087a) (w 0x144c21585d91ad2 0x35a62d684cb087a 0xd8270ec5290d81 0x15544e2475f8ebe)))) (q (q (q (w 0x2c7c3c4872e938b 0x3ec60983768e5f 0x10fc1184c13869a 0x9ba118c7a90f7e) (w 0x1c0c11842218442 0x1a0a118c4cd099e 0x1c02341c97d0026 0x101420583c503d2)) (q (w 0x2440be87f09c47 0x38b61da81a9034a 0x374a223c057088d 0x2840554dd380aa) (w 0x1cb61db872c8157 0x2f92580c5f31601 0xe4461e4be58672 0x31e61cc8c78987b))) (q (q (w 0x33021ccc3991925 0xe2c59b4c938d8a 0x2c861f88b20966f 0x2452492c6ef1249) (w 0xe3450149158a26 0x33061888d4c9407 0x325a524ce351491 0x17dc33e4c9792f6)) (q (w 0x335e20f8cd68cfb 0x34f266ec3b519b9 0xe5c5764d3d876e 0x2afe2fc8abe95db) (w 0x2e125a7c511169d 0x1adc6954b858be2 0x304e1c68c129a57 0x29aa2b6c49f0ad9)))))) (q (q (q (q (q (w 0x1bbc4ef4a6b872a 0x93e026824e93bf 0x334a571c3b715c5 0x17f465c4cd38be6) (w 0x2ad628c8ab49973 0x28f26a6c6b71c29 0x17ec6b94a3d8c06 0x351e2fb8d469ae7)) (q (w 0x19fa060cc730181 0x37a46f3467f8bee 0x301e1c88c0698e7 0x355a340c51b0d01) (w 0x127c2974d578722 0x288663a8a208a5f 0x352a172c49b05c9 0x106c4214d4b864a))) (q (q (w 0x194423686549087 0x15402b85e88ca3 0x19561ca8c6a8bd3 0x342268ec38b1a39) (w 0x146c65c4d09871a 0x358e3768d629973 0x357a51ec2331479 0x3d44e24d5f8bfe)) (q (w 0x14be637852e938b 0x5726a5c6ed1a95 0x60429e4de780ea 0x38562948b5c9bd3) (w 0x3fc265851116c1 0x35ac2234e2f8a9a 0x310c2ec4d6b8a16 0x16b435c8253166e)))) (q (q (q (w 0x38ce3c487fc9887 0xea2621c5f51885 0x35cc2e44e37876a 0x1e1451c870b0f7a) (w 0x1ae412983770f02 0xe2c11b85ad069a 0x4bc6ae88a29ae7 0x35ac0878d73121e)) (q (w 0x182c46e89690bde 0x35ae36086051326 0x7aa71dcd5d12d1 0x89c37c474b8e96) (w 0x153c36e4227846a 0xbe40668baa846b 0x2eae02884190826 0x10d612284350089))) (q (q (w 0x21e10080870351 0xb5a71ec1810751 0x27cc36d4e3f855a 0x8f4720c6c716f6) (w 0xf8c4884e438c8a 0x391620c8413158a 0x2cba723c3450831 0x380c4884e499372)) (q (w 0x392e42b89051b16 0x3936322842b10a5 0x3912727cd5d1201 0x24167258857120a) (w 0xb82722c09d101d 0xd3c48c4e4b8122 0x394e2a584ea9ca3 0x224a72ac54b1c85))))) (q (q (q (q (w 0x8f45f74e578476 0x1a74245869897df 0x28f62158a3c9cb3 0xe9a72dc3d50755) (w 0x6045464e5d87b2 0x3f44494a8d876a 0x28762368a1c81fb 0x26ac4ed8a9d06c5)) (q (w 0x2e3e2368b8e9cbf 0x3472730c6a10dad 0x398e1c784051456 0x3042732c5270889) (w 0x37443008637160e 0x223c497893d1192 0x18dc2e64b079276 0x17fc30089669ccf))) (q (q (w 0x39ae1da8be89cd3 0x2b72736c3a507e9 0x236256ec34d1c66 0x2642719c8db0be2) (w 0x38cc737c5f50bfe 0x39b617c8e6c9c67 0x20ae16e864d1055 0xeb46d781c70159)) (q (w 0x5c1da824116fa 0xb543134b7d855e 0x209c1fa8daf060e 0x294454983ad038e) (w 0xed4049808b003a 0xfd61578017151a 0x240449783211cc5 0x39ce1a68b1e9ce3)))) (q (q (q (w 0x39d646b83211315 0x2a341978b7d1055 0xeb40e383f5002e 0x2df615783b5074e) (w 0x23744878b551325 0x1df45a483609cef 0x2afa73cc6dd1082 0x39ee6d8879b1472)) (q (w 0x24f44cb83211ced 0x23ec56e8abe9cef 0x24fa56ec939157f 0x8dc46d4e7b9cf6) (w 0x2e0419c8a8a9cfb 0xfd45f44a8b802e 0x1fd43cd43f5876a 0x1fd62ff86ed1b62))) (q (q (w 0x39fe073853f0351 0x3512740c7f5127d 0x12ac4f14abd957a 0x18a4112868f050e) (w 0x88a6a2c2dd05ae 0x2f1a741c281049a 0x259a742cad5144a 0x3a264508e879aba)) (q (w 0x223c745cd5d125d 0x19d44f58b8e9d1b 0x2b7c2c284450bda 0x57a747c0a110d6) (w 0x17b42c085031cca 0x28e45e745038dc2 0x348c34688131372 0x146c25885030cae))))))) (q (q (q (q (q (q (w 0x65c2ae898d1b82 0x39b44a783ad003a 0xd2c05080cd1d1e 0x8741128a4b05f2) (w 0xb741d2893d0616 0x228c21589970bfe 0x5c54689691aba 0xabc16f824111ba)) (q (w 0x33629f83b507ea 0x2fa20cbc2fb0ce9 0x266a066c3b5019a 0x33424c801d129e) (w 0xabc0088a8d086e 0xbe45f440cd87ea 0xe9406680d50696 0xb7c120801705ba))) (q (q (w 0x3361da83f5055e 0x3a121a5ca01166d 0x21ac1d3890f0782 0x334281c9931336) (w 0xe9446e893d0726 0xb7411282410616 0x5c15783f505be 0xf045f440cd876a)) (q (w 0x9a44ec890e8ceb 0x264c3518223049a 0x273c51c8c3f0b8e 0x3a0c11b87590eb6) (w 0xabc11b83930cea 0x1a8c1b9468d8bfe 0xed43464e838d62 0x1a3649e830b132e)))) (q (q (q (w 0xeb2747c493034d 0x1a3446e8a8b02f6 0x33431483a505a2 0xed400b82af07ea) (w 0x26fc57e89688d1b 0x1f746a24e918ef2 0x243c59b87790e16 0x37044cd886b1526)) (q (w 0x265c19085ff131a 0xe9c46e893d0726 0x111436f85ec9a8b 0x21ac5fd8e770b4a) (w 0x3a4e46e893d0726 0x265c4878e91166d 0x16142d24e9591ba 0x14a47498e9515be))) (q (q (w 0x6a407381091a8a 0x2a3406686290032 0x8945c080170022 0xfd434682d7043a) (w 0xabc1d683a7038e 0x2b7c4514109876a 0x17b44b484451aba 0x17b42bb84449a8b)) (q (w 0x21ac73b8e938dc2 0x742af86211336 0x894314810917be 0xb5c49e8393043a) (w 0xfd43468b8111ba 0xed41578a8d019a 0x1e8c6e184088213 0x7fc3fe8a93131a))))) (q (q (q (q (w 0x25a44518afd16ee 0xc841da8e9501f6 0x237449e8393132e 0x228a6e1c1d10782) (w 0x18a46e14e779c76 0x1a3416b82251702 0xe9c00b80cd07ea 0xeb408481950322)) (q (w 0x3512084c3b5055e 0x2374084886b0382 0x1a3416b821d1702 0x33415783b507ea) (w 0x24f419083930a06 0x8945c088dd132e 0xed41fa868d05ae 0x39744cd40cd855e))) (q (q (w 0x2df41da82af019a 0x426376893e819b 0x24ac47d8c25166d 0x1fd43be885d1262) (w 0xe9c2e383c10ffa 0x18dc35486c50d86 0x33dc36a45038bfe 0x39c0d4853f0aba)) (q (w 0x1fdc3be883b166e 0x24ba346c6370ffa 0x23ec3468c2595fa 0xe9c1e08a4b0fea) (w 0xe9423a85030c6e 0x89400b83f505ba 0x8441da82af019a 0x2fa44a78e6c8423)))) (q (q (q (w 0xb7400b8a8d003a 0x140e15783f5076a 0x262c2ae84370931 0x2a4c73180d51b82) (w 0x24344cc83a70782 0x4428182111276 0xe945be8c590616 0xfd41da82dd002e)) (q (w 0x2662108c241055e 0x253e157868d90d6 0x18dc5ea83c11d01 0x10ac5834c5990d6) (w 0x19d43fa4b07925e 0x111456f8b071a8b 0x90462c81970bda 0xb744a786370616))) (q (q (w 0x844157886b044a 0x33416e83a516fa 0xed400b82af07ea 0x8466a28e8c832f) (w 0x11141f28bf90bd9 0x2fd41088adf06fe 0x18a415783b510d6 0xed46a2893e87cb)) (q (w 0x743108e92929f 0x1a1a583cbdf0abe 0x2dc419082870eba 0x5942d2805919ee) (w 0x17ac35f86570dbe 0x8945cb84450bda 0x24dc2a58bda8ebb 0x2fec67b8e710fea)))))) (q (q (q (q (q (w 0x7ec0d480e70eba 0xf046e685ff044a 0xeb45498b070422 0xf94314894f074e) (w 0xabc0cb82d11056 0x9041da8017151a 0x8461fa80cd044a 0x51a3aec6eb131d)) (q (w 0x1d744cc47758eea 0x1df43e58b2e8ebb 0x147436a88411076 0x2fa24a7c0fb0a96) (w 0xed400b8d8b07aa 0xed41d2841887ab 0xf561ea8017055e 0xf9474442118422))) (q (q (w 0x88c11282dd11be 0xed4157886b04d2 0x7042f643e596fe 0x9a45bf882b10d6) (w 0xfd41da82dd151a 0x2b7c1f241c1855e 0x20ac0e0844504d2 0x2dfc0668a8d07ea)) (q (w 0x237a0e0c2af076a 0xb444358b7f032e 0xabc0e082690446 0x39841b941c1876a) (w 0x1e643cd89cf13b6 0x88c185824d080a 0x6bc50f42d185ae 0xc4c3628553105e)))) (q (q (q (w 0x1b5c36e8d491cc2 0x1e7441d8405080e 0xd843b989b1139e 0x2a4c05782d1044a) (w 0x1bb446f83a70782 0xabc00b883911b6 0x2dfc42688cb11a2 0x23244628b7d069a)) (q (w 0x373c1da83f5019a 0xb461ea8b7f0382 0x3092108c21d0421 0x9346a8875b1472) (w 0x2dfc6e782110446 0x24ec06686370382 0xabc1ea82d116fa 0xc2c10882d687cb))) (q (q (w 0xabc1fa893b07ca 0x2df416883d5076a 0xb7c10e81968423 0x65e1fa82af076a) (w 0x26c44df883b15b1 0x13841b443e58ef2 0x2c1e73c8d5307ca 0x287c47f811f1305)) (q (w 0x16bc270825117f6 0x3a0c0f980af0d46 0xfac54985c70b9a 0x14fc2a985450782) (w 0x1c241d389cf137e 0x266468e87730ef2 0x25cc43c8951121a 0x2c1c6e086ed1316))))) (q (q (q (q (w 0x65c3148e69160f 0x373c1688b7d0422 0x3341ea81c116fe 0x8dc1da82af002e) (w 0x10cc733419785a2 0x1fd2108c5ff0472 0x2fa41e08239846e 0xb460668629076a)) (q (w 0x36bc138886b11bd 0xd82597c2af0446 0x1df47158dcf0d5a 0x37f446f87fd10d6) (w 0xabc46c8b2f044a 0x65c597c6ed07f2 0x2fa406682d116ff 0xabc1d6817b1516))) (q (q (w 0x39f4168c3b507ea 0xeb40bd8a8b0c96 0x2a3415783f5003a 0x1a345834bf9876a) (w 0x33431481971c66 0x2a2c46d839317f2 0xfd415783ad02f6 0x7432582d1076a)) (q (w 0x24ea168c017151a 0x2a3400e864b07aa 0x42473d468d85a2 0x21ac6e68abe97f3) (w 0xf540cb893917f2 0x2fa41e080cd055e 0xf5634682d1076a 0xf544648e5d11bd)))) (q (q (w 0xeb40bd8a8b05a2 0xb461da83f5055e 0x3344648b7f11b5 0xcbc1d28a8b17d2) (w 0x5ec1fa82d105ba 0xabc1da8017075a 0x5ec0e0850287ab 0xb4415783b5075a)) (w 0x1f7431b86868383 0x140e3768db10f3e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14942159955973048942596),(9,1053962173398220933),(13,1053962173398220947),(14,1053962173398220963),(15,1080952980809744496),(45,732891937394506636878170759173),(52,9740061028098951421956),(53,9740205143287027277828),(54,9740205152083120300036),(59,83572548509828),(60,92368641532036),(67,66498041368780108037496965),(78,14942214005766452543494),(85,103366643687583),(96,65803925516475790999507945015663132678),(97,140199075184697),(102,7600900826617349382268),(110,124824616366432827151122451),(113,7896075762185391144988),(118,1387139474911371283),(123,84628054328774576381829125),(126,14647012060140283273222),(131,10470228117),(132,1144019867126440049),(134,1391665617346043924),(139,1523770),(141,1711489362825265260),(144,10256632915856673923090),(145,10256777031044749778962),(146,1744450650320982405170890815881220),(155,132502493790265),(156,963857191877664914),(157,963870386419851410),(160,316950433158370914134779363376),(169,53198971810228306418278551),(181,85837127659277656353087508),(191,106115556941882),(199,85838345315523856779345932),(203,8523323606392999534749),(224,69823067060140343106494621),(226,65893578467996486855745682),(233,1531274456679522324),(242,693275741697817789794676277265),(246,1947304459941199242945950717706246),(249,8301962670360853979270),(264,1603350194404270085),(266,1924905699427054138844654218362020541764606029068599607300),(269,124825206662251983023669283),(271,4787228080435482101047027972669580),(272,1035923583283822759),(275,14647012054643261980678),(276,170159296017521807157260203128828180086788),(280,2194621922925888921612304547786739830082027860311666638852),(282,14020102025498287939661),(284,4612194984563271254057),(290,11544101029),(293,869298094726373530),(295,1582191373794258791636246970105860),(300,10846928735012546469922),(301,10847144907794660253730),(302,14647174191377277050914),(310,819750800968704162),(311,1035923583082487970),(312,1035927981531660455),(313,1035927981531652258),(315,130870942871226972125978665),(322,3300891437206360514393712126707431712036651016),(338,27404360062709763976092039114932252269254893764612),(340,2150098839976533167854894152990724),(346,1148546013588078791),(348,1148550411030044744),(356,296760788041313190439944448717391366594693),(359,71636086715060426458071173),(360,71636455789562286868553885),(370,37726371512884956802973384372658518878577282498566),(388,39548711528881885540352572892803997830),(395,732891937394493123879929782280),(403,1582186420220897410657437207363590),(407,8892258482369632387206),(409,8892258482369363951750),(417,100065759690809),(421,187470423859220),(450,855784545655709849),(460,11806492703663296028689),(465,472949921420412164803229081740),(466,510089633756252594936701231238),(477,17114603735),(487,93696104717478324525588505),(490,62267206824003725008543784),(491,869297543829512349),(498,11400664367031531667492),(499,6936818045461833441437),(506,7600900826617349382285),(512,9408924972660920361094),(529,887298196832829572),(530,109412279795844),(535,1603338648525807621),(538,61661563236993554650824837),(539,1613956),(540,13691822212),(543,179226167279687),(544,179227241021511),(545,179227241136199),(546,1753287),(547,1884359),(548,479174399717941774146602776945495844134981),(563,14942340130748496445506),(564,923326993851793540),(567,986377388634980484),(569,128657491853447),(593,131955422757008),(594,126456052408487),(601,871548476862218111511356252177),(604,12396644407632368042000),(605,12396716465226405969936),(610,131956429430988),(611,123159329734800),(612,77076621928289072277954694),(638,628946386482406613566205853870),(640,8892402627797700706465),(641,309519166034501288314603438121),(643,128101426372633),(663,6896326306411387140990414398652436),(666,129661795582611912733114394),(684,96718788372538105765756957),(694,8032096675049588280127517135863814),(695,1576312652513886238),(696,1576312102422495262),(704,1008928926708973726),(705,1144037465621479582),(706,1144036915530088606),(709,93393098625424360997068820),(734,316950432863150942564624302130),(735,3121467),(747,100066832883737),(756,130857454854279),(778,28683330126454147512456834814838538996538088325138),(783,124826092376219787239112746),(785,1067482317055295675),(808,16108069036),(810,169329153237017),(814,1648379043718709294),(815,1648378493627318318),(822,140203504681135),(824,1144046262788374758),(825,1080995317913796782),(826,846779545894019135),(827,1144046262788341934),(828,1144045712696983726),(830,4169428079253632786452),(831,319424197616757348533497569350),(832,309519166034519324155938676804),(833,139653681987788),(858,15643388478538002350130),(862,1787994479853748278),(869,14757953772948514619450),(889,14351864145614343290884),(890,14352044320389790793794),(891,14499438098204019703812),(892,14647012050793696116740),(893,9924645567924050903044),(894,14794586003383372529668),(895,14794766178158820032578),(896,14610172612439680614406),(897,15089733908562725355524),(898,15089787958356128956422),(899,42374031000832372565353168175856033926),(900,11400650846886532186148),(901,3481897),(902,11400664367030457630740),(903,3547417),(904,8301962680807086891142),(905,193140408490553001469529890820),(907,3252489),(908,3318025),(910,3219725),(912,3350797),(913,14351918195407746891782),(914,14462598659850004201478),(915,15385134061506068627506),(916,14794640053176776130566),(917,15532708014095745040434),(918,8707732492637753811089),(919,20273120502715742820949517564985622553),(921,3252503),(923,468422744321892377),(925,3449113),(926,3514649),(927,1711438235534573681),(928,3219739),(930,107606942218118059579342916),(931,11806492703664705372185),(932,3547421),(933,1947304454500553425822304321011718),(936,2474746155116704740840080767598614),(937,3252519),(939,3350823),(942,1144046261780881533),(943,163281235230756),(944,3547433),(945,3219755),(948,3416365),(950,3481901),(951,3547437),(952,4237311745022750506392440503135045280143114246),(954,93392766444406249623830548),(955,2629913),(958,3547445),(959,631411686836490035256477589638),(961,3449143),(964,3547447),(965,3383611),(966,3416379),(970,3350847),(971,89070240825416),(977,3547457),(978,3187039),(979,3252551),(983,3481929),(984,3514697),(986,1076457628526428294),(987,14499618272979467206722),(988,14610298737421724516418),(989,104465886945443),(990,3481959),(991,15053020595190753755202),(996,468414497917444104),(997,3449173),(999,584364827150657803404757401740),(1001,3383639),(1004,3514711),(1006,3481969),(1007,1531272257321148436),(1008,774708206148550700),(1011,756693807639068712),(1015,3514721),(1016,139648849559684),(1018,37783101313542318113234980),(1019,3449189),(1020,3121509),(1023,729668911339962396),(1025,1035916984536039526),(1028,963859390498111574),(1030,864780198695960640),(1035,1053962173263822902),(1036,729666712316706840),(1038,316950433490457340159290130482),(1039,89070240825468),(1040,1008895386771816544),(1041,1540282755446136857),(1042,4722929492200654143508),(1043,62266579616690819971547270),(1044,8154447273364171366557),(1045,4888600518603797476624914449760396),(1046,20771398479256600583629474769317969924),(1047,11437512784544570728470),(1048,92369446019100),(1049,995415926790119594),(1051,11437512781245968695303),(1052,1080956277935153192),(1057,37726371519691933227391263385283316031883854266372),(1061,15237560108916996194354),(1065,37783433354957087375556676),(1068,267426484172910318936398544964),(1069,15571017881),(1073,62870636635070970534658181),(1077,1148521271623344298),(1094,14499438098204489588742),(1097,1787965339372404740),(1100,15532667476200869404729),(1113,986394433817075869),(1126,1148520721598988442),(1129,1053962173263708200),(1140,2548021),(1151,4353710855362367897620),(1154,8892199941622394495030),(1161,17114579007),(1162,12618036865012607672345),(1163,837758600931737658),(1164,169328146489364),(1165,103367511405016790554009622),(1166,96718677692073663105728537),(1170,12987070831177568362521),(1174,855787295844049043),(1177,105565331324985),(1185,539804124335263322627856769171),(1187,7121298999746791547040),(1189,62266690297157462326059166),(1191,316950433490412303610844315673),(1193,12949965645805820968966),(1195,71333523232275341860118673),(1197,8892393620598513074321),(1199,140202632290487),(1210,12282282143),(1212,128657491853436),(1230,96718788444595699803684909),(1231,169328549183533),(1232,1531274456747098185),(1233,140203907670214),(1234,8892371075659052949640),(1235,584365431650461100515561529484),(1236,11252865191024542220294),(1237,3416373),(1238,7261394823392441142168785078640663),(1239,1711438235534458939),(1240,3449141),(1241,1387139474911502377),(1242,15772393628),(1243,2150158270771006118228631549427716),(1244,3416405),(1245,126450884214825),(1246,169328549224468),(1247,3481957),(1248,2924853),(1249,1391671665465507876),(1250,309511609214935383419042078742),(1251,1582191371073917402547305542893572),(1252,93696104717478324525719593),(1253,980563363789814067391489491010),(1254,7121294492840642314268),(1255,3383607),(1256,97019507036796783646097433),(1257,3383655),(1258,2941285),(1259,37783101313559911037378585),(1260,11437512784544570728486),(1261,3416445),(1262,316950432973709793872279167024),(1263,37783433305396048984211481),(1264,14056995480657270865952),(1265,7674638256168252833801),(1266,169328549183513),(1267,119307279974472),(1268,169328750559252),(1269,1013431975908941969),(1270,14020102025497213968421),(1271,631422265417103577517823074438),(1272,3514709),(1273,3121461),(1274,37783433354950488090935316),(1275,169328549183529),(1276,169328750559273),(1277,8892199942721033724057),(1278,15237560108916392214578),(1279,1044931881915711525),(1280,2793781),(1281,47832447000584),(1282,1044962120432017577),(1283,106390194929471083826913309),(1284,115154907193743536816980016),(1285,316941969976585270538791419972),(1286,316950432973853925004884025369),(1287,13208400238162756575270),(1288,2892097),(1289,316950432973831394360752996384),(1290,427446163439695988188661863106101801050162),(1291,846844688030451563341510230041),(1292,13208400238161817026598),(1293,864784047388696601),(1294,129207650459804),(1295,2150158270771006118235229424582662),(1296,4103511359879034376757658085426249045511487494),(1297,1004422574141300882),(1298,2548009),(1299,140203706294487),(1300,7121222428107295981704),(1301,2629941),(1302,797230050293841964),(1303,2531629),(1304,1711436586065690653),(1305,1531271706625384468),(1306,1148524020469555354),(1307,8560081978304991658116),(1308,3416421),(1309,3023205),(1310,4722875442958751342633),(1311,7600927850414539522182),(1312,3121453),(1313,12545173129391166128148),(1314,8560158545546373832856),(1315,869295345141883030),(1316,927842139358019728),(1317,927846538478362758),(1318,855784545857069206),(1319,2924885),(1320,7600927858112328761478),(1321,1391669466039353380),(1322,140203706032311),(1323,1013416029299327112),(1324,100616656674966),(1325,13171551798108588179548),(1326,316950433490412276672071237644),(1327,3121493),(1328,1616849447407878180),(1329,1711438235534327867),(1330,107900983300638041969311782),(1331,140203907670206),(1332,8892375573760652378248),(1333,38688873147385472677519365),(1334,11400664334042692714528),(1335,846779546565075101),(1336,187470088273940),(1337,1391660668872589332),(1338,62266690297153062937165958),(1339,106115422937238),(1340,106390084321065884875096096),(1341,1044931881915932808),(1342,9408767325230800699526),(1343,77076621928289071136899206),(1344,7121289989798958989471),(1345,6085460710890110692861538700902412),(1346,7121150361716091158664),(1347,140200283398294),(1348,15435849800),(1349,510088122598960060052230357132),(1350,986391134342504605),(1351,58337054131054968615149713),(1352,140202833797310),(1353,9408767324131020636294),(1354,631422266413371883133789937798),(1355,107901352276054661988483120),(1356,842259452048605331),(1357,1013416031782568093),(1358,1711438235534327859),(1359,4722929486153944170516),(1360,1076487866035806344),(1361,725165861937872960),(1362,196266584064036),(1363,3837364157482222895140),(1364,553999933335076900),(1365,1878041181351772185),(1366,99135754527523827993837585),(1367,12618104422856315822102),(1368,1603342497420738628),(1369,10846928735012479344649),(1370,2231322579063310946032723608133657),(1371,1391682661991268460),(1372,8892344074404938121361),(1373,111225344855152483302383633),(1374,10967226299533143642259579686401130500),(1376,169328750559268),(1377,8892344075504449749137),(1378,8892258491165993844870),(1379,69823067010598546839830662),(1380,132506654728361),(1381,193137688850243785514731831302),(1382,869299193029795985),(1383,169328549068825),(1384,62266801009153149020381318),(1385,732891635790277066021579030536),(1386,89464310932993562019962916),(1387,1711438235534458979),(1388,114861087521699731826606116),(1389,1603409571992141892),(1390,4665429632825706770959430322683945),(1391,118209782268057),(1392,1387141124581597225),(1393,62266800977619704754708614),(1394,1531272257321074713),(1395,1387199398697910292),(1396,118210252169369),(1397,255045572327589054522597621764),(1398,328785315202596889),(1399,1531274456747024404),(1400,1531272257656659988),(1401,1531277205794529300),(1402,107606942200094863365799956),(1403,1531277204519100436),(1404,186923486879773),(1405,84628386334139105665007636),(1406,1603343596999221284),(1407,972895730301067417),(1408,195720318345289),(1409,1531274456747139140),(1410,2924841),(1411,1471349883906675475084586225291747792544943481503185444900),(1412,871548477452536442068228710432),(1413,97021019827456608211435552),(1414,127006345191593),(1415,1004422576154566802),(1416,508963386097508372),(1417,93392766444406249623814152),(1418,139650862096409),(1419,1715930838636183620),(1420,38690238463185096125726788),(1421,7600927850414807957638),(1422,195720653889581),(1423,93694961032856553415655449),(1424,140200014782623),(1425,316950433490434827659516706864),(1426,139654083879021),(1427,1144042409799164013),(1428,1896074823731003460),(1429,38690238463176298958831636),(1430,37783433354950490037305364),(1431,313091516699218798606217527652630999343144),(1432,1387144421774139412),(1433,12282150951),(1434,1387139475246972948),(1435,169328482000916),(1436,1582191373794443236556237485244420),(1437,169328549224484),(1438,1531291499445813268),(1439,37782510927669312306429972),(1440,2292167329273735326001680028868676),(1441,1535786853541363780),(1442,3984965148164418510868),(1443,1715930838636183588),(1444,4612172464367922995236),(1445,128654404575399),(1446,1535797850067124316),(1447,4722929499899786092564),(1448,11437512781245968597014),(1449,26598434292055672545771528),(1450,32644797411105990808772644),(1451,100615380787239),(1452,10920981429183494561800),(1453,436884901338488840),(1454,16175005865),(1455,4722929483406507442201),(1456,3394597271413501345812),(1457,2941225),(1458,123709958054038),(1459,139652339515511),(1460,139653413257335),(1461,19608222541185615862841066156418711620),(1462,554626153516774707917492453380),(1463,1148550411701772486),(1464,1080987070234099776),(1465,1711438235534499932),(1466,103368729025234195102449734),(1467,66497856833785376866992273),(1468,103367511445551387431854150),(1469,169328750395412),(1470,8892258487867190567069),(1472,56826413396899792099238028),(1473,131403183644834),(1474,4169428079253632819225),(1475,140203907670238),(1476,535978939098005524),(1477,1148545463831879849),(1478,911162558709718157058575507504),(1479,15772418269),(1480,12618104419557713690646),(1481,17113669727),(1482,15385161086951720943684),(1483,117659959255191),(1484,102816619552937),(1485,62870636635070971071570060),(1486,9408767324130752200838),(1487,1711436585126092892),(1488,487341179099910319049438164106234877755414),(1489,1387139475247046697),(1490,4612172464367923036196),(1491,7600927858112060326022),(1492,846828062902787512259419234386),(1493,7600927856461249437833),(1494,104465886994601),(1495,1531274456747139092),(1496,999917878961709203),(1497,1603338647518871573),(1498,93393356740225405496377380),(1499,257508454977724304683071471636),(1500,9408924974308643963053),(1501,1085498366912733360),(1502,9408708775136103604384),(1503,17046929429),(1504,1085498365838729361),(1505,56825896815999337094086801),(1506,89464347826477860947042312),(1507,11437445230550160171049),(1508,130307162087642),(1509,8302007728899599098009),(1510,1144019321196298385),(1511,881516070503195146088406614037),(1512,881516070503195146088742158357),(1513,92369177583640),(1514,1058450378654703789),(1515,1058450378587480221),(1516,12752183431),(1517,32644576212316588014338068),(1518,8191327264457341984921),(1519,8154384221869138354346),(1520,140202565394622),(1521,64987363732140031550292102),(1522,779215655408902277),(1523,1891582220629393500),(1524,855787295844180131),(1525,118210252169363),(1526,13135468948547038543908),(1527,4611965274043636359194),(1528,140203706007647),(1529,12101460469257546833928),(1530,106115422937254),(1531,119997251088369715157041158),(1532,76773873658265339802665001),(1534,1148524020133920928),(1535,114860497225889372047081492),(1536,13208400242012188368934),(1537,911162558709718157057434591277),(1538,911162558709718157057434427433),(1539,421969742677092898114105378711087295365124),(1540,123159664853081),(1541,1603343594650181668),(1542,1445686270067318825),(1543,1531274456746590227),(1544,732894658104826098746225098777),(1545,4353679320268096610326),(1546,107606942128029021178724372),(1547,1531272257321115668),(1548,1148548761427566791),(1549,9408911461862038249687),(1550,252563344724350988826827685894),(1551,15053020599040051101762),(1552,1603338648525807652),(1553,2150158270771006118228631750852614),(1555,196266583949337),(1556,107901352276055761768742960),(1557,2810137),(1558,963857191877664917),(1559,1080995318115123374),(1560,84630378686081857726087176),(1561,13134644787615803744297),(1562,2271892346101135253292025345753104),(1563,1914087022814330916),(1564,1535784654115209252),(1565,9408915944018302918790),(1566,3800421132487614603289),(1567,195720318345257),(1568,316932297167877621877611692052),(1569,463909248217456660),(1570,316932297278594116765081567249),(1571,841880227990969034623275892749),(1572,93393356740225405496360968),(1573,10330573028832560971783),(1574,309519164853738530809942581254),(1575,104465885880343),(1576,62266801000143201255030918),(1577,12281241623),(1578,3837364157482222780441),(1579,176475374764068),(1581,1531277205727543316),(1582,1603343596932366372),(1583,12752183335),(1584,973128469445687182570123968548),(1585,14610330273065281896514),(1586,7971828800061214130004399816327174),(1587,2596457943596564305863289562537990),(1588,1860053724232704050),(1589,169328750559257),(1590,96718788228419618752290857),(1591,186922882850836),(1592,7971828805501675565280994429255700),(1593,9408708769088655196294),(1594,13577380161131920351280),(1595,15237830327094399754299),(1596,84628054292737532555853841),(1597,1603340847951454243),(1598,262470492037476332792721752068),(1599,17114710079),(1600,108207679151342560238952546),(1601,8892344075504718553248),(1602,71334740861516989100040349),(1603,980472087565787576298069237766),(1604,31060032041904160473543793246952518145326656421904),(1605,11437801045707047976967),(1606,186923151458371),(1607,140200686051478),(1608,96718788228417968947798033),(1609,576529477887787076),(1610,554629177676250378731163729936),(1611,76770700660638330011238416),(1612,1531274456948473924),(1613,1582191371074175688496132072275974),(1614,15385052980216275828741),(1615,1148537216421052599),(1616,245139331487481008941919420420),(1617,140203907703006),(1618,59489889687644719326815724927050891286),(1619,6491148538203333280464290913337375),(1620,106390194929469984315006999),(1621,1603340298195673129),(1622,1531272256381157395),(1623,1715922041469288516),(1624,2924887),(1625,12544348973407733489684),(1626,1148524020469522592),(1627,869298093786661009),(1628,4169401060404647591944),(1629,316950433490412303611649531924),(1630,8265010643660253265948),(1631,28412966773666577981521945),(1632,111225898279992141828972585),(1633,209460723597348),(1634,1391682661991022651),(1635,38690238463187841683177513),(1636,37783433354948290946506777),(1637,1607855444105052268),(1638,38690238463182896699383849),(1639,8892199942721302167709),(1640,77076621928289072210747526),(1641,4722929492203607433289),(1642,4169428062209994760233),(1643,262469585527588075253608267780),(1644,2941239),(1645,26599393549778999281131525),(1646,7010605016258240872572),(1647,140202833797318),(1648,2693530915272329994262),(1649,1387139474911297541),(1650,8634058123376297779257),(1651,17114194087),(1652,4722659250934244442137),(1653,187470491041812),(1654,96718788372538105765756959),(1655,96718788372538105363095583),(1656,14056968488198980911154),(1657,1603340847884607524),(1658,886442141503232741825787453510),(1659,1008911878305325169),(1660,19608019702233996458672799008914849812),(1661,107606942200097062389055508),(1662,72846488539942471228326032),(1663,11400637341584805478450),(1664,140203705983159),(1665,765081099126245985893602328601),(1666,1607835650412396612),(1667,32644834493765666227241028),(1668,531458844581371926),(1669,1914157946280706116),(1670,2810165),(1671,2810197),(1672,103065279977135281921474630),(1673,869298093518225553),(1674,869298093518200977),(1675,849262534061875136229701877801),(1676,274846265099387898051130687494),(1677,316941969976567252840605786132),(1678,20669980713),(1679,111225898279995991730290733),(1680,38689205188783198704107549),(1681,911162558709727160407928733737),(1682,17114710111),(1683,193137688850243783865464389638),(1684,1603340846542389284),(1685,1022571721747150195846537592854),(1686,761199607497687089),(1687,19608344260406572436250161416688418884),(1688,12618104422856315822150),(1689,14315015690164528848900),(1690,1582216129874555527191914881269764),(1691,97021019827457707723063328),(1692,871548477452536443167740338208),(1693,9408924973208125759665),(1694,77076621928286323230351494),(1695,309521886412716319656584298516),(1696,111225898279995991998603281),(1697,1148537216421077175),(1698,31240651139917927807694599869815922724),(1699,37783101291041913907519520),(1700,1711438235534499947),(1701,517249969199395741771411336494911381028870),(1702,7969682547216201883684),(1703,3246996289529479200788),(1704,10920981429183494561830),(1705,38690238400132499903094825),(1706,127006882062505),(1707,421996660355358394052522362193109764456468),(1708,972865490711019541),(1709,118781573940590636859768898),(1710,4899282969),(1711,4612194955974827909128),(1712,983017480915965247210538606598),(1713,4612194982364449349673),(1714,2596457948433374528592112544751657),(1715,1148546013587841207),(1716,35667149065317487514796052),(1717,132505648423036),(1718,96718788372538105362980881),(1719,29058588713),(1720,29231460138606606613491561500529595238517309833222),(1721,3837386678229071634454),(1722,1481734860846022724),(1723,1616842849667137604),(1724,4722929486155286511641),(1725,1711438235534319645),(1726,15503917225),(1727,1044931881914916901),(1728,1711438235534450733),(1729,38690238400132501513855044),(1730,1765463836863447070),(1731,20771479616322655426023469252228661254),(1732,869298093987963033),(1733,7600927848764735201414),(1734,1085496718383702182),(1735,1603340847951675433),(1736,14647012052442963558404),(1737,13135468946345599369252),(1738,983043179517860693355618607110),(1739,108203214755541699262816303),(1740,972864940955304072),(1741,140203236270255),(1742,1711438235534458931),(1743,14020912675081622585389),(1744,510089633608678640147733094534),(1745,792726454156722215),(1746,1603340847951798340),(1747,107606942218118059310743572),(1748,208915800236139),(1749,1148524020469522608),(1750,42373889006630359676255567456345555030),(1751,105015105847459),(1752,11806492730053186011177),(1753,15385147566806989733924),(1754,127006881947814),(1755,139646634565697),(1756,127558852468905),(1757,15503646889),(1758,1044928033423917201),(1759,11275640979),(1760,131950053171265),(1762,12544348967906618581012),(1763,11400664367030457794580),(1764,105564391145529),(1765,1008923975550181416),(1766,105565330546729),(1767,105565331456057),(1768,105564391800889),(1769,15637995687),(1770,972865490711134341),(1771,65288193085858804929790084),(1772,140202833830078),(1773,117658147291287),(1774,123159664336921),(1775,13208400243661858463782),(1776,563003284097794073),(1777,534854781218009700555769921681),(1778,1080963973643706393),(1779,6235720156976914792593),(1780,999920078253678749),(1781,1391682661991153756),(1782,1607853794636169308),(1783,963870381587243033),(1784,812122821726079750339444654148),(1785,96718788228419618752356384),(1786,1058449279075852442),(1787,15237542086269867704358),(1788,574473698178451860764287623304),(1789,1603343596999467044),(1790,1603350194404778020),(1791,139652473626736),(1792,140203907334319),(1793,140203907358895),(1794,631411686836521561553112375430),(1795,13171524772660922433586),(1796,869298094726373552),(1797,169333045362708),(1798,130870057148278909912268836),(1799,972861633695227913),(1800,869299743993495686),(1801,139650191007769),(1802,132506252026009),(1803,8486367059600433004593),(1804,12483272827),(1805,9408767319732101709958),(1806,15571099801),(1807,119988322769652000655196164),(1808,14020088508102336061532),(1809,539060440918986535972388533450929365827590),(1810,8560081978854747472005),(1811,1044930232648343685),(1812,1044931881915957381),(1813,4722929499900859965476),(1814,628940037776913479627451900052),(1815,436896996369252381),(1816,140200014897321),(1817,131956831748201),(1818,1499271),(1819,855786745148711066),(1820,316950433158370907537441103929),(1821,8321835033),(1822,986392784616775837),(1823,56826413396900891879309452),(1824,4612172457768638513172),(1825,563000534915981332),(1826,13540261456164526620678),(1827,1085473625686220960),(1828,126041880303554044535013396),(1829,71333560125763489279221893),(1830,37783433336936091527749677),(1831,100059182342169),(1832,169328750469140),(1833,12544348973408136495124),(1834,563003283695050772),(1835,14647012060141357146118),(1836,1085498367650930864),(1837,7121289991997915218074),(1838,1148524020469555370),(1839,15385161086951720681492),(1841,4722659250933976137769),(1842,14564253849),(1843,13134644792564008910884),(1844,16106987561),(1845,855786745148760221),(1847,131956831232041),(1849,11437373172956122243097),(1850,8855446054062535483441),(1851,10201563177),(1854,131952670539813),(1855,6936696433976229470229),(1857,11437427216151650689062),(1858,31132127503573660157157412),(1859,131948911861785),(1860,131951596797993),(1861,105557411569689),(1863,71636418824001700930732172),(1864,1391680462162591780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2185296,get4 s2185296 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2185296 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a364c88e851219 0x3734346850315b9 0x704719867710d6 0xcbc17c865707aa) (w 0x189c112830b074a 0x2a2c16882df05ba 0x2fa41d683c102f6 0x2a3415783f5003a)) (q (w 0x70606683b5002e 0x2a72168cdcd15b9 0x276c1b083691cfe 0x1bb46d8879b1356) (w 0x37341e08a4b05a2 0x5c1fa80cd17d2 0x19d416843d5876a 0xf5416e86291a8a))) (q (q (w 0xed415783f5019a 0xbe4138822285a3 0x89413a82d7074e 0xed415783f505a2) (w 0x37345be868c8447 0xc2c1e08223044a 0xe4c73e8b5484e3 0x193449d8991121a)) (q (w 0xc2c13882df0c52 0x7041da82af07ea 0x2c1a138c22304ea 0x894719893b1b9a) (w 0xb7416b86290c9a 0xed400b82af07ea 0x88c13a81c1019a 0x88c1388be88447)))) (q (q (q (w 0x2cbc46d4223876a 0xb74464864d04e3 0x26f2168c2af1702 0xed413843d59456) (w 0x2a4c46f42719192 0x88c16882710682 0xed41fa80cd0382 0x3a3a138c0171cd6)) (q (w 0x90454582df02f6 0x39ac1688a4b04e2 0x5c15783f50446 0x88e0e080cd076a) (w 0xe9416b821d0611 0xabc1da83f5002e 0x1734215896484e3 0x1de44e789bf178e))) (q (q (w 0x38cc1c58b370ee6 0x6a4073891111be 0x9c41e08a510402 0x18a432682250ce2) (w 0x2e0416e82d717be 0xfd411183a51cba 0x11b41da8017055e 0x2fe449d42238382)) (q (w 0x4244cc42d19272 0x9c61e982708213 0x237c16887f51331 0xb7e11b88de85a3) (w 0x9c416f8b2505a1 0x70423680cd0ce2 0x88c1f38a8b10d6 0x3361da83f5055e))))) (q (q (q (q (w 0x9c6197864d05b9 0xb464508de11315 0x33216fc1b7028d 0x88c1f382710cea) (w 0x5c15783f50382 0xd82066c197076a 0x266a0cbc34d0712 0x294456841c187d2)) (q (w 0x30a2111c3b31a2a 0xc2631d8b1d0be2 0xf9e58e823d1549 0x25f21fac34d0712) (w 0x129e25484a70dc2 0x12a62fe84b1152d 0x8dc61f89c11581 0x19c61c58ba28a07))) (q (q (w 0x19d618a822f0579 0x1edc186831b0e49 0x1a3618d8a1e8cef 0x2f1a3cfc0d906ed) (w 0x296c58047f58716 0x2994580497d8a96 0xa0a525c5ad087a 0x2d52528c2370716)) (q (w 0x90c7254a658716 0x2a360f487049517 0x1c0254bc31515a9 0xda255fc06b0e2e) (w 0x49c1c14ad1845e 0x2c1e293850495bb 0x18dc2718a5f0da9 0x1c5c0354b258856)))) (q (q (q (w 0x2d5611387b8965f 0xda25bec35506e5 0x7f420740fd81fa 0x2e0631f86d696ff) (w 0x155e31e85570db9 0x271a31ec63d0db9 0x317c6ef49c78426 0x2f1e21e84f09747)) (q (w 0x25f25fcc1191a11 0x251a4bec6eb0c6e 0xc942054bfb83fa 0x10f46f84c2583d2) (w 0x2c0451d86849853 0x317e305899098b3 0x165a68ac42b15c9 0x102a23bc59508ee))) (q (q (w 0xa1a62bc6a718ae 0x265a3afc6a70ebe 0x2c142e44d459ad6 0x370e2ff85c6960b) (w 0x32ca725cd5d12c1 0x25a44b1877b13e2 0x1a9c07d8d5d06ca 0x32ce11b83970d4a)) (q (w 0xd92730ca0113c9 0x8dc2ff86371386 0x233a735c6a30d4e 0x10ac5a14e6d8c12) (w 0x147c2fe88391a2a 0x1a9435188cf11ba 0x35414c4b438cf6 0x147c4b14e71819e)))))) (q (q (q (q (q (w 0x279273dc51d1cf3 0x171273fc31d14da 0x280468a4e81937e 0x3ec1ca8afa9d0b) (w 0x147c74289e495f7 0x3a3671d88dc9d0b 0x3a3e48786bb1309 0x3a4e45586bb116d)) (q (w 0x2f7c74ac03f0351 0x39aa74bc09305ae 0x18dc2e34e6b81f6 0x14e40c34e99846e) (w 0x24d274dc1a10352 0x24e274ec8fb0d76 0x2c9274fc8fb0d72 0x3a8635286a10a96))) (q (q (w 0x2b2a4e1c9c306c1 0x129c0f94ea3836e 0x2b625380ac83e7 0x209a383c4a70e0d) (w 0x129c53f4827894e 0x1dfe253877e94ff 0x2b12388c4a70e21 0x129c5244ac5894e)) (q (w 0xcbe253832e9493 0x27ba53ac4a714e9 0x129c53e49ef894e 0x2a4e2538a9294fb) (w 0x2e9a5cec4a71739 0x129c00e4ba7894e 0xe9625383a4803b 0x2c6a4a5c4a71295)))) (q (q (q (w 0x129c4a14b1b894e 0x6e253801a9287 0xcca009c4a70025 0x129c5634333894e) (w 0x31462538c50958f 0x34f26c5c4a71b15 0x129c54a4d3d894e 0x132625384c8952b)) (q (w 0x3812571c4a715c5 0x129c70d4e05894e 0x2f8e2538be29c37 0x36826d6c4a71b59) (w 0x129c6684da1894e 0x20ae253882a99a3 0x2eaa51fc4a7147d 0x129c1384bab894e))) (q (q (w 0x33625380cc84e3 0x230a111c4a70445 0x264a253c23d046e 0x1aec4844ea58d6e) (w 0x1adc4834ea792fe 0x3a9675289849d53 0x3aae48686b91321 0x3ab648686bb1305)) (q (w 0x3abe48586bb1301 0x101a754c6b91d51 0x25fa69bc1e71a6e 0x2352758c9890d6e) (w 0x260a759c8d90d6e 0x26ea75ac9910d6e 0x17cc46c49bb8c02 0x258275bc9bb119e))))) (q (q (q (q (w 0x258275cc9010d76 0x3af64b28ebb8d6e 0x24e275fc5770569 0x3aba760c9350d6e) (w 0x1ae44624ea99d52 0x3b0e6ae8ebc9d5f 0x243a68ac51f1a29 0x179a762c9930d72)) (q (w 0x1bc42054ec78cca 0x97438f4ec983ce 0x3b2618e8ec884bb 0x1a8435386ed198d) (w 0x262435c89089d97 0x17a62f484009d9b 0x1af43804ecf8cca 0x3b4e2be850c9da3))) (q (q (w 0x262a76ac6b912c9 0x1adc4c34ed78dda 0x2c2276dc9951db3 0x2c044c44b098de2) (w 0x258c66f896a9dbb 0x3b6276fc4471d7a 0x3b864c789950a46 0x259a761cec31d65)) (q (w 0x18144b48e6d1d96 0x2d0e5a188da9dc7 0x3b9635286a71d09 0x2952773ca011a29) (w 0x24f47478c3b9876 0x357446f4ee990fe 0x2c045278d149dd7 0x3142777c9951ddb)))) (q (q (q (w 0x25f449c4ae395c6 0x2e224bec93b127a 0x3bc607d8b898a96 0x3bc449e4ef39d4a) (w 0x3bc67788ec49deb 0x3bde76d80c31d65 0x25aa735ce6b12d1 0x11145b74ef99dd6)) (q (w 0x35747354efb8c0a 0x3be477d8e6b9d0e 0x3bf677c8efb1686 0x3bfe35086ed0e7d) (w 0x2d9a780c9e513e6 0x345475c4f039b76 0x36ec4f2877b13e2 0x3bf635286a71dfa))) (q (q (w 0xe5c46f8efb1685 0x30c7814f059dfa 0x3bf609e8efd1e0a 0x1b0275fcebf19bd) (w 0x18143328b6f1832 0x2d0e7358b429833 0x2d0a735c6c10c0a 0x3be473586bf1d9e)) (q (w 0x39ae6a186c09687 0x175c6e888df1ace 0x3bf409e8b43072e 0x1a9c74289689687) (w 0x3b944b14ecf8d4a 0x24fc78089989dcb 0x25aa780c6a71336 0x26644c7875d1d42))))))) (q (q (q (q (q (q (w 0x2e24772475d9336 0x148c2878ecf01f6 0x3bf45a186090d82 0x2e240618e129713) (w 0x4f45a186091b72 0x2e262238cde9687 0x15fc77ec6690159 0x3c0e5ce86e50dc6)) (q (w 0x3c1602980570a15 0x3b92761cb431d85 0x32cc4644f079bc2 0x3b0c66f8e8d1e0e) (w 0x3c265a18ef9088e 0x3c067848b5d1e01 0x43c3e8870f15f5 0x337c2858d15131a))) (q (q (w 0x1a94752893d12d2 0x3c2e7808b43088e 0x24dc4978b5d12f9 0x3c245a186a11e0e) (w 0x3a1475e497d9e16 0x3c044be8f0999be 0x2d0c22386a50d4e 0x24fc6f08ee092fb)) (q (w 0x3b86767897d1686 0x3c1c2c38e851dbd 0x3b7e5a186a50d4e 0x3b0466f8ef5126d) (w 0x143c7678ee11dbe 0x25f65a1844712fa 0x4f44be8a1b1ba1 0x1a9c742896a92fb)))) (q (q (q (w 0x30247794a1b8d4a 0x30265a1813d1d62 0x1a9c07d851d167d 0x235a742ce8d0d4a) (w 0x3abc46c4cb39966 0x337c7428cb29d5f 0x286c5a184471d86 0x141c70288be9967)) (q (w 0x3ec28e8b3f1d8a 0x286c5a186a50d4e 0x73451f8cb312fa 0x142c2828f050d82) (w 0x2d0c223897d1966 0x3bc259fcee51812 0x3b9459f850f1a86 0x25f450d8b431812))) (q (q (w 0x1a9c50d84471e12 0xb6a50dcb430d4a 0x1a4c46188d3011e 0x18a441c86450cc6) (w 0x152c5f1821d165a 0x339c13782210a3a 0x1b941bf88d70afa 0x295407d86c11522)) (q (w 0x237471a8d4307be 0x1a9435085d711be 0x286c1cb8ef712fa 0x3bba4bec13d1686) (w 0x26644cd896b0c6e 0x286c4be81370186 0x25f609e86a51686 0xd8250dc01d0f2d))))) (q (q (q (q (w 0x19945134b3f87ca 0x2f8e3518e989687 0x74604c0131005 0x199452a4cb38036) (w 0x4c00e88209c0b 0x744044e858036 0x2b274cc0130036 0xfa41c34ec384c6)) (q (w 0x3b3e0c08e84870f 0xb5a76fc9c10b95 0x16422d4ee1853a 0x3bbe33585ec9dcb) (w 0x2292778c6450e11 0x2ddc4134ef392fa 0x10ac3008aa69deb 0x1a8c3538969046e))) (q (q (w 0x8dc66186d89def 0xe4c780c6ef0a96 0x1a9c46f898f1336 0x111c2854f078d42) (w 0x3c1c49f4f09825e 0x1de42158c369e0f 0x17f458b8efe986f 0x226441d4f0b8856)) (q (w 0x3c3e7848eda9e1b 0x178e56f85e315fd 0x3c3e29486051e1d 0x2664788c3931d95) (w 0x1b0478788df1336 0x3c1e7838ef30a52 0x374e56f8dd315fd 0x3082783cf07127d)))) (q (q (q (w 0x9fa787c6a30c02 0x17aa5abc40516ae 0x99c4528d7d1cca 0x111a789cedb0c12) (w 0x142c3608f158c12 0x3bcc78bc527025e 0x2c5a789c97d1e26 0x18dc7854f198856)) (q (w 0x3c6e1338ade9e17 0x266a783cf131e0d 0x1b0430289991d96 0x2da449f8dcf11be) (w 0x25f44528b670a4e 0x10ac28d84e29e27 0x17f458b4f1d8d4a 0x2404785890c962f))) (q (q (w 0x3c4a785c6a3121e 0x25f445285271afa 0x3c1e7838b6916ce 0x37444518ecb1141) (w 0x348a789c97d110e 0x282436b4f1f8642 0x233c76589689413 0x3c8e77b88dc9e43)) (q (w 0x3c967918ea11e41 0x25cc4a88c6712cd 0x3c8c79288db10f2 0x235c765898a9e4b) (w 0x852792cf231e4a 0x4ac056421583b2 0x2e741bf838104d6 0x146c4b0426b9c6a)))))) (q (q (q (q (q (w 0x331c4c54f278a22 0x3c8c7928dcb1e4e 0x3a82792c6a10d4e 0x235c46e88db1b96) (w 0x372e7928dc90726 0x235c4c68f111315 0x3c1c77d8dcb1b82 0x19942f486c09b97)) (q (w 0x3c1c6e58b710bd3 0x3c9678789669e23 0x2a9e35186a7154d 0x28442054f298856) (w 0x18146e58b709423 0x27cc4e54b719e22 0x228c5e986ef06c2 0x225c4488dd1113a))) (q (q (w 0x216c4be86a10d4e 0x173c5b884ed0d7a 0x149c6e946bd86d6 0x2dc435e86051e26) (w 0x272e28d8ea08d7b 0x24bc375851b1649 0x152c36086051276 0x223c49b8527127a)) (q (w 0x1a943508b710d7a 0x1adc44f46bd92fa 0x195c5f84b719136 0x152c5f34bf18782) (w 0x3a925f3c3611362 0x3b0475883931e02 0x372e35086a71d66 0x228c5e986ef17cd)))) (q (q (q (w 0x1a843538dd1113a 0x149c57f4be792fa 0x2f9c750c4471ba7 0x3a844474be79b96) (w 0x25f435e8dcb17ce 0x2f9e77d8f128d7b 0x1de44df8ecb1e49 0x372e11b86a706c2)) (q (w 0x3c0641c8f191dfd 0x3c8c7718dcb11b6 0x14a436085ef0d46 0x3b8e2898f0c9b97) (w 0x237446d88391dfe 0x372c6e4839311aa 0x3c1c35e8efb17ce 0x14fc06785aa97cf))) (q (q (w 0x27c407384e302ce 0x1fec5a282091b97 0x144c5f1863704d6 0x24bc734893d0856) (w 0x223c46489350a52 0x1a8c77d8be71276 0x3c1c35e897d0d4a 0x2a9c2158ebc84d7)) (q (w 0x14a436085ef046e 0x3acc7608b710726 0x9ae35e897d04d6 0x15dc6e982b50d81) (w 0x3c4c44742b58a46 0x15dc4be8b87056a 0x3c1c35e826b1712 0x38d45ce8a7484d7))))) (q (q (q (q (w 0x152c5a68f1c856b 0x3a9435ec6a10dde 0x36ec7608eb11d7a 0x18dc2158b18969b) (w 0x3a942f78ebd0dda 0x14a470a86c11d6a 0x36ec7608b71169a 0x2c664be86a30d42)) (q (w 0x148c44e86bd1129 0x2d364be86c11146 0x337c44e86bd1145 0x223c5a68f15112a) (w 0x2c6478b8b1912fa 0x3bd2135cf0704d6 0x35434c4b19876a 0x18145a646978d2e))) (q (q (w 0x226c4be888f1e26 0x222c35c86bb113e 0x1aec46a4b4d92fa 0x1aec4bf4b87918a) (w 0x3ab47658e8e97cf 0x3a746e784451346 0x1b626e9cb871d52 0x4c6d64eb38a96)) (q (w 0x20a64148de89b5b 0x6c41b882f11da1 0x1f7462b8c75080a 0xd844d8879d0ef2) (w 0x1bb477b43718d4e 0x194385828106e2 0xd843af87790092 0x3c1c6e984ed0d4e)))) (q (q (q (w 0x3c8433d8e690642 0x173c11b826b1b9e 0x233c2fe8f0086e3 0x1a8c33d837111ba) (w 0x1d7e3508eb286e3 0x1d7c420877d13ed 0x374c29386a71a8a 0x35123afcdcf169a)) (q (w 0x374c293875f0dde 0x39f4794475f969a 0x2a9a4fbc9671cd2 0x10ac3008aa7846e) (w 0x19945138963169b 0x374c6e7875f13ee 0x289c35e88d68ebf 0x237446d88cf0cca))) (q (q (w 0x9ac6e983710ebe 0x8dc79443719e0e 0x23245a6892e8ebf 0xdc61358dcf06e2) (w 0x1d7a4fbced51201 0xdc475789f71d6e 0x226a1b8c26b1b9e 0x2b23afc88b0d76)) (q (w 0x59c7498a2783f6 0x1d7c07380ff1b32 0x2f9c7854b4d92fa 0x1b042948efb0d7a) (w 0x25f43af8e8f1d72 0xc4c2024be78c12 0x1d40564c578792 0x31d60b08167025a)))))))) (q (q (q (q (q (q (q (w 0x2c5a6ccc01b1031 0x19944508eff0c6e 0x10ac44e85770dc2 0x1a8c44a88a30d7a) (w 0x2f9c42d8be712fa 0xdc4304826b1e0e 0x223c42d8e9c962f 0x9ac4be8609162e)) (q (w 0x1ae444f437186e2 0x1af47664b179116 0x3b1422389f719be 0x3c1c1b88e9f1d52) (w 0x15f46f4426b84d6 0x1af629388a486e3 0x2f8a5f3c12f14ed 0x1d7252dc63714b6))) (q (q (w 0x1fea3aec98f1e4e 0x144c5f18b451b96 0x25ac46f86370856 0x1a94351875d130e) (w 0x25f445282071336 0x181471a8ac71332 0x2d9c36085ef0c12 0x3c723aec97d114a)) (q (w 0x18042e48dcb949e 0x237c215854b046e 0x39944c78d5512d6 0x22944cd875d0a52) (w 0x1d764be86a316ce 0x237c215838b154d 0x1b042f7896b1222 0x1b043048ef30bc6)))) (q (q (q (w 0x2f4c7874aa78eba 0x1af45534b67910e 0x1b0235ec97d0eba 0x31c0d1475d9ace) (w 0x221444e820517fa 0x1b6c07f86eb0a7e 0x1df441d83670dae 0x17fc2e387fd0fee)) (q (w 0x22844438bd30c6e 0x366c61680ad04ce 0x376c0e6837f1c0a 0x1a9c1c086e500a6) (w 0x228c1ef86a30d42 0x1d7e4be86bd0ebe 0x152c45086eb1649 0x306c44e88950cca))) (q (q (w 0x1b04451850f0a46 0x222a553c6a50d42 0x1ff43be8d671a3a 0x221c5e988951e1e) (w 0x25f43af8aa70c12 0x31c21a475f8d7a 0x105c235846f1636 0x49c0a881570b02)) (q (w 0x1b941c080a1040e 0xf7c6dd8e1b04d2 0x17ac02a8d9b1c3a 0x3a9a134c6c11cca) (w 0x17f431b842b0d02 0x9a47568e8f1d72 0x399477d85e50cae 0x1d7c35e86c11c3a))))) (q (q (q (q (w 0x1b5c375890884d3 0x3a3c31b86a11a3a 0x1ff43be86051d5a 0x3ae478787f71076) (w 0x9a43048b87046e 0x117a21ac6bd0eba 0x1642d586818956 0x215c5a6853f09be)) (q (w 0x82c68e83670db6 0x1df43d8883b086a 0x3c3c3fe87fb0fee 0x366c31b842b046e) (w 0x3ab47478eb9170e 0x1af435086a70eba 0x181430485ef0ebe 0x18ec152443584d2))) (q (q (w 0xecc1db811711ea 0x9f42a08549117e 0x138c57c810100ca 0x1ec44f8836708be) (w 0x1ff43fd877d0ede 0x10ac11b8f0f1dee 0x25a44cb88dd0962 0x25544bb8ee9131a)) (q (w 0x1af41fc86a50d4e 0x9a430286090bde 0x1d7c21a85290a1e 0x14ec0d183bc84fb) (w 0x160458d80c70a6e 0x4ac61d8417015a 0xdf4029815102aa 0x295437285e117ea)))) (q (q (q (w 0x31e29483df1b36 0x27c4271854b1d4d 0x2e1c2158be30ff6 0x9f40638ead1d72) (w 0x181421a850f0a52 0x1a9413485ef0c12 0x59a063c6bd0ebe 0x39c02c88bf03fa)) (q (w 0x27c459b845f15f2 0x1ff43fd877d0f62 0x12c421582370b92 0x25a446e890f0a36) (w 0x1d743518d45131a 0x1b0430485ef0d7a 0x9a63af80c70a4e 0x39b42a586eb14b5))) (q (q (w 0x17bc350896312ce 0x1bac4e5427d8c0a 0x242468e88d6886b 0x17143fe877d086a) (w 0x17bc3ae86a30c6e 0x9a413e842b0c12 0x1d7c06385270d82 0x152c6e546a38d7a)) (q (w 0x236c73e898b1e4a 0x1824134827d0d46 0x31c29386c10c0a 0x149c3608ebf0ebe) (w 0x31e35e875f018e 0x229476d8ea116d1 0x182c4df8b6684d3 0x10d478e88a10f9a)))))) (q (q (q (q (q (w 0x1b04451854b112a 0x9a444e8d4312fa 0x25f40638b71162e 0x2c5c5b883df1522) (w 0x9f64be80c704d2 0x81c3398d3b082d 0xc142c080ad08e2 0xdfc372812f0256)) (q (w 0xf7c71a838114aa 0x3abc11b8f0e8d47 0x3aac3e6860b137e 0x152c4fb84351e3a) (w 0x1b043518ecd1d8a 0x9f44be80c704d2 0x105c5628eb48d47 0x14c0aa812b086a))) (q (q (w 0x3af475483811d4a 0x9a475483df0a4e 0x9f42938eb112fa 0x10d613586a3018e) (w 0xdfc1468a950c19 0x38741ef8bfd1c6a 0x2e24754428d8416 0x9a413e8435051a)) (q (w 0x31e135897d018e 0x9a610381f50159 0x1b5a135c48f0abd 0x368414c427d968e) (w 0x204160428d84ce 0x15fc05640818c82 0x123e2558458886b 0x41403781fb02bd)))) (q (q (q (w 0x4c00e8d9882bf 0x1a9e07f8d1a8d47 0x1b9235ec0730521 0x2ab40344435886a) (w 0x7ec524406988b6 0x1d7e18a8c408ebb 0x25f608181051011 0xe4c4cd86ef18cd)) (q (w 0x263c49f88df12d6 0x272e440895912f6 0x27de11b842b1a9d 0x296e1338e651b69) (w 0x2a563e587ed1611 0xd8252dca5b1395 0x2e4443640fd81fa 0x3072553c04b009e))) (q (q (w 0x89c07e4b17893a 0x7540ef8700968f 0x3760ba80dc969b 0x5d62a680ff175d) (w 0x10125b3c3150815 0x71c0d04b69862a 0x2f0c0564b719d36 0x1d2a5c3c01502fa)) (q (w 0x7bc0d04bc3816e 0x88617e822097c7 0x290a17ec3a706fe 0x2d3a521c9ab1372) (w 0x306e07f8e2f0d5a 0x2b0260ec42b1a2d 0x34142e44c3b99fe 0xdf2620c5ad0856))))) (q (q (q (q (w 0xa5a682cbd91d86 0x7bc5134d17844a 0x1d40fd815c944f 0x5740f780ac9a37) (w 0x350e03981051a36 0x353e08281031041 0x2a562a68a9515f1 0x2b23aec75d02b9)) (q (w 0x904148832b0672 0x134c06c84f69acf 0x5e60bc80e49b33 0x1fc41c18263015a) (w 0x220c68d875d00e6 0x298c0bb475d94b2 0x484398899b0e82 0x20ec5c8818b01b6))) (q (q (w 0x1f443e587d30e92 0x13942b3856b0f8e 0x78407f854d0d4e 0x10ac6f840db8996) (w 0x345a090c60b1332 0x10ac50785c9049a 0x1ef409085ad0be6 0x1f543eb8a390f5e)) (q (w 0x1d7408781571722 0x55e4b5843d0a1e 0x4140818a590fe1 0x36c460815702a2) (w 0x10f4287836b027a 0x261c49f8db712d6 0x272c4c789950a4e 0xc7c38040db94b6)))) (q (q (q (w 0x5840658a4882af 0x30ca0bbc12f02c6 0x3b22b5c5ad0bea 0x2f8a076cb4706a6) (w 0x57c05646a782f6 0x1ab435489c282bf 0x1d761a78c3a8e63 0xa624e1c05102c5)) (q (w 0x2a52524c60b0666 0x182c5344a5b83c2 0x6e406c8abc94d3 0x26e45c884f109ce) (w 0x8fc3d587ad0fa6 0x10ac6a6845b045a 0x17cc09e84cb0a26 0x31b464d4a95887a))) (q (q (w 0x2d1e11e8368957b 0x2aca5f1c6c70eb9 0x283c2718c1f0eae 0x274c4dc862b0cb6) (w 0x1eac3d688591a5e 0x1b044cc81210962 0x89411e88f714d2 0x17cc21e8d4d0856)) (q (w 0x2564440836b152a 0x14444ca85ad12f6 0x3c244c384cb131e 0x25ac06d89cb1afa) (w 0x2a5457f89868243 0x48402c896b088e 0x26544ac888106d6 0x36e06d89cb1afa))))))) (q (q (q (q (q (q (w 0x23aa090cd5b0e49 0x14e4135465b8856 0x2440d481a1008a 0x1f343548e8084d7) (w 0x272e05f874a8eaf 0x2a6254acc0d16d1 0x7645464a998252 0x2ace07f89bc951b)) (q (w 0x2a62606c253141d 0xf542034a998206 0x94c60043d581fe 0x30ee2678b609867) (w 0x326e0be8df50035 0x612505c6ab1415 0x146c5844185838e 0x303e0788c0e9a2f))) (q (q (w 0x356e26584cf0245 0x17f42158d7508b1 0xe9c0c283ac9aeb 0x35f61588012830b) (w 0x17aa6d0c32b1c7d 0x12a46054dcb84c2 0x32b2254c63b063a 0x4046714cad81e2)) (q (w 0x30ee0788c3a99c7 0x10cc6718a0109d5 0x29cc6714dd38202 0x96a539c1010866) (w 0xe241ea425b8426 0x18ec2588c0287ab 0x26c40cb4c038bfa 0x1f2c69484e29bd3)))) (q (q (q (w 0x365407e4df18fee 0x27f207ec7250e02 0x20044d64d958b5a 0x17cc2d687270ea2) (w 0x75407e4727887a 0x101c62b80bd0ea3 0x55a4d6c389080a 0x1e8c3be840b01da)) (q (w 0x2f417389c682af 0xe24202840713b2 0x271e3048dca817b 0x65a6e5c7650555) (w 0x33ac6564df594a6 0x36405e4ceb81e2 0x37aa018c031105e 0x35c205ec99f0c8a))) (q (q (w 0x10ac4b540d98cee 0x1efc381822d1552 0x1aac36286430b7a 0x22046d486d90dba) (w 0x374c61d897b12b2 0xe24377834d0a96 0x7a4060840a8cef 0xc437c83c90e02)) (q (w 0x1fbc0cb89bd045a 0x210441f89cf0efa 0x22046778677106a 0x30ec377897b12b2) (w 0xe241a6854b1ba6 0x2e544f681968183 0x3043cd89ab13b6 0x24fc37780db1222))))) (q (q (q (q (w 0x3064cd898f0a96 0x263c060851b12d5 0x36667780d88183 0x36e23e84830b99) (w 0x107c20d8ae51121 0x11f64498360883f 0x3922241c3531875 0x99c14946779356)) (q (w 0x26a419447038c12 0x279472b8ace8653 0x27b608783809353 0x5ce26684cf02e5) (w 0x30ee4de8031032d 0x397c1b1854518f9 0xd044ab4c7d9356 0x36043464957904e))) (q (q (w 0x37ae03282868d1b 0x3816210841b0b95 0x102270dc0231a69 0x102619284b71616) (w 0x2c2e4ba83330521 0x1c92717c29d0579 0x8240b34e4983c6 0x395e5ec8a7500ea)) (q (w 0x35a2070c0e1075d 0x151436c4d698be6 0x132c2898bc69d03 0x107421085d29d1f) (w 0x18dc6658e669d27 0x14a457f4ccb8856 0x274c5998a189ccf 0x399e2238e669667)))) (q (q (q (w 0x13a274dc31d1a3d 0x5a429e4da59b4a 0x1f2c3fb8da68a7b 0x18dc21586d71076) (w 0x332e2fe8cca9d3b 0x31f2098c13102f1 0x10b40bcc9db1a92 0x2d7c2a980fb1556)) (q (w 0x157464d4c7d8a3e 0x30c45ab4e9f8ab6 0x3a86019889296af 0x25e2752c4b90d15) (w 0x17fc6b14ea79c7a 0x5f474f81a49ac7 0x106c21085c49d3f 0x1df432a81169d57))) (q (q (w 0x3abe2dd84e89d5b 0x2d5a643c1d7190d 0xfec39e870b0f3a 0x2bb43bd87791362) (w 0x19c28f80fb159e 0x6c0098a1a96af 0x1d4e3a982589437 0x39c758c51315e1)) (q (w 0xc9418987509d67 0x1e8c3be8405080e 0x3ad61a689e48ea3 0x3282724c1d71c91) (w 0x369c2e280eb01f2 0x3ae28f842b0bfa 0x36e207cc4d91379 0x2dd45994db98c16)))))) (q (q (q (q (q (w 0x1f1c599c43d0fa6 0x2bc25bac4cb15e2 0x2bc628989bd1402 0x2b25e1c0491785) (w 0x3d40a34eb98656 0x77c2054ebd83b6 0x2b275fc32503bf 0xd8a760c053026a)) (q (w 0xa42761c0f106a6 0x14945e54ec580ea 0x276606389d89797 0x379a417c0c7105d) (w 0xe546f04de7840e 0x3b2e2918d6a9bc3 0x283a64dc3b51935 0x13c58b4a0f8d6e))) (q (q (w 0x3a3e35b8e8e962f 0x36c2684c0c71a11 0x31c6094ecd8dda 0x35a635b8d689827) (w 0x29926b9c5fb1ae5 0x1bc46124a65846e 0x2fe635d8bf8984b 0x359a768c6f11e3d)) (q (w 0x1aec6064d67802e 0x2da61c98b68981b 0x30ca5b3c39316cd 0x346a14c338bea) (w 0x33ae1a98cea9a87 0x23fa74fc3b51d3d 0x146c6a348ff818e 0x38b60668e2c9a8f)))) (q (q (q (w 0x178a525c5f31495 0xed45c345e38a4e 0x32862108ca0970f 0x386a54ac3931529) (w 0x1bc42544e1b8162 0x272e24d89ca8953 0x31626b0c3951ac1 0x31c3ae4c598bee)) (q (w 0x9de06382768ebb 0x2c2a204c6f10811 0x1aec3974b0b9c6a 0x34fe0638d3e8e5f) (w 0xb22393c6b70e4d 0x1a9411842c98142 0xc61af80308463 0x30ca0bac51102e9))) (q (q (w 0x1adc52546a58d72 0x1d7e1c9875e9497 0x399a619c0491c35 0x17cc6204e1b9e36) (w 0x2f8e0638be29883 0xb22204c1e90811 0xe4c0ab42c988d6 0x1a36186868c82af)) (q (w 0x3692118c4cb0461 0x14d26d2c4310c72 0x154c0754535899a 0x3ae31b851f164a) (w 0x228a733c92d1005 0x176276ac985025e 0x30276dc04f009a 0x3b2774c529018e))))) (q (q (q (q (w 0x23a43fa4ef39456 0x28ac0cb4ef59a3a 0xc7c6f54a2b933a 0x10e02184229bd7) (w 0x180421486431aa5 0x35844498cfe9aa7 0x19346424d61818e 0x246c58f4c85897a)) (q (w 0x235c58689889237 0x3bfe63487729def 0x246a780c64d0d3d 0x246e08c89cf0fa6) (w 0x17e62fb85f9119d 0x17e446c860312c9 0x180e2d985d28bf3 0x2caa1d1c3a30341))) (q (q (w 0xa12595c545099a 0x1efa142c70f0ec2 0x150c783c6490c6a 0x2c4e58983688a87) (w 0x31244fc4f0b81e6 0x1952624c2370c02 0x236a773c4cb1dce 0x326c4014f0d863a)) (q (w 0x2cc2787c8f1019a 0x33408b4b31846e 0x21043be89a89e23 0x78c186868d0e02) (w 0x3c4e3a3840503ae 0x28aa78bc6b10b95 0x8cc54b4a2b847a 0x95c12a8b38952f)))) (q (q (q (w 0x206259cc37306ea 0xda278cc015001a 0x151464c4f1b81fe 0x224c11583609933) (w 0x8ec1b446f98df2 0x3c7637c823b8202 0x27a278fc0cd1005 0x171267fc34f19fe)) (q (w 0x326465085c90452 0x3c8665085c88453 0x3a02750cea1159d 0x154c31e4e818d8a) (w 0x1b0c23f86fe8c7b 0x1b6436e8b95191a 0x11fe4ed8e811372 0x21b2791ca911289))) (q (q (w 0x3c9644088711522 0xe6663c87770731 0x14d636285450a69 0x154c3bbc6430db9) (w 0x31e67408da9143e 0x3ca64778a9111d9 0x241a324c6490db9 0x3c8c4ac4f2b9522)) (q (w 0x15945574f239292 0x1a1c22984b89e5b 0x114e04b82f50d16 0x3a9604b82f51d49) (w 0x1b8a797c6251695 0xb40414f319706 0x13ca799c2bf057a 0x28cc226856f027e))))))))) (q (q (q (q (q (q (q (q (w 0x1f0c2298ea51926 0x20c38d871d0f4a 0x1a2c343802d08f6 0x1f2c3ee82bf057a) (w 0x20ec41e87d30ede 0x132c31f88351082 0xb617782f50a2a 0x1a2c343844d1d49)) (q (w 0x1da43e9881309e2 0x1f94799856f0ece 0x1bd437f87210f82 0x113617782f50f7e) (w 0x287a279c5530c91 0x288a324c94510da 0x1ebc22e46878a76 0x287c6a58c908ed3))) (q (q (w 0x1f0e6a4863d0f4b 0x1b94371857b1df9 0x1274698896c9447 0x8cc70687fc9d4b) (w 0x3ad2706c5f50ad6 0x288a77ec8410efa 0x215c5658f35815e 0x2a9c7528efd1e6f)) (q (w 0x1b942b288350fa6 0x2a4437186651d52 0x182c4ad4f398782 0x1b942bd8a230666) (w 0x3cf608c8cf89e77 0x202479fc0fb0996 0x3d0600a800d002e 0x3ec4118d0d1379)))) (q (q (q (w 0x3400b88091a1b 0x3cec42b8f43802a 0x159479c86d70c52 0xfe409e89330dca) (w 0x208a79cc3c11522 0x159479dc7730fa6 0x3ec4898983137a 0x24cc1e0890d1522)) (q (w 0x23527a2c3f9027a 0x3ad479d8f479c96 0x3cee37285651522 0x3cec48188551e6d) (w 0x4f449983c11e72 0x33e279bcf4507f2 0x6dc79580fb0996 0x3aa479b83cb0362))) (q (q (w 0x1b9437185650cca 0x24cc1e08f451522 0x258279bc3f9027a 0x3cdc28f85151522) (w 0x35a44804f378782 0x1b8c332890b1e73 0xf244868f2b01f6 0x3cde1e08f3705e2)) (q (w 0x125c10189e316a5 0x36b445b80fb069a 0x18a436d85551e7e 0x3d04199860b12b6) (w 0x80e2618efd1d52 0x288c1018f3f1e8d 0xfe409e89331e82 0x1b942bd85651bb2))))) (q (q (q (q (w 0x1b8c3328ea90cc6 0x3a8a101c3c11522 0x288c2658cf9015e 0x215442b8f2b01f6) (w 0x4f449982031206 0x1b942b283ff07f2 0x2a4437186651d52 0x1a7a101c3c11e6e)) (q (w 0x256e19984978c16 0x3cac48580fb1e71 0x1b8c33282f10792 0x14544b049e38782) (w 0x278c1018ea38a3e 0x1dd2101c3c11522 0x3ad428a87758232 0x80c7a249e381f6))) (q (q (w 0x19264b686488407 0x14545af4ea99a1a 0x3cde23a85531b5a 0xf2c7a18f351d51) (w 0xfe409e89330792 0xf0437285651522 0x1f4c74789009d53 0x3cac48589e50ee6)) (q (w 0x1b8c33286e50aca 0x3ec28a8f3c9e57 0x11d479b8dad07fe 0x15ec3318f2b1d52) (w 0x1b943718dd90aca 0xfe409e89330782 0x1aac36186c51e8a 0x80e10186ad0d42)))) (q (q (q (w 0x361c75a81e314d9 0x3c94791896d0c92 0x3a0436b8d0d0dda 0x159477e8d490c7a) (w 0x1bb42c38a910dca 0x2cac2a987a48c93 0x1bb46a480fb16be 0xf241e5864894db)) (q (w 0x5e43cd46498782 0xc94686ca6b0816 0x2d7c2a980fb03c6 0x6dc67c4d878dda) (w 0x3ec6864dad8362 0x34363768b5f0aa6 0x187c3be86b113c9 0x352431688351082))) (q (q (w 0x27947508a328c3f 0x210441d877d0f96 0x1ee439f862d81f6 0x36b456582ef0c3e) (w 0x2d7c59585531b0e 0x159432b84cb0a2a 0x2a4437286e3120e 0x23f442a80c701f6)) (q (w 0x24cc1e086491206 0x80c37683f9027a 0x1b0c6c38c888c3f 0x4f420f80fb0d8a) (w 0x127c5488ea48c93 0x1e92324c6a10c92 0x1e9636286c30dda 0x3c8c3d28a9112d9)))))) (q (q (q (q (q (w 0x322c31e86490a2a 0x1cf44f8879d1076 0x1dec4d889cf0fa6 0xf241e58eb50ee6) (w 0xfe409e89330782 0x1a8435686ed0b0e 0x352c3e084528f4b 0x36b436886490dea)) (q (w 0x145451981d30c7a 0x1cf44f887dd1076 0x26c448385650fa6 0x1b943b9877b0ef2) (w 0x215407d89e51522 0xf043d2890311fa 0x161c1fc813d1266 0x1aac35086ad0dda))) (q (q (w 0x80c30f86c50d86 0x2b40578c788407 0x285c334897f0afe 0x1f4c41d86e50dc6) (w 0x21c43b989b1139e 0x3ad44b788731292 0x24cc1688de1069a 0xf241e5813d07f2)) (q (w 0x242230fc2030782 0x114421f46499bc2 0x2db2228c5dd0baa 0x114435785b519b6) (w 0x2d4c0a3836f0222 0x274c1a680fb018e 0x3ad43bd873d0ee6 0x21c44b787050f52)))) (q (q (q (w 0x15fc05680af1cf2 0x273c3e98a1712fe 0xd3475a89890ee6 0x21cc32b86690cca) (w 0x1bbc1ff86e50dc6 0x24cc1e082d10c3e 0xf2c1e483f9027a 0x32522dac2030c92)) (q (w 0x18f47408d4b1922 0x26c43ce883b1a92 0x3ad44b7894910e2 0x24cc2da86ed1bc2) (w 0xf2c1e483f9027a 0x2432101c2030c92 0x311450f45b59e56 0x154c2da8d491a96))) (q (q (w 0x4f44998a631d02 0x215447e890307f2 0x20ec1a780fb0c92 0x16d230fc6551362) (w 0x19241a7861f0dda 0x80c1e283c70786 0xfe409e89330782 0x16d60878a868407)) (q (w 0x3a044db461f955e 0x376c61681a28da3 0x167c5118381011a 0x2a4430586c117b2) (w 0x3d1a3d2c6e50af6 0x155445b48fd9522 0x143c2cd8b5f0f4a 0x3a6447e860b0d82))))) (q (q (q (q (w 0x1b945488dd9027a 0x22a2595c6e30cc6 0x19343be89db1b3e 0x6c3ed87d50f4a) (w 0xe040878139155e 0x1b045ec859d12b6 0x2a446ec80c70c16 0x198c372857b0aca)) (q (w 0xe1c0c3459d8dc6 0x10409c826f0346 0x4621b800f0022 0x1f4c7478b5711b1) (w 0x32142538acf0ee6 0x288c0f9808d0022 0x1b942bd85651bb2 0x199409e859d0cd2))) (q (q (w 0x14fc2aa8a910dc6 0x80c1ca851516be 0xf041018bd90782 0x8dc31483e4830f) (w 0x4424c8b311376 0x219c51181f3011a 0x3ec25e8187119e 0x19a4372857b1bb2)) (q (w 0x1b8c332813d0b3a 0x2d7c29f85551522 0xf0410183950a2a 0x23675687da8023) (w 0x9bc3cb8e8f070e 0x6c00e81391006 0x22d20c3c13d0026 0x61c00888a713ee)))) (q (q (q (w 0x2d7c29f85550b3a 0x198c59584cb0a2a 0x15942bd86690cca 0x376454886e50dc6) (w 0xe5410183c1027a 0x343c747401181f6 0x259c4c881879d62 0x3a1c46d44999b76)) (q (w 0x1b944c185650932 0x80c1e080111522 0x6c416f401181f6 0x1e7441d87c285bf) (w 0x16767408499872a 0x1f0e4b6886d1899 0x147c77686ab1d39 0x258431b8b2b8bfa))) (q (q (w 0x2db64c08b5781f6 0x2db46dd87c311a9 0x80c1e08f231522 0x19523e1c0110b0e) (w 0x126656584991362 0x11325b6c1bb1b59 0xb631f802d1a92 0x2d7c2a28d870931)) (q (w 0x30ac625444d872a 0x126628a84ed154e 0xf44019800b0f25 0x1954519803386a2) (w 0x26e47618acf13ca 0x3a943ed87d50efa 0x14545b684ed089a 0xe5407d84990996))))))) (q (q (q (q (q (q (w 0x344420f4793818e 0x2a1a20ec0c7083a 0x19cc31288cd1bb6 0x187a20fc67b027a) (w 0x3ec24c8c7d0faa 0x132c28a841d018e 0x233a30fc395027a 0x3ec24c861f189a)) (q (w 0x132c28a841d018e 0x107c6dd8395027a 0x26c17183c5022e 0x1b8c2b2841d0f26) (w 0x13b426585150dca 0xf0409e80110f86 0x3a92008c20306d6 0x338445b409b893e))) (q (q (w 0xe043d2842b021e 0x3a64360859b12c2 0x260c47e86630c16 0x1b945488dd9027a) (w 0x339c056441f8dc6 0x2b2c1c380af17b2 0x187e1b583c1022e 0x15143c9c5531941)) (q (w 0xd3c67f8b6119b6 0x12642bd861f0d8e 0x33e4089810f16da 0x3ec1ff85150996) (w 0xe543728565018e 0x80c00886ed083e 0xcc273461f8782 0x26e456789e50caa)))) (q (q (q (w 0x3a943ed87d50efa 0x1264548836b0c3e 0x44c09e841d16da 0xffc28a84cb19f2) (w 0x1b942b280c701f6 0x44376841f072a 0x45a019c3c10406 0x43c01983c5150e)) (q (w 0x107c265851519f2 0xe5406386e50aca 0x441ff86ed01f6 0x1b02008c2030782) (w 0x2b3a019c60b193e 0xe541178675145e 0x1f0e6ae89628c3f 0x23f626083411e01))) (q (q (w 0xcc615c7c311ad 0xf04616c13d05a2 0x80c6f0897f072a 0x173c77b4c458022) (w 0xb8c17786730c3e 0x18fc68681d71596 0x80c1b583c1063a 0x25244b78d870cf6)) (q (w 0xe540088de110e2 0x173c6268ef698fb 0x23bc41380a30ce6 0x25bc1e0846d18fa) (w 0x45c438894910e6 0x155445c867b0406 0x37841ca86ed16be 0xbbc7994c7d8022))))) (q (q (q (q (w 0x1de4686876d1c92 0x26a4390831d0c7e 0x1ee43df87b71e52 0x45c1e0860f17ae) (w 0x21c44a4896f1b0e 0x155445c85530a8a 0xe5462286ed16be 0x3bda4d4c0111bc2)) (q (w 0xbd4177861f0612 0x18fc68681d71596 0x80c1b583c1063a 0x25244b78d870dda) (w 0xe540088de110e2 0x2a2c24588628613 0x235a4a5c08f1296 0x34340e8894b189a))) (q (q (w 0x1ce416f8acb05d2 0x24b4410802102f2 0x23bc41380cd076a 0x31f4374857f0612) (w 0x21cc07d836b0782 0x361c101811712fe 0x154c438894912de 0x1bb45af85551172)) (q (w 0x446f08395188a 0xc241b88e848613 0x14fc2aa88b91352 0x37844bf839516be) (w 0x31143768011022e 0x75c0f18d268613 0xdc607d875f0c3e 0xc2230fc6ed0c7e)))) (q (q (q (w 0xc260088de11cf2 0x37844bf83951859 0x1676376859c8ebf 0x19544d8883b0ebe) (w 0x21c418483c5078e 0xf046f0896f1292 0x2aba184c0110406 0x2e0a4d4c7d313da)) (q (w 0x23341d488b9076a 0x2a1c0878ddb138a 0xaea616c13d0f76 0x1de44f8876d188e) (w 0x3c1c56787210ef6 0x3ec1cc822f06e2 0xe545af85550a8a 0x28471e858086e3))) (q (q (w 0xdc44778827076a 0x2b2c45c82e905de 0xdac5af83990aaa 0x21c44a4887312de) (w 0x1b9406380fb16da 0x24843718c2d11ae 0x13b42658515072a 0x37841e082030612)) (q (w 0x14ec2c043718022 0xe1c11088cd0392 0xdc41ff8cf9021e 0x1b8c2b28665185a) (w 0x13b41e0898b0dca 0x31c18485150996 0x248410180fb072a 0xaca1b8c0111bc2)))))) (q (q (q (q (q (w 0xea42c083b508e2 0x1ba46ed81cd119a 0x4f461687bb150e 0x160463e86e8870f) (w 0xed40508e3d1d0a 0x187c4778bd7104e 0x155445c838711ae 0x1bb42268b5f05c6)) (q (w 0xdac1e0892106e2 0x2524439896f09da 0x3ec5b68de110e2 0xe5418484cb0a2a) (w 0x80e0088203018e 0x210c64a81e319b5 0x2abc4c481130b66 0x1b9437185650cca))) (q (q (w 0x154c5198a6d1316 0x27c43ce883b0a8a 0x1dec4d88b610fa6 0x19541a78cff0ee6) (w 0x2db410186c7078a 0x3ec4b7894910e2 0x145406383951bc2 0x441e083090996)) (q (w 0x80e41d859c8023 0x78c20580b916a5 0x3452184c0fb18f2 0x25ac1b8c42b1a52) (w 0x18a432688f7047a 0x25aa1c3c4bd0d3e 0x154c64b439980c6 0x10ac389459d8a8a)))) (q (q (q (w 0xe642ce84eb1ba6 0xccc1c386830c1e 0x182c28485730af2 0x3ec441897b11be) (w 0x9d477c43998a46 0x2d4c0a3810f0732 0x80c4cc830907fe 0x27c44df879d1076)) (q (w 0x1dec3bc89b10e7a 0xf241e5834d1d6a 0x2c544bd88811222 0x263c07d83f912b2) (w 0x3be21ccc0111bc2 0x3462284c52316ba 0x200439c85d505be 0x16b43f8802102f2))) (q (q (w 0x2654099824d0be2 0x1eec586838106fe 0x25644bd88810782 0x154c1b580fb018e) (w 0x313446f413396be 0x26640848d870266 0x25ec44083990a12 0x263c1fc8b1512b2)) (q (w 0x25aa099c0111bc2 0x444c381330a3e 0x15bc0f189528267 0x1f4c39e8823028e) (w 0x2d843b9877b0a8a 0xf241a68eb50232 0x2db46f0897b1102 0x2c5407d84cb0a2a))))) (q (q (q (q (w 0x5e600880c707f2 0x26544b5824d1ad1 0x244477c8db906fe 0x441e080fb02f2) (w 0x1454265802c8733 0x12fc2d3402d85d2 0x28471e85850d06 0x23dc5eb8827076a)) (q (w 0x230468681f3005a 0x154c2aa82e305d2 0x2d7c226853f0a8a 0xe644cc81091b0e) (w 0x14545b681791222 0x220409984ed0996 0x31c4ac888312f6 0x24a46f0898f01f6))) (q (q (w 0x441e083f9162a 0x1e741a78308805b 0x4ce32a89b11076 0x336c0a381131941) (w 0x1f7c2a2813307fe 0x132c28a81d319fe 0x80c4cc8509130e 0x1dec4d8873d13e2)) (q (w 0xf141e38655069e 0x3ec4c7802d0d8e 0x2c544ac80c71bc2 0xfe4008888112f6) (w 0xb62a6818a8023 0x139c35586af05c9 0x165c69c87130052 0x316c0a58c6f0ae2)))) (q (q (q (w 0x1b2099c7290fca 0x15c41538d390002 0x1c5c0a58c5b0266 0x1d9439487e50e02) (w 0x2a444c6406d813a 0x15744c64133930a 0x8cc1404179917e 0x133427241f38bfe)) (q (w 0x18941808672854f 0xc061e1890e85cb 0x2422184c4b70b31 0x176a1ccc9210786) (w 0x12ec4c9844f08ae 0x1b8c32b867b0cca 0x39fc190806c87ff 0x165c23b83ff132e))) (q (q (w 0x1c143e087e90ae2 0x102c1b780b90e46 0x79c57d8c5b16b6 0x3ec06383c10266) (w 0xf0c008897710fa 0x274c1a683cb0792 0x1fbc4f8873d0ee6 0x3ad44d8879d0ef6)) (q (w 0xd3450b406d872a 0x3ad43b987d3139e 0x1c143d4845087ff 0x3dc031847515d6) (w 0x19944b489791326 0x1b8c2be86570cc6 0x1b46e08c5b1226 0x25dc43e80fb018e)))))))) (q (q (q (q (q (q (w 0x1dcc4e983cb0792 0x2d6c0f3898513e2 0x2bec1b78111069a 0xf0400883ff0266) (w 0xe5475a877b0e7a 0xf041ff81330a3a 0x4ca036c3950022 0x35aa07bc51d0a2a)) (q (w 0x27b40a3436f993e 0x3ec1ca83c107ff 0x252a226c011121e 0xea475382cf0322) (w 0x109c0388a8b074e 0x33745ea88270356 0x2b2c57288dd076a 0x1acc185832111ea))) (q (q (w 0x27942058ec9184a 0x1cec4d589b90f3a 0xf041cd844d0e72 0x25dc43f887d072a) (w 0x1c60f38011121e 0x19543bd873d07fd 0x6ae07d83950782 0x27940a383510249)) (q (w 0x1e744d5873b1d86 0xba4535840b0f36 0x21f407d83950132 0x290a04cc01112aa) (w 0x113445f87390a9a 0x6ac493809900e2 0x3ec1ca836f132e 0x2614036890f01ee)))) (q (q (q (w 0xf04008813303ce 0x37040198e8c80e3 0xf044c2813300e2 0x1c6008806d121e) (w 0x1b942b289ed19f1 0x1c42658395018e 0x3dc036890f01f6 0x1f6a04cc3c10022)) (q (w 0x3a3c2fd8067050a 0x15743d2896911ba 0x198c33289791326 0x1dca092c0f7027a) (w 0x3dc06386551352 0x1594038806d121e 0x4ce1e080110dca 0x36ec4c9867d12d1))) (q (q (w 0x6ac59888dc8357 0x1b942b28125132e 0x76c45f8dd90dc6 0x26341e0839507f6) (w 0x243c038809903ce 0xa1600880fb00da 0xa143bc870b1aa1 0x78c0998acb05e2)) (q (w 0x132c5b6887d12ee 0x6ac46e80f7018e 0x1b942b28125132e 0x76c45f8dd90dc6) (w 0x26341e0839507f6 0x243c038809903ce 0x1b600880fb00da 0x2d82038cd6912cd))))) (q (q (q (q (w 0x1b44cd4099869e 0x3a0434640118022 0x3a046a5406d89e6 0x4542b840f78c7a) (w 0x1fbc1ba87e5124a 0x1e6c3d089cf08fe 0x1ab435086c50f32 0x79c2a589df080e)) (q (w 0x4ce2ae8c82824b 0x2742092c0110249 0x79c4ef84070d5a 0x75c07b42858022) (w 0x31c2167c407080a 0x8642b787e3111a 0x6d629981b50c3a 0x1b5a1b7c1d70c29))) (q (q (w 0x223463243ff93c2 0x78c0368328889b 0x44203840503ae 0xa16377828480db) (w 0xe741cf8aa70369 0x10843c689b90fb2 0x1cbc3c08787093e 0x4641aa8375197e)) (q (w 0x1b1c28a84cb09da 0x113e1f4837e836b 0x49424d849f1a6d 0x3b5a092c51d0022) (w 0x1aec0da44518dde 0x74c29f85a6836b 0x11742b2813f0956 0x1adc21e8e8f09ee)))) (q (q (q (w 0x2ce209fc1d10996 0x242a02ec06300ba 0xa14092406397f2 0x181476341258dde) (w 0xb9c2d685dc850b 0x2364194843d05d6 0x200406380fb0932 0x2b942168d6085d7)) (q (w 0x1dec36b89f10c26 0x2fdc31686c3044e 0x5246438a1f0226 0x3c4c1758067061e) (w 0x31c07d84990996 0x14545af85530a8a 0x101c0f181d7080a 0x1f22175c7390022))) (q (q (w 0x253446585fb00ce 0xbac4dc8d14885b 0x19c3b442eb8996 0x26c46885fb0fae) (w 0xbac24d849d12e2 0xbae28a80c7085a 0x321c50f862d1b51 0x25044ae88cf061e)) (q (w 0x10140eb81e305d6 0x126433d8011080e 0x154c2a280c701f6 0x32ca175c51516be) (w 0x260a099c1331946 0x1b1c67f442d96ae 0x1ec44f8813e88af 0x4fe3b9877b0fa6)))))) (q (q (q (q (q (w 0x45a22ec6bb1235 0x23e223ac01119d2 0x260a23bc34d069e 0x3a6223fc90d17f2) (w 0x2bf224fc81717f2 0x23bc4b184bb847a 0x79c378874689cf 0x15c65fc897e8a67)) (q (w 0x14322c2c05719bd 0x2e74511450d888e 0x16764e086548b2f 0x3d46e245b39602) (w 0x242c09289928bb7 0x18c4c045dd9312 0x15c62b8890880c7 0xb3a309c3e9022d))) (q (q (w 0x1ff43fb87a31076 0x297c07542cf8022 0x171435486af0e7e 0x147c21585fd1926) (w 0x10e6007843881d7 0x1b230ecb431711 0x1e7441d89d904ae 0x21c43b989b1139e)) (q (w 0x3bd475a894912de 0x4432485dd1bc2 0x187e2f989628bbb 0xca455588011b2d) (w 0x30ac4b182750856 0x16b4063887112de 0x101478981d70c3e 0x252433d80110e8e)))) (q (q (q (w 0x1514057887112de 0x184c3af461f8aa6 0x184e3cd89ab0caa 0x184c30f8e7b16bd) (w 0x378443989891e06 0x187e33d84ed0bba 0x89421986450b95 0x2e414a8b390652)) (q (w 0x31c5a9840300b2 0x4541a685ad01f6 0x1de44df8ef51a12 0x95c12689b10f3a) (w 0x3ad43b989cf13b2 0x1b4c2e542958022 0x2ce411f84331ba6 0x31c008829503c6))) (q (q (w 0x1dcc4e7834d0b5a 0x78e75a8779137e 0x235c30583331cf6 0x15fc33d80111dea) (w 0x21cc438896f1292 0x306430f86ef1312 0x45c2d98962852b 0x2cc2194c03307d2)) (q (w 0xca446b8c3f1382 0x1b7c34c432981f6 0xcbc615860b0066 0xca4314864511de) (w 0x21cc4c482951212 0x30642bf861f0dde 0x133c3c58614852b 0x115c3218773099a))))) (q (q (q (q (w 0x75c3638655069e 0x45c2d6832903b6 0x262406380fb0e8e 0x184c1f4894912de) (w 0x13b400885dd1bc2 0xa543728c190cf6 0x3af41b7814683af 0x1e2c39e8e7b0022)) (q (w 0x1dcc3bd84cd099e 0x1b3432a834f08ae 0xfa419481170c86 0x143408788ff1212) (w 0x262406380fb0b5a 0x75c377894912de 0x187460c82950dca 0x1e7462b41d78022))) (q (q (w 0x21c44d882038406 0x342408a894912de 0x443248de11d6a 0x3b744b142958dda) (w 0x235c6dd83298c6e 0x25bc4388239059e 0x18dc14a8de11292 0x75c1dd82d10dda)) (q (w 0x31520ebc011027a 0xc2c02c829b044a 0x1e6c39c84030296 0x237455585ad0be6) (w 0x10046ae842b1326 0x143c35f81e712d2 0x351407d887f131a 0x19ec0eb80111d96)))) (q (q (q (w 0x2b45498e008297 0x34240878b64852b 0x2372168c577121e 0x2e244b48dbb1aba) (w 0xb460eb801105a2 0xdbe4c68533132d 0xeee4c685b515f5 0x3ad432a890f022e)) (q (w 0x1e6c3ce89ab0e76 0x75c00882d106de 0x2ccc3f9414b8296 0x8fc21985ca83af) (w 0x26fc4ad8b390c52 0x1de446a80af139e 0xd3477a8a230ee6 0x25b443789451d6a))) (w 0x1b942bd80c7120e 0x3764331849f097a 0x1b8c33280630b5a 0x5a3)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,14942159955973048942596),(8,4362592281),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,1080952980809744496),(22,10478187500625012670484),(24,29233489536368010169310332310379227033715379183622),(25,9408924963312319783081),(33,887299847174111366),(45,732891937394506636878170759173),(46,3456776136164825924331863038342446090429865993),(49,8486466144289054769177),(52,54503702640835042062978554688285376516),(53,9740205143287027277828),(54,34714232180086052529817807300487225847862175932422),(56,8854941615169537884180),(59,83572548509828),(60,92368641532036),(64,90673605782061409068417053),(67,66498041368780108037496965),(70,188578726944793),(76,3394597271413702721556),(77,1540348728224448591),(78,14942214005766452543494),(85,103366643687583),(86,95668115996806),(94,4722929483404359909421),(96,1144037463540572278),(97,140199075184697),(99,119),(102,102815948365981),(108,29231460138606606613491561500529595238517309808646),(109,1603338648190296100),(110,562193327265861663952377045139369488449555),(112,855786744947318931),(113,7896075762185391144988),(117,59153242270377189718630902258408300550),(118,119997251088369715157114886),(123,63140926257731936230483631421960470534),(124,1387159818091298871),(126,6247175296520185276058351991652358),(131,10470228117),(132,1144046259633397885),(134,1391665617346043924),(139,1523770),(141,1711489362825265260),(144,20771337609745775615846075549136060422),(145,10256777031044749778962),(146,4612122903329129291801),(152,824246153520513171),(153,5172611205551648173992372082024550),(155,132502493790265),(156,963857191877664914),(157,963870386419851410),(159,51345995136875858474987919989985714184),(160,316950433158370914134779363376),(165,1148536106841997337),(169,53198971810228306418278551),(171,589390328737189354189289098106643601924102),(175,534842691074315791681943814277),(181,85837127659277656353087508),(185,1270060726664527899),(186,186923486994461),(187,972895729294188692),(188,995408225913012252),(191,106115556941882),(194,8043627195683057139858),(195,463922444504735764),(199,85838345315523856779345932),(203,169329153204260),(213,55314591805374680610840596),(218,309514027251028544266684522521),(224,105015911309436),(226,65893578467996486855745682),(233,1531274456679522324),(235,883944500759904406104141611081),(239,96718788228417968947830801),(241,1422287576197637635413073252078493504920965432654141005830),(242,693275741697817789794676277265),(246,1947304459941199242945950717706246),(249,89464679867871187718971430),(257,4683330737034773919778913040806978003459579910),(264,1603350194404270085),(266,234973840262091569683185329389895085664624758602383364),(269,124825206662251983023669283),(271,4787228080435482101047027972669580),(272,126455314186407),(273,869297543762387078),(275,14647012054643261980678),(276,32522202727454805345425670977653844378806063775748),(280,32702359268957250212452739273979496957139239354372),(282,14020102025498287939661),(284,4612194984563271254057),(285,169328549142533),(290,11544101029),(293,869298094726373530),(295,1582191373794258791636246970105860),(300,10846928735012546469922),(301,10847144907794660253733),(302,9924807708507631837218),(308,869290396399902854),(309,4543725268964838428998696873033861),(310,819750800968704162),(311,1035923583082487970),(312,596749063320563530166000779398),(313,1035927981531652258),(315,15975456864323064225833),(318,38690238463185096125726756),(322,140203907670182),(326,574474000815766656490729963654),(330,9408924947917009191046),(338,27404360062709763976092039114932252269254893764612),(339,1531274456948473876),(340,2150098839976533167854894152990724),(346,1148518521636069520),(348,1148550411030044744),(356,4219248810406530747288944932692101),(359,59319395769850303095885186124124200966),(360,42374030983496375721733978124420841497),(367,84628054283738580041015316),(370,131957436235947),(373,435601477317658351780096418260960399523865),(382,8486358061202238005416),(384,819723306264944699),(388,871548477452536442068228374545),(395,732891937394493123879929782280),(403,1582186420220897410657437207363590),(404,13135117731549187809376),(407,1085464828586475654),(409,1085464828318040198),(417,100065759690809),(421,187470423859220),(439,96722921015200205175767065),(440,13135613063733033861145),(450,855784545655709849),(451,7221379694902390650643455826853913),(460,8264979114614571147327),(465,31739131955413126791725489957255676044),(466,58337570675921678262050950),(477,693323499285797005319230464025),(487,93696104717478324525588505),(490,4722659250933976006685),(491,869297543829512349),(498,11400664367031531667492),(499,508963386500202541),(506,508963387104223277),(511,316950433490412286019061088288),(512,9408924972660920361094),(516,279803768724218858952743911441),(526,5608233585157027283011),(527,631417429123484231409492041753),(529,887298196832829572),(530,109412279795844),(534,72543444959870776863539225),(535,1603338648525807621),(538,9408807855977038741638),(539,1613956),(540,13691822227),(543,179226167279687),(544,179227241021511),(545,179227241136199),(546,1753287),(547,1884359),(548,479174399717941774146602776945495844134981),(550,7971828800061214130004400151871494),(551,140200283398310),(552,1080987064529297473),(553,500951474279872621045580939012118958964783),(555,37783285735956404582678548),(558,1022565072027804383796517068825),(563,14942340130748496445506),(564,923326993851793540),(567,986377388634980484),(569,128657491853447),(570,837739903797428249),(571,12483739699),(574,119997251088369714821382148),(575,8855401025763916890137),(577,50583440916499),(583,99139628415845147576156228),(587,1085497266528452777),(588,4353823445351038877703),(593,131955422757008),(594,126456052408487),(595,11544100901),(596,4169401049958750461988),(601,871548476862218111511356252177),(604,12396644407632368042000),(605,1603343596999221293),(610,131956429430988),(611,123159329734800),(612,9408708775685926494342),(627,13135090681363315916896),(633,1711438235534204973),(638,628946386482406613566205853870),(640,8892402627797700706465),(641,486445388564725801),(643,128101426372633),(644,1144046811604508697),(646,126458737123478),(663,6896326306411387140990414398652436),(666,1932112965927657498),(670,122060556427291),(673,1010196855010560369844457848877),(683,14020102025498623320093),(684,96718788372538105765756957),(693,1603350193733214249),(694,8032096675049588280127517135863814),(695,1576312652513886238),(696,8265105215404137496601),(704,1008928926708973726),(705,1144037465621479582),(706,140202833797255),(709,93393098625424360997068820),(715,9408924968809407840390),(718,196267188117529),(734,316950432863150942564624302130),(735,3121467),(747,100066832883737),(749,1531292598621413401),(753,1049465721200238745),(756,140203907678439),(764,126455112409193),(769,108203214782565496453390406),(785,1067482317055295675),(798,1711438235534499917),(808,16108069036),(813,11543289900),(814,1648379043718709294),(815,1648378493627318318),(822,140203504681135),(824,169328482033705),(825,1080995317913796782),(826,11068532868722635128873),(827,15384998937021754146836),(828,1144045712696983726),(830,4169428079253632786452),(831,319424197616757348533497569350),(832,99139628415845147576139784),(833,139653681987788),(835,122606016749714),(843,1085498367919587473),(849,1053962173263577112),(850,1612349146650828841),(851,56826413320329801267052684),(858,15643388478538002350130),(862,6494015113553259995269),(869,14757953772948514619450),(872,517250467903322690439940852661678262763524),(889,14351864145614343290884),(890,14352044320389790793794),(891,14499438098204019703812),(892,983017480915924708765370204164),(893,9924645567924050903044),(894,14794586003383372529668),(895,14794766178158820032578),(896,14610172612439680614406),(897,1040432131049070756),(898,15089787958356128956422),(899,5172611206156295420621191768121478),(900,11400650846886532186148),(901,3481897),(902,11400664367030457630740),(903,3547417),(904,1013416030708703366),(905,193140408490553001469529890820),(908,3318025),(910,3219725),(912,3350797),(914,14462598659850004201478),(915,2474709013893174714384166626451506),(916,14794640053176776130566),(917,15532708014095745040434),(918,8707732492637753811089),(920,554002134774251556),(921,3252503),(923,468422744321892377),(925,3449113),(926,3514649),(927,1711438235534573681),(928,3219739),(930,107606942218118059579342916),(932,3547421),(933,1947304454500553425822304321011718),(936,71947061700085864401974235576005795846),(937,14646958014196714102818),(939,1535795100147056708),(942,4501446951832549523492),(944,3547433),(945,3219755),(950,3481901),(951,3547437),(952,4237311745022750506392440503135045280143114246),(954,765073543856382232372814487572),(955,1711438235534327885),(958,3547445),(959,77076142236374265314386054),(961,3449143),(964,3547447),(965,3383611),(969,309514934166880295355456471044),(970,3350847),(971,89070240825416),(975,767558489734897463723427012627),(977,3547457),(978,42374030983498189663901804409983836312),(979,3252551),(983,3481929),(984,3514697),(986,1076457628526428294),(987,14499618272979467206722),(988,14610298737421724516418),(989,104465886945443),(990,3481959),(991,15053020595190753755202),(993,123151745097753),(997,3449173),(999,584364827150657803404757401740),(1001,3383639),(1004,3514711),(1006,3481969),(1008,774708206148550700),(1011,756693807639068712),(1015,3514721),(1016,139648849559684),(1018,1396172513494884393),(1019,3449189),(1020,3121509),(1023,729668911339962396),(1025,1035916984536039526),(1028,963859390498111574),(1030,864780198695960640),(1036,729666712316706840),(1038,316950433490457340159290130482),(1039,89070240825468),(1040,1008895386771816544),(1042,4722929492200654143508),(1044,8191340761511590469789),(1045,596752992329490790159773663372),(1046,20771398479256600583629474769317969924),(1047,1396149973103861782),(1048,92369446019100),(1049,995415926790119594),(1051,11437512781245968695303),(1052,1080956277935153192),(1057,37726371519691933227391263385283316031883854266372),(1061,15237560108916996194354),(1065,37783433354957087375556676),(1068,267426484172910318936398544964),(1069,15571017881),(1073,62870636635070970534658181),(1077,1148521271623344298),(1097,1787965339372404740),(1100,15532667476200869404729),(1113,986394433817075869),(1126,1148520721598988442),(1129,1053962173263708200),(1140,2548021),(1150,1085495067303846033),(1151,279253966913716244),(1154,8892199941622394495030),(1162,12618036865012607672345),(1163,837758600931737658),(1164,169328146489364),(1166,96718677692073663105728537),(1174,855787295844049043),(1177,105565331324985),(1185,65893984296366659362726035),(1187,7121298999746791547040),(1191,316950433490412303610844315673),(1195,596758432458817093040629588102),(1197,8892393607400615297158),(1199,140202632290487),(1210,12282282143),(1212,128657491853436),(1214,7895936133009253769302),(1230,96718788444595699803684909),(1231,169328549183533),(1232,1531274456747098185),(1233,140203907670214),(1234,8892371075659052949640),(1235,584365431650461100515561529484),(1237,3416373),(1238,435612607533067179787007349762922368966662),(1239,1711438235534458939),(1240,3449141),(1241,1387139474911502377),(1242,15772393628),(1243,2150158270771006118228631549427716),(1244,3416405),(1245,15435898921),(1246,169328549224468),(1247,3481957),(1248,2924853),(1249,972861642219094151),(1250,309511609214935383419042078742),(1251,127006881947811),(1252,93696104717478324525719593),(1253,237708969987889299084955287558),(1254,7121294492840642314268),(1255,3383607),(1257,3383655),(1258,2941285),(1259,37783101313559911037378585),(1260,1396149973103861798),(1261,3416445),(1262,316950432973709793872279167024),(1265,391843957598060569),(1266,169328549183513),(1267,119307279974472),(1268,169328750559252),(1269,1013431975908941969),(1271,77077913200373681049804934),(1272,3514709),(1273,3121461),(1274,37783433354950488090935316),(1275,3246996292278258311188),(1276,169328750559273),(1277,8892199942721033724057),(1278,15237560108916392214578),(1279,1044931881915711525),(1280,2793781),(1281,47832447000584),(1282,1044962120432017577),(1283,106390194929471083826913309),(1284,316950433490434828759296966704),(1285,316949828105102239469364969540),(1286,316950432973853925004884025369),(1287,1612345297286537254),(1288,13023977812529133256736),(1289,316950432973831394360752996384),(1290,427446163439695988188661863106101801050162),(1292,13208400238161817026598),(1293,128657491853384),(1294,129207650459804),(1295,2150158270771006118235229424582662),(1296,4103511359879034376757658085426249045511487494),(1297,9408924968809877602438),(1298,2548009),(1299,783714856385847430),(1300,7121222428107295981704),(1301,38689795484596856347353133),(1302,797230050293841964),(1303,2531629),(1304,1711436586065690653),(1306,1148524020469555354),(1307,8560081978304991658116),(1308,3416421),(1309,3023205),(1310,4722875442958751342633),(1311,869292046204256390),(1312,3121453),(1313,1878051628054413332),(1314,8560158545546373832856),(1315,869295345141883030),(1316,8892091843135098912902),(1317,486445390443913254),(1318,855784545857069206),(1319,2924885),(1320,10920940896236622626824),(1321,1391669466039353380),(1322,140203706032311),(1323,1013416029299327112),(1324,100616656674966),(1325,4169401058205624705053),(1326,316950433490412276672071237644),(1328,1616849447407878180),(1329,1711438235534327867),(1330,486445388296224809),(1331,140203907670206),(1332,1085462629294833800),(1335,846779546565075101),(1336,187470088273940),(1337,396361850943848453),(1338,7010586999660439797894),(1339,106115422937238),(1340,106390084321065884875096096),(1341,1044931881915932808),(1342,1148524020670529670),(1343,9408708775684785438854),(1344,7121289989798958989471),(1345,6085460710890110692861538700902412),(1346,7121150361716091158664),(1347,140200283398294),(1348,15435849800),(1350,123616244075262640916799494),(1351,58337054131054968615149713),(1352,140202833797310),(1353,1148522920890466438),(1354,4722659250933640568873),(1355,89464310973526508891906089),(1356,968376734759198867),(1357,1013416031782568093),(1358,1711438235534327859),(1359,4722929486153944170516),(1360,1076487866035806344),(1361,725165861937872960),(1362,196266584064036),(1363,1540348728224448519),(1364,553999933335076900),(1366,99135754527523827993837585),(1367,12618104422856315822102),(1368,1603342497420738628),(1369,169328549224477),(1370,2231322579063310946032723608133657),(1371,1391682661991268460),(1372,8892344074404938121361),(1373,111225344855152483302383633),(1374,29231460100489830252755499185287970512756183007238),(1375,1582206226354241226135316910358532),(1376,169328750559268),(1377,8892344075504449749137),(1378,1085473624947933318),(1379,8523265057397478129798),(1380,132506654728361),(1381,193137688850243785514731831302),(1382,869299193029795985),(1383,169328549068825),(1384,1387139474575925268),(1385,732891635790277066021579030536),(1386,89464310932993562019962916),(1387,1711438235534458979),(1388,114861087521699731826606116),(1389,1603409571992141892),(1390,100616455266451),(1391,118209782268057),(1392,1387141124581597225),(1393,7121289989798757638278),(1394,1531272257321074713),(1395,1387199398697910292),(1396,118210252169369),(1398,328785315202596889),(1399,1531274456747024404),(1400,391853303514193940),(1401,1531277205794529300),(1402,107606942200094863365799956),(1403,1531277204519100436),(1404,186923486879773),(1406,1603343596999221284),(1407,972895730301067417),(1408,195720318345289),(1409,1531274456747139140),(1410,1337626270510907428),(1411,122060220711065),(1412,871543943390394556651951104032),(1413,8892154895179686641800),(1414,127006345191593),(1415,1004422576154566802),(1416,508963386097508372),(1417,26598434229005277762584584),(1418,139650862096409),(1419,3763460089245669244944),(1420,544750141319921844904694808710),(1421,869292046472691846),(1422,195720653889581),(1423,93694961032856553415655449),(1424,140200014782623),(1425,316950433490434827659516706864),(1426,316950433490434818862349959241),(1427,1144042409799164013),(1428,1896074823731003460),(1429,316950433158370913583748030484),(1430,37783433354950490037305364),(1431,14647039066893768007684),(1432,1387144422109683732),(1433,1022593785159866996892843524169),(1434,1387139475246972948),(1435,169328482000916),(1437,169328549224484),(1438,1531291499445813268),(1439,38690238400132499097665572),(1440,2292167329273735326001680028868676),(1442,3984965148164418510868),(1443,169328549142548),(1444,4612172464367922995236),(1445,128654404575399),(1446,119686534126683053747314694),(1447,4722929499899786092564),(1448,11437512781245968597014),(1450,2150158270771006118232481115291654),(1452,10920981429183494561800),(1454,16175005865),(1456,3394597271413501345812),(1457,2941225),(1458,123709958054038),(1459,11806492703663564595232),(1460,11806492703664705478697),(1461,19608222541185615862841066156418711620),(1463,1148550411701772486),(1464,472949921383446610264605212812),(1465,1711438235534499932),(1466,55312710142889826166841364),(1467,66497856833785376866992273),(1468,103367511445551387431854150),(1469,169328750395412),(1470,93696104730990772742447142),(1471,7121298999746992775321),(1472,14020102025499227594797),(1473,131403183644834),(1474,4169428079253632819225),(1475,463042169349179571497212215443),(1476,140203169423575),(1477,1148545463831879849),(1478,911162558709718157058575507504),(1479,15772418269),(1480,12618104419557713690646),(1481,17113669727),(1482,15385161086951720943684),(1483,117659959255191),(1484,102816619552937),(1485,62870636635070971071570060),(1486,1148522920622030982),(1487,1711436585126092892),(1488,487341179099910319049438164106234877755414),(1489,108205871442480931344859239),(1490,4612172464367923036196),(1491,869299743725060230),(1492,846828062902787512259419234386),(1493,869298092914172041),(1494,104465886994601),(1495,1531274456747139092),(1496,999917878961709203),(1497,1603338647518871573),(1498,93393356740225405496377380),(1499,257508454977724304683071471636),(1500,9408924974308643963053),(1501,1085498366912733360),(1502,9408708775136103604384),(1503,17046929429),(1504,1085498365838729361),(1505,237708063293524588113074257929),(1506,89464347826477860947042312),(1507,846786653983331405525146026057),(1508,130307162087642),(1509,1013428126947205273),(1510,1144019321196298385),(1511,881516070503195146088406614037),(1512,881516070503195146088742158357),(1513,92369177583640),(1514,1058450378654703789),(1515,1058450378587480221),(1516,12752183431),(1517,32644576212316588014338068),(1518,8191327264457341984921),(1519,8154384221869138354346),(1520,140202565394622),(1521,4612127416274806833188),(1522,779215655408902277),(1523,968380035307593881),(1524,855787295844180131),(1525,118210252169363),(1526,13135468948547038543908),(1527,4611965274043636359194),(1528,140195182403647),(1529,12101460469257546833928),(1530,106115422937254),(1531,119997251088369715157041158),(1532,47832917008409),(1533,58337681405925716353327257),(1534,1148524020133920928),(1535,114860497225889372047081492),(1536,13208400242012188368934),(1537,111225898279988842824474669),(1538,911162558709718157057434427433),(1539,421969742677092898114105378711087295365124),(1540,70730646931626592939688038),(1541,1603343594650181668),(1542,13208332675371313324073),(1543,186923151458323),(1544,732894658104826098746225098777),(1545,247718872642428950),(1546,107606942128029021178724372),(1547,1531272257321115668),(1549,4722929486155219402781),(1550,103669742927474992215539753),(1551,15053020599040051101762),(1552,1603338648525807652),(1553,2150158270771006118228631750852614),(1554,11806425167262682382353),(1555,196266583949337),(1556,812122821726079750340384202820),(1557,123156577386521),(1558,1563324313178972904468365624140780797996807246251163058201),(1559,1080995318115123374),(1560,84630378686081857726087176),(1561,23576857594766550171230217),(1562,2271892346101135253292025345753104),(1563,1391669466039394340),(1564,1535784654115209252),(1565,29233489781372976698706852158201907131645453123590),(1566,3800421132487614603289),(1567,195720318345257),(1568,3800443658733900865572),(1569,463909248217456660),(1572,2693490377929156534280),(1573,10330573028832560971783),(1574,309519164853738530809942581254),(1575,104465885880343),(1576,7121289989798757662854),(1577,12281241623),(1579,96718788444595699401023535),(1580,38689795687284131500785737),(1581,1531277205727543316),(1582,1603343596932366372),(1583,1049465168356835430),(1584,973128469445687182570123968548),(1585,14610330273065281896514),(1587,2596457943596564305863289562537990),(1588,1860053724232704050),(1589,169328750559257),(1590,96718788228419618752290857),(1593,9408708769088655196294),(1594,534855083154316699033710788742),(1595,15237830327094399754299),(1596,7707632599819501670745856251396102),(1597,1603340847951454243),(1599,17114710079),(1600,108207679151342560238952546),(1605,11437801045707047976967),(1606,186923151458371),(1607,140200686051478),(1609,576529477887787076),(1612,1531292598890332228),(1613,8043699253277296402579),(1614,15385052980216275828741),(1615,1148537216421052599),(1616,29924234800717893378031620),(1617,140203907703006),(1618,59489889687644719326815724927050891286),(1619,6491148538203333280464290913337375),(1620,106390194929469984315006999),(1621,1603340298195673129),(1622,186922882859027),(1623,1715922041469288516),(1624,2924887),(1625,1053968771273293926),(1626,1148524020469522592),(1627,869298093786661009),(1628,4169401060404647591944),(1629,316950433490412303611649531924),(1630,8265010643660253265948),(1632,111225898279992141828972585),(1633,209460723597348),(1634,1391682661991022651),(1635,38690238463187841683177513),(1636,37783433354948290946506777),(1637,4722929499900859719716),(1638,38690238463182896699383849),(1639,8892199942721302167709),(1640,9408708775685859287174),(1641,4722929492203607433289),(1642,4169428062209994760233),(1643,262469585527588075253608267780),(1644,2941239),(1647,140202833797318),(1649,169328549183493),(1650,8634058123376297779257),(1651,17114194087),(1653,48383075483667),(1654,96718788372538105765756959),(1655,96718788372538105363095583),(1656,14056968488198980911154),(1657,1603340847884607524),(1658,886442141503232741825787453510),(1659,1008911878305325169),(1661,107606942200097062389055508),(1662,72846488539942471228326032),(1664,140203705983159),(1665,765081099126245985893602328601),(1666,7010586999660775391376),(1667,32644834493765666227241028),(1668,34088551653398),(1669,1914157946280706116),(1671,2810197),(1673,869298093518225553),(1674,186922480246809),(1675,106389641527147772022104096),(1677,6235706646178032681105),(1678,20669980713),(1679,111225898279995991730290733),(1680,38689205188783198704107549),(1681,911162558709727160407928733737),(1682,17114710111),(1685,1022571721747150195846537592854),(1686,761199607497687089),(1687,19608344260406572436250161416688418884),(1688,12618104422856315822150),(1689,14315015690164528848900),(1690,1582216129874555527191914881269764),(1693,9408924973208125759665),(1694,9408708772936878891142),(1695,37783433309914493360685076),(1696,111225898279995991998603281),(1697,6420228132309881241733),(1698,118761685221488),(1699,4612194981816639758368),(1700,1711438235534499947),(1701,517249969199395741771411336494911381028870),(1702,7969682547216201883684),(1703,8264871014483444801632),(1704,10920981429183494561830),(1705,4722929475159163674665),(1706,127006882062505),(1707,421996660355358394052522362193109764456468),(1708,972865490711019541),(1709,1252046328155013143),(1710,4899282969),(1711,4612194955974827909128),(1713,563012080392216617),(1714,2596457948433374528592112544751657),(1715,6383334649110935617672),(1716,463918595274227732),(1718,96718788372538105362980881),(1719,29058588713),(1720,29231460138606606613491561500529595238517309833222),(1721,463910897484898326),(1722,34155549001384689297596486),(1723,1616842849667137604),(1724,4722929486155286511641),(1725,1711438235534319645),(1726,8043699253277296517253),(1727,1044931881914916901),(1728,1711438235534450733),(1729,38690238400132501513855044),(1730,1765463836863447070),(1732,869298093987963033),(1733,869290396399935622),(1734,1085496718383702182),(1735,1603340847951675433),(1736,14647012052442963558404),(1737,13135468946345599369252),(1738,15237560108916727758898),(1739,108203214755541699262816303),(1740,103367511405016790553763859),(1741,140203236270255),(1742,1711438235534458931),(1744,56826413392396192471875724),(1745,792726454156722215),(1746,107606942240636057716105236),(1747,107606942218118059310743572),(1749,1148524020469522608),(1751,105015105847459),(1752,11806492730053186011177),(1753,15385147566806989733924),(1754,127006881947814),(1755,139646634565697),(1756,132506654793897),(1757,15503646889),(1758,1044928033423917201),(1759,11275640979),(1760,131950053171265),(1761,13134590746619298521124),(1763,11400664367030457794580),(1764,105564391145529),(1765,14905446625006743543842),(1766,105565330546729),(1767,105565331456057),(1768,105564391800889),(1769,414379547988213765),(1770,972865490711134341),(1771,65288193085858804929790084),(1772,140202833830078),(1773,117658147291287),(1774,123159664336921),(1775,13208400243661858463782),(1776,68725986828313),(1777,534854781218009700555769921681),(1778,1080963973643706393),(1779,7121204404911619604625),(1780,231451560173604),(1781,732891938021772502625274855441),(1782,1607853794636169308),(1783,963870381587243033),(1784,15532644949406639489060),(1785,96718788228419618752356384),(1786,3837364157482826915876),(1787,15237542086269867704358),(1788,574473698178451860764287623304),(1789,1603343596999467044),(1790,1603350194404778020),(1791,139652473626736),(1793,140203907358895),(1794,195720318050340),(1795,13171524772660922433586),(1796,869298094726373552),(1797,169333045362708),(1798,37782732144464316309250086),(1799,972861633695227913),(1800,869299743993495686),(1801,139650191007769),(1802,132506252026009),(1803,8486367059600433004593),(1804,12483272827),(1805,1013428125940654233),(1806,15571099801),(1807,119988322769652000655196164),(1808,14020088508102336061532),(1809,539060440918986535972388533450929365827590),(1810,8560081978854747472005),(1811,1044930232648343685),(1812,1044931881915957381),(1813,4722929499900859965476),(1814,76774906955189633609343124),(1815,11068816619138860818468),(1816,140200014897321),(1817,131956831748201),(1818,1499271),(1819,855786745148711066),(1820,316950433158370907537441103929),(1821,8321835033),(1822,986392784616775837),(1823,56826413396900891879309452),(1824,4612172457768638513172),(1825,563000534915981332),(1826,13540261456164526620678),(1827,1085473625686220960),(1828,118477608307068424572575750),(1829,117653515870233),(1830,37783433336936091527749677),(1831,100059182342169),(1832,169328750469140),(1833,12544348973408136495124),(1834,563003283695050772),(1835,68010047202547279460507796),(1836,1085498367650930864),(1837,7121289991997915218074),(1838,1148524020469555370),(1839,15385161086951720681492),(1840,187470491041817),(1841,4722659250933976137769),(1842,14564253849),(1843,569509848984524655255484399718),(1844,16106987561),(1845,1148545462758285495),(1846,128108607373352),(1847,131956831232041),(1848,1044950023857815697),(1849,11437373172956122243097),(1850,8855446054062535483441),(1851,10201563177),(1854,131952670539813),(1856,208915800236123),(1857,11437427216151650689062),(1859,131948911861785),(1860,131951596797993),(1861,105557411569689),(1862,11275304985),(1863,1540287703718486089),(1864,1391680462162591780),(1865,13208400242012188368963),(1866,66497856797758229383839877),(1867,507612242114560930430376452229),(1869,111225898279995991730429997),(1870,316950433490434825459419652116),(1871,68008977214817165452148883),(1873,14362026009),(1877,195720318353475),(1879,12544231877068642885652),(1880,186922815791124),(1881,186926976655433),(1882,169328549224473),(1883,15436415081),(1884,6530926617748053295238),(1885,117655730970696),(1887,96718788444595699400810513),(1888,968374536876777616),(1889,20669988883),(1890,6494015113553259995281),(1891,1148550411701772454),(1894,11806479219254303899689),(1895,70730425507637967457575008),(1896,111225344864155832655814697),(1897,1148538315932745878),(1898,824241753258901528),(1900,139652338999399),(1901,13208400238713586335751),(1903,1391671665062608932),(1904,6936768500367971418155),(1905,14056927950304038166585),(1906,99136972084698533400723524),(1907,391853304118206489),(1908,139652540924057),(1909,139649251614745),(1910,486445390108368921),(1911,1148547113099509926),(1912,11400650844686703239204),(1913,119997730703715631605456902),(1914,56629010030633),(1915,8264997129563239350312),(1916,17047027737),(1917,140203907670230),(1919,1391679362986172466),(1922,14497276039),(1923,123315045777652445849600045),(1924,1035946675980918937),(1925,26598434229005278031061000),(1926,8855193795855399624744),(1927,569518312055557765267955957804),(1928,95118695833658),(1930,15637995689),(1931,1603340845535617060),(1932,89070643503128),(1933,169328549068829),(1934,119997251088369715425460230),(1935,69520134489333801914761318),(1936,59152755405880320047005803218288558084),(1939,14362091609),(1942,12618577314011329257494),(1943,131403183644839),(1944,1148522370128240802),(1945,6085386449600359341903236829511696),(1955,117659019165721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2185296 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb445fc81871201 0x1b8c2b2866500c6 0x1132168c0fb0dca 0x45c5f7874102e6) (w 0xfb447681db1c92 0xc2c199833b0806 0x454088886f03c6 0x9543bd89f11a12)) (q (w 0x273c4ec825700da 0x26c441d879d0ee6 0x25b44a2886d1d6a 0x3bd446a860b0cf6) (w 0x2582036c14b0022 0x18c03681738a3e 0x52c483801105a2 0x273c4ec824d050a))) (q (q (w 0x444838eb50ee6 0x3bb4480406d8296 0x130c42b895b0c52 0x95672788c483c7) (w 0x45c1f68a9303c6 0x31c03185ad08ae 0x2fe477d885701f6 0x44168806d0996)) (q (w 0x2c044b040638296 0x3d1c437895b0c52 0x130c08b859d1302 0x107c2cb83f107d2) (w 0x1b677d867b10de 0x1e944dc8eb11169 0x2714557801b0faa 0xe042cd810f0272)))) (q (q (q (w 0x3ec063813d16ba 0x15946ec85150996 0x1b8c33186e50af6 0x30fc36982ea83c7) (w 0x27c44df879d03a6 0x2cc43bd87791362 0x159407d8187119e 0x52c77d81e30dca)) (q (w 0x25946ae88d8850b 0x52c77d81e3050a 0x3b9c544845683c7 0x78c142c3e9022e) (w 0x18c77d806d0996 0x18e07d80c70296 0x274c27a8c4f0ba9 0x2cc43b9806d8fa6))) (q (q (w 0x45c61688d70bea 0x19944c485ad08ae 0x1b9437185650cae 0x15c46ee80fb018e) (w 0x52c4bf84cb0022 0x258a0f1c0631bc2 0x78c1f481171dce 0x44031857112fe)) (q (w 0x80a031cde10296 0x3ad468489b1022a 0x241c436896d128a 0x3a720f1c6ed0022) (w 0x18dc2fe8b450d52 0x14545fc89010407 0x4423f86ed03c6 0x78e03180fb0296))))) (q (q (q (q (w 0x23542168dbb1301 0x25144c18c4d0dda 0x232168c86d12da 0x376c3128aaf119a) (w 0xe042b28673021e 0x31c09e86e50dc6 0x31c1428e310a2a 0x3132046c4cb01f6)) (q (w 0xa16467896712ba 0x20e435686ed0dad 0x20d459889e511b6 0x1b2175c0fb0ee6) (w 0x313446c406d8b5a 0x195c20e806d1322 0x4f437286e30aca 0x1b628a84cb018e))) (q (q (w 0xd3c7738c690509 0x1b41f481170d8e 0x38cc17587d30136 0xb4424c8515011a) (w 0x1b606380fb0296 0x357446d86ed0405 0x2ea2046c51501f6 0xa1628a84cb018e)) (q (w 0x44c3d384411721 0x15142a98ca10f72 0x2646348a730b5e 0x45c363834f08ae) (w 0x26c046828507d2 0x173c6dd82eb0fa6 0x132c28a849900da 0x31c0a581e305a2)))) (q (q (q (w 0x2612031c06301f6 0x25a2036c90f17f2 0x3ec3728565030e 0x45c7738968811b) (w 0x3bec4c9808d07d2 0x52c031806d130a 0x14bc557408d8022 0x3174201814303b6)) (q (w 0x1c2c4df879d050e 0x1de44d887d313e2 0x8dc59887730ef6 0x6ac46e83210bfe) (w 0x1b407d80c70b0e 0x132c04689970022 0x18c0a589850a2a 0x1cec1dd84748227))) (q (q (w 0x26343ce81e70de2 0x2344cb811306de 0x52c008806300da 0x1b63d5845a80c7) (w 0x1a0a031c39500c5 0x220c1998d8d070e 0x1dec4f8860b088e 0x27641268779137e)) (q (w 0x142c75a8773139e 0x2d942bc85730a46 0x2fe44c38d09021e 0x3be403180111222) (w 0x4944cd401180c6 0x18c4888011131e 0x26545ba896a8023 0x145407d80c71b72)))))) (q (q (q (q (q (w 0x18c28489871df2 0x37844cd40118022 0x460318011131e 0xb3c4b5863701d5) (w 0x444cc899b0212 0x25644bd888107f2 0xfe458a401180c6 0x370a008c0630022)) (q (w 0x3c82031c6d50d52 0x2362a4854109c2 0x26f2075c23f1b21 0x26ac4cf41138eea) (w 0x159432b8ab4824b 0x52e11e8cf28287 0x8f40cb41ab8c8a 0x1b8c0a186e483b7))) (q (q (w 0x1ef43ec8ba08287 0x27a20f1c7850f0e 0x275a0f3ca6313e6 0x397c3f542858c6e) (w 0x36f475c8292859f 0xbae2a88b0885a3 0x23321b7cdf70f55 0xc3420243879e62)) (q (w 0x391432e43958792 0x8dc14343bb8942 0xf41db81a08807 0x20ba122c245007e) (w 0xc5478641b98372 0x107e02989c2883b 0x2dba216c64515b1 0x4ec6f3444d8c0e)))) (q (q (q (w 0x11d612f8d6688af 0x2c5a0f9c31903e5 0x11fe27a84f1023e 0x194a24fca4f1d61) (w 0x382a284c46b08e2 0x2292297ce2b07ca 0x14746bc45338022 0x165e09b8dd08ae3)) (q (w 0x396a2cdc1e10815 0x16761da8d8b055a 0x16ce15883a505b9 0x267a2dace110c45) (w 0x7546a545d5869e 0x1bb46bd8405080e 0x180e32c86028bbb 0x1d2a303cdf11075))) (q (q (w 0xd82309c3250626 0xd341c58253176a 0xcec1244615845e 0x1b8a30ec2970532) (w 0x2ffa30fc3a705ca 0x1b52311c9b913b6 0x1b72316c6c30c62 0xc4450f46498c7e)) (q (w 0x181478443118646 0x24d2191c5270d82 0x148c2cb892f15e2 0x294c1b346538a52) (w 0xda409f8aec8cab 0x4fe2fd80670a26 0x310c569844b0b91 0x1c2c30082370b5a))))) (q (q (q (q (w 0x112e59b8779137e 0x93437183c113b1 0x182c2f480c08cb3 0x34ac5f884f88bd3) (w 0x117608c87d308ba 0x13e63e8877d1379 0xea2346cc391d61 0x2a4c14a86e50392)) (q (w 0x157c0c081a08d43 0x7ec5bb88fd0116 0x223a366c3b50d42 0x1b5649a85271aba) (w 0x24f438bc54b1881 0x1b5428789370996 0x4fa391c6c1125e 0x1c8c294888f01f6))) (q (q (w 0x4fe360892f0daa 0x4fa36ac6810d3d 0x383c141413f846e 0x1e243b08b3506ee) (w 0xa6a391c34d0efa 0x1cbe112823d145a 0x1c8a39dc0c31ba1 0x1ff447d8dcf04a6)) (q (w 0x223c2e483230a4e 0x18040638d5d046e 0x1c8e2d6842b1192 0x10046ae8ee9111d) (w 0x1b04302885f125e 0x1d06464893b0c0a 0x24f426582370e2d 0x38741918937126a)))) (q (q (q (w 0x24ec09f8dcf0b2e 0x143c3a089391192 0x283c5b18282827f 0x1afc09f42838bf6) (w 0x3534447413f925e 0x1c8c11b89351aba 0x232449d892f027e 0x194a09fc7411272)) (q (w 0x1b0409e852b01f6 0x23ec49d813f0c16 0x1cbc3d78ee48b2f 0x17cc2718c410f9a) (w 0x24f421e854b0856 0x17a449b89390996 0x182c360850f0a52 0x31c497893b027e))) (q (q (w 0x24e407d8b748bd3 0x17a444785971aaa 0x24d44978445018e 0x4fc30586c10a1e) (w 0x16436a45979276 0x18a4322872f145a 0x17cc2d68b010b92 0x1f3449c87af137e)) (q (w 0x152c49f8af30802 0x24dc49e80fb0856 0x149c291892f111e 0x182c360850f0b2e) (w 0x4fe49d885f027e 0x27f22cbc6651a01 0x2c1456945e98d8e 0x194e2d6842b0c02))))))) (q (q (q (q (q (q (w 0x308a2c9c1dd0b25 0x16bc2d88367195a 0x1df44f885530a8a 0x1ff43fd885313fa) (w 0x10ac57e85130fe6 0x1b562658637018e 0x9f238bc12f150d 0x9f659f87310d62)) (q (w 0x173212dc27904b5 0x9e632382c10902 0x8e2323c9c11b1d 0x184c20342398c6e) (w 0x1e2c3d18751194e 0x277439f88351082 0x1c8e1c4834d0d8e 0x155c50f8d4b03bd))) (q (q (w 0x48a0efcd491af6 0x48e1bb8373036e 0x106413483070a01 0x275467943738822) (w 0xe2c2254741941e 0x1d1e3228dec8897 0x5540958ac5082d 0x1d2e5ec86c10702)) (q (w 0x34ec5fe8e0304d1 0x1d7e1ef8bd90e96 0x38423b2cdd51bad 0x1da620c8411040e) (w 0xe023a3c7470ad5 0x19223bac3df024e 0x142a324c5510dd6 0x28bc16041298252)))) (q (q (q (w 0x1e16117831906ce 0x27421e875504b5 0x355c01380b70e26 0x5240a382df05e2) (w 0x39cc1bb8b9106ca 0x273c3e9877d0e1e 0xd3406387c70fa2 0x2c3a04ec11901f6)) (q (w 0x3a043dc425b8a76 0x27da16fcd8109e6 0x1b421b2c4cb0a26 0x77478544f39d86) (w 0x18dc2fe85c48da3 0x261c22689830e27 0x138c35784cb12c2 0x28e44dc84450a1e))) (q (q (w 0x18dc5cf8712889b 0x20ec3e689bf12c6 0x263a3c3c4e30f96 0x14a43c3898b1346) (w 0xa5a3c3c50f0996 0x93422d822500b2 0x283c2f9843d1882 0x25fc26587871312)) (q (w 0x11143d6880112c6 0x116e28786bf0a52 0x2a841818501082d 0xd1453d829904e6) (w 0x1e3655085008f0f 0x2b4105879982b6 0x1c1c4fd8acd082e 0x8cc21647a1868a))))) (q (q (q (q (w 0x1b5a216c9db1472 0x1dda2a1c6d90a86 0x153c37789b11076 0x1b0c4a686c5143e) (w 0x30222a7c87512e2 0xfa45eb892d1c7a 0x2f23bbc0cd076a 0x69a05ec6ef0a96)) (q (w 0x1b5a3d2c3b50b3a 0x1b922dfc39f0b7e 0x192c3268cb30afa 0x49c68d82b48f93) (w 0x97c76282b48faf 0x104c1ee8a3e8fbf 0xcd420847e38832 0x1fa62648994866b))) (q (q (w 0x158a24fc49f1815 0x2a410748178a6e 0xe406b48238146 0x16e18c805a904f) (w 0x352431e8e811ae1 0x3c3c5498e3c90e7 0x21dc048808b0126 0x30ea446c8f1076a)) (q (w 0x1df4485838919de 0xf041f489cf0f46 0x1b745f088351082 0x253443a86291792) (w 0x14fc2c380c712e2 0x236247cc9930dde 0x324446895b1366 0x21dc4de80e70342)))) (q (q (q (w 0xb9c2a74913869a 0x276467784050db2 0x26c44e7879d1076 0x2bc1c489130ee6) (w 0x2a4c1f6890b144e 0x2f841e083e907d6 0x4444f88770a72 0x23e44c986ef0a7e)) (q (w 0x256c17e42e7932a 0x25922a7ca6f07d2 0x21d44ad88d918ce 0x1bbc4b8894d10ee) (w 0x244c05086a09227 0x242c1c48877132a 0xb9c2af84890a9e 0x265447c899310ee))) (q (q (w 0x2f447842e78b0e 0x242c5a5844e8a9f 0x2e6a489c34d075e 0x242c46c8a75068e) (w 0x244c2a783890726 0x4444f899510ee 0xd3454a88d88a9f 0xfa41f6890b12b6)) (q (w 0x2e3c2a788770782 0x265447c89930dde 0x66c0cf81990b0e 0x66617383b511e2) (w 0x242c1c4834d0179 0x12242af8be107d2 0xb9c1da88f10332 0x6662c389951326)))))) (q (q (q (q (q (w 0x1bbc2a58dc706c5 0x6040d1899301ce 0x16445ca87ea8337 0x32ca0cfc6ef0a96) (w 0x3241c4834d0336 0x2a4c0e8890b0982 0x1b94651859907d2 0x67c5ca85650fd6)) (q (w 0x264c2a586ef10ee 0x10ac25589950332 0x319a0ccc9650a36 0x25c44a688750726) (w 0x66e4b289930dde 0x191434f833b11e1 0x1f2c41d86dd0c52 0x260421584cb09c6))) (q (q (w 0x66c46c8c5f10b6 0x152c0cc89650a36 0x4444f89930dde 0x23427141998cf6) (w 0x26fc60a81011766 0x2b043bd877913e2 0x8dc1c9851b19d6 0x317c46c89650856)) (q (w 0x19ec4b888750bde 0x2af20cdc1991246 0x2c0c4c042e79ada 0x259428785270856) (w 0x298c41d87cb0d82 0x66c4c986ef0a96 0x6644918011113e 0xd1c4ff8a9e8333)))) (q (q (q (w 0x264c15a86ef00ea 0x259462f842b01fe 0x1cec1c9890b11b2 0x26541fc867b0712) (w 0x3f20cdc1991176 0x281c25982e90376 0x1fac3be859b0ab2 0x2be452187d10f36)) (q (w 0x25942a680ff0a36 0x66c4b8894d10ea 0x264a0ccc1991176 0xb720ccc1990dde) (w 0x362c2ce82ad0326 0x2447088e668337 0xf4c5bf42dd8116 0x2b3415a454f8766))) (q (q (w 0x15660cc8939132a 0x24e42ac83df1329 0x317c52245598332 0x317a47cc8771b16) (w 0xcc29549138cf6 0x188433c83df0d82 0x23e441180d30d3e 0x24e41a285010cf6)) (q (w 0x11b43108cfc8067 0xcc0568b210cf2 0x23e441189130a02 0xd1433d858710ee) (w 0xce2ac81991272 0x160c360850d0a55 0x39c433c837b08e2 0x2e9c1a2869f0d32))))) (q (q (q (q (w 0x24e41ee83db10ee 0x264c07d8e548b07 0x33c14d82d311e2 0x248c43b8ba7113e) (w 0x105c20c858307a6 0x24e41a2803317fa 0x13f42c381990ab2 0x2ff42ac85870b06)) (q (w 0xd14019841707b6 0x19ec62f81991272 0xb4e53e84348067 0x2840658df91491) (w 0x14344c044358146 0x70c0df80f30226 0x2b445d889f026e 0x74443b8d8b04d2))) (q (q (w 0x1b040ad87868227 0x1dc1828e2882b7 0x44c0ad87870a02 0x242c1a28877086a) (w 0x2bca03bc6c10a1e 0x264c2a580fb1cc2 0xcc485834d12ca 0x2652089c137113e)) (q (w 0x1dc20b81130e0e 0x19ec2c3887718be 0xcc0cc8939068a 0xacc3e482e08067) (w 0x1a1c2c080191b7e 0x1b9406286250a76 0xea40558e030dc6 0x105443b86a11cba)))) (q (q (q (w 0x66449c858707b2 0x265203bc9950066 0x21dc03b83490d42 0xd9a03bc1991272) (w 0x44e5a4870901fe 0xcc46c82371d6e 0x264c47886450aa2 0x24e445d80770762)) (q (w 0xd2470840778332 0xace4f7899482b7 0x56e209815b0831 0x8046c58e110669) (w 0x227a0adc3b302b6 0x25940fe83359aba 0x24e403b803311b2 0x21dc03b82b30332))) (q (q (w 0x23c203bc1991272 0x146c72689951a7a 0xe2c48589651d6e 0x23640cc893910ee) (w 0x1dc49186c70066 0xedc66842b38a96 0x19144ca88f1067e 0xd844d8883b0db6)) (q (w 0x21dc363854b0566 0x236411b81991272 0x1dc491834f0066 0x28045bd41999326) (w 0x259407f8af90567 0x248c01988d9046e 0xce0cc88bb00ee 0xe5c4ca80c311b1)))))))) (q (q (q (q (q (q (q (w 0x18fc6b24077913e 0x40c0828f1e8333 0x2d3c5838980886b 0x1fac2c88565088e) (w 0xcc4c884b10c46 0x13f62a589650a36 0xcc4c886eb0405 0x259407389930a36)) (q (w 0x152c50584fc8a03 0x264c21585650dd6 0x14044c085270a0a 0x2644258844701ce) (w 0x14064b2851b0066 0x1064209833d1c21 0x6460c8859c8a1b 0x26442acc6eb0ae1))) (q (q (w 0x140444f80770066 0x3ac3dc45019326 0x9a40aa8a468b07 0xf140908a6282ab) (w 0x7841754121878e 0xf1611b827c85d7 0x264a312c8d91c66 0x1e1e01989910dd6)) (q (w 0x23c444683b50351 0x208e28d89648f93 0x23e641d889912c9 0x264c31b854b0dba) (w 0xcc4c886f11046 0x1d415a49139272 0x24962a58a629237 0x264a4a5cb1911e1)))) (q (q (q (w 0x246c46c83211abe 0x304019899100b2 0x244c49c80c70b0e 0x1bc45088b0892a7) (w 0x248c31f894a9353 0x140443b89251c42 0x152c01989910de2 0x1f2c4d0494b9272)) (q (w 0x2604265894b1076 0x7840b388bb0a4e 0x208c28089a903a2 0x24e42a589531226) (w 0x8524a9c0331322 0x79c5608a790202 0x1df43f7834f0d8e 0x210441f89230f16))) (q (q (w 0x21d44a58b19106a 0x14044b8894d10ee 0x208c2a584830de2 0x385c25889391226) (w 0x252e019899112a6 0x22ec07f82cf05d5 0x264437888231296 0x24e42a589130066)) (q (w 0x2aca167c99312ca 0x26f2175c0ff1b8e 0x3dc439494b9b8e 0x1bc43ce883b19de) (w 0x13cc10989d881ef 0x1bc46a4863d0ee2 0x3dc4d881970f06 0x345a3b8c3250642))))) (q (q (q (q (w 0x1fbc677803107f6 0x1dc4420883f0f46 0x152c37880c712ca 0x26c40cb87830202) (w 0x25c4019899101ee 0x248a1fdc875129a 0xf0c0e886f90f92 0x315c018840b0e02)) (q (w 0x253443a8c2519de 0x1bc428080c712e2 0x3882018c0331322 0x1e6c4ed8b950b86) (w 0x1e0c0cb83fb0062 0x252c08080f71362 0x152c24182eb1176 0x244c167890b1326))) (q (q (w 0x21d449c80c10de2 0x161c0638971129a 0xc641180331322 0x7f41db8b7714fd) (w 0x21043be899e859f 0xb3c478863f0dba 0xbac45d8877132a 0x1bac01888230a02)) (q (w 0xd342a580331322 0x21dc3f4840e859f 0x36221fdc03103fa 0x6941fd81c7147e) (w 0xb3c1c588d910ee 0x69601881fd0a02 0x23c4492863f11f1 0x6941d983b71246)))) (q (q (q (w 0xcc4c886eb1046 0x24620d2c031059e 0x69445d80ff1b8e 0x26443758823069a) (w 0x1432167c54b0066 0x29e449181d10762 0x259427e84b10d8e 0x188c3f582cf11e2)) (q (w 0x21dc0d288bb01fe 0xcc4c886eb1046 0x29d20d2c0310a96 0x21dc4ca83df159a) (w 0xb3e0d2890b0062 0xf4c1d88221074d 0x34f44ca43fb97ea 0x1b1c27e80ff1176))) (q (q (w 0x66447883fb1246 0x21dc4b285f90962 0x152c01989910dd6 0x23640d2890b0062) (w 0x1892018c993059e 0xb720ccc9910c6e 0x264a0d2c0cd10ee 0x227c03b82cf8ab2)) (q (w 0xc601989910062 0x18a16ec9f11679 0x2642031c83f0ff6 0x2872167c033059e) (w 0x193c41988031936 0x161c16682430482 0xfee01884930066 0x2fec21a81a50745)))))) (q (q (q (q (q (w 0x69619b83b103fa 0xfec0d28a1d0c9d 0xc401985870926 0xe8e1d882cf113e) (w 0x251c2528ec51c21 0xab429c82690496 0x69416c84950ac2 0xc42c3887705c2)) (q (w 0x25920d2c3370762 0x89431b827d0bfa 0x227c1d181a50497 0xcc4c886eb059e) (w 0x2644375824a834b 0x3404485424b8066 0x34942c842d9869a 0x4bc1bb890a8747))) (q (q (w 0x145c0b18981021e 0xd8c07383a30a1e 0x195c148824d05b2 0x17f40a086850616) (w 0x1f743f789650962 0x20f441f89cf0efa 0x18dc71088351082 0x264437580310a7e)) (q (w 0x227c2c380c10066 0x69412580c7059e 0xed40668e6682c7 0x22ec67780fc8497) (w 0xc9418987a30efa 0x38840a088410496 0x259425886370bfa 0x1cc03a890b1526)))) (q (q (q (w 0x253443b88751236 0x1bac018853f12e2 0x30449c80331322 0xb3c44f8587034a) (w 0x12ea0a0c163018e 0x18fc710883b0fee 0x504018853f11e2 0x5064b280331322)) (q (w 0x31c40e84db0e25 0x264437580310a7e 0x146c42941638066 0x25942fe81630b76) (w 0x2b043fb81e70d8e 0x21043be834f0c6e 0x5044918a631076 0x2644018853f0dd6))) (q (q (w 0x6620a0c9930066 0x264c01989910dd6 0x146c71c41418282 0x18dc0a080310a7e) (w 0x259401989911326 0xcd44b240318f0e 0x147c07d8aee8067 0x148c5ae89908283)) (q (w 0x3ac435789810e26 0x27c44df842b1a2a 0x3ec635877b0ef2 0x1dc018898912ca) (w 0x264c01988d9113e 0x21dc111892302c7 0x236444f80111272 0x28b420b41a58066))))) (q (q (q (q (w 0x2e643888637047a 0x1ab448586db07a6 0x20ec4f28eb5159e 0x5043e887cb0efa) (w 0x22ec0b185551246 0x4449c8965034a 0x21dc4c9803311b2 0x1dc44f80311312)) (q (w 0x1de07687b88067 0x2e020a0c3070cf1 0x26b448541638d8e 0x1df430f83c107d2) (w 0x25c44a688750f46 0x264c4c886ed132a 0x6944208b72834b 0x264c2aa89910dda))) (q (q (w 0x2ae440b89ea834b 0x69435082090986 0xcc29488bb10ee 0x92e4ca80311312) (w 0x91a167c2091585 0x23c06b82e100de 0x12f451183410412 0x2fa40d28e150c9a)) (q (w 0xc44c48877132a 0x1b7c5e042478066 0x69410484bf0b52 0x21dc4ca8a930a52) (w 0x91c01980311312 0xea20d2c8bb0496 0xe9a123c0190d0e 0x1b8c37282471706)))) (q (q (q (w 0x92e376899c848f 0x236411b89bb1de1 0x1e7412589911c2a 0x242c1c48ab31362) (w 0x262412383c107d2 0x15540d288f10062 0xcc4ca89931176 0x155c4d58076834b)) (q (w 0x21043cd8d7b1a92 0x1de37682771d9a 0x2594289855505d5 0x26244ca8a911302) (w 0x1bb445d89930062 0x144c10142479326 0x395c4b280e70497 0x262457489810a52))) (q (q (w 0x264c37680330062 0x1bb40cc82471216 0xb6a0ccc9931322 0x42c01f803b0672) (w 0xad41728c2f01c2 0x2e644ca86e31cae 0xe2446c890b0a52 0xc44c481990726)) (q (w 0xfe40d283bf0066 0x49c34388cc81c3 0xe044ca86e50442 0x26242948b5d06fe) (w 0x66607080330062 0x259407f85131829 0x1dec3bc89f1137e 0x8dc5488d1d1302))))))) (q (q (q (q (q (q (w 0x242c70a899511b2 0xc44c480e10332 0x32ca070c8bb0066 0x2ee436f85751776) (w 0xcbc26182cf1572 0x2624019820910ee 0x10ac38641998062 0x25942aa80ff1566)) (q (w 0x2a4c0cc89910dda 0x21dc294899507da 0x264c01980311312 0xfe40d283bf1176) (w 0x26520ccc38901c2 0x3840cc890b07d2 0x19b409d815e81c3 0x59a0afc5291522))) (q (q (w 0x14a40af8a9300de 0x156c00986a710ee 0x6a42ae89950eee 0x33474f88030122) (w 0xcc0ff83b5086a 0x1be07080311312 0xfa448583891455 0x264c4c886ed0782)) (q (w 0x57e4ca806f11e2 0x17bc74d8a3b0975 0x18fc37689650d82 0x262401985291326) (w 0x57c37186570062 0x264403788f1132a 0x15746be882a80df 0x6a40c0832f1006)))) (q (q (q (w 0x3340d086a71d3e 0x23c444683b5086a 0x262401981ff10ee 0x2d244d9415f8062) (w 0x288a0ccc6450e12 0x66429f8ab91526 0x8dc2948eb702be 0x264c43b88d90726)) (q (w 0x262401980e103fe 0x1bc70a806f0062 0x265401980311312 0x7fc2bb813280df) (w 0x3c8445d89810a5a 0x40407880ff0a26 0x1b4c32184e909c6 0x10ac2e48d8f0d5e))) (q (q (w 0x25c443a89651d6e 0x8dc01980311312 0x1de44f889bf11b2 0x385446c89f90ef6) (w 0x262437689951322 0x248c4c980330062 0x37ac63c40e180de 0x1e7441d8ca718da)) (q (w 0x1de44d8878b0e16 0x3adc4fc82370ee6 0x25c44a6887511b2 0x1bc49186c7069e) (w 0x4ce4b280e11326 0x2c946568c990f25 0x132c28987cb13fa 0x260441a883b047e))))) (q (q (q (q (w 0x264466f873f1996 0x259421581331c2a 0x31c4b88875088e 0x1b1c1a780311312) (w 0x3844c9806f1246 0x3b8a070c033132a 0x2594376873f0c6e 0x385470d89911302)) (q (w 0xe4c1c488d91216 0xcc018898901c2 0x264c03789230d8e 0xc4294898880df) (w 0x72c3b240e18066 0xcdc58d833d0267 0x57e10584130832 0x264a0d2c7f90e7d))) (q (q (w 0x1f344df8adb0c8a 0xc44c48e1d056e 0xf0447f42478066 0x142c1c58417021e) (w 0xc8c5e5890b158a 0x10ac1238eb11302 0x2d7446c844712ca 0x2624294820b10ee)) (q (w 0xcc03789390062 0x26045c48994848f 0x259213bc0311312 0x264411e8277093e) (w 0x1b544b24247848e 0x25c44a6887518be 0xc44c48e1d0bde 0x2ae45d342cf8066)))) (q (q (q (w 0x144c7268a9b0a7e 0x4ac4b2860d158a 0xb3c70e85ef10ee 0xecc491834f0d8e) (w 0x82c0b081671756 0x39c07080311312 0x91c07f88bb0066 0x26044c9806f1272)) (q (w 0x138468542d9847a 0xe2c68e81990ef2 0xb3c46c82d91216 0xecc491834f0d8e) (w 0x5840b385ef1756 0x264c32280e11c3a 0x1bc49c820b1302 0xadc01889890066))) (q (q (w 0x91c07f88bb01ce 0x13b413b40e1847a 0x3abc69f40e181c2 0x1f2c07f84cb1c82) (w 0x9dc31b86db1076 0xd3c1db88bb1322 0x264c1d889230d8e 0x2624019852902be)) (q (w 0x38447888770062 0x13a20ccc06f1272 0x19543bd86af13e2 0x3fc2158b7b048f) (w 0x2d7446c8965046e 0x22ec70e85ef0332 0xec4491834f076e 0x2624019852902be)))))) (q (q (q (q (q (w 0x38447888770062 0x22ec2aa806f1272 0x14a40af83b71326 0xcc037893910ee) (w 0x38447880311312 0xce71a88568063 0x1be5b58b931a5d 0x3fc0ae81fd0ffd)) (q (w 0x123425140e181ce 0x6662a282a682bf 0x9de1a680ff16c1 0xa9e6068d6f100d) (w 0x182c30e42cf8066 0x1540288017001a 0xcc11b8df485b3 0x5c00a800d101a))) (q (q (w 0xc442785ad0856 0x219c02b82d91346 0x213c6ae8f1885d7 0xcd600b886705b2) (w 0x14c00a80e10895 0xcc0288017001a 0xc41758867066a 0x15c16c884f1346)) (q (w 0x17ac43b42eb9106 0x17bc02b80550bf6 0xbac16c884f10ce 0xcd61ec86e285d7) (w 0x2c9219ecd5d10cd 0x1444375854b0d8e 0xf6448b887f0996 0x2084175887b0dca)))) (q (q (q (w 0x21bc00b800d002a 0x295c23580a50b02 0x42a1a0c05300a2 0x540b2841f03fa) (w 0xe8e028800d00a6 0xe8c293834110cd 0xcf6441833d108e 0x21fc433842b1ac5)) (q (w 0x5c00a800d101a 0xcf6175833d10f6 0x59420f81ff0215 0x1440298011108e) (w 0x19f21a0c015001a 0x219c304803101f6 0x217c52b86c11e32 0x5c02880530682))) (q (q (w 0x3ec04e8eb08683 0x14a44338f19071a 0x11c00b83410a1e 0x21ec437803310d2) (w 0xfee19e884f05d6 0xfee1fd85851105 0x1ec422f8c7f00b9 0x21a43f987fb139e)) (q (w 0x4f4061851d10c2 0x10ac1fd88210962 0x21ec19e884f0bfa 0x245c1aa80310d72) (w 0x11b41758673066a 0x3400a8883014e 0x1f8202ec033002e 0x172431d82251452))))) (q (q (q (q (w 0xc42d6805d1602 0x34215805500a2 0x213c2fe8017002a 0x176175887b067a) (w 0x107e02b80551b69 0x17442385270745 0xcf4427841f10ce 0x894696868e80bb)) (q (w 0x11743f988111bfa 0xcc35d805500a2 0x10d631b841f0062 0x220c20f86730dc1) (w 0x213c175846d014e 0x29402e8581067a 0x92202ec3fb08d6 0xcdc14b8017001a))) (q (q (w 0x29602a80510532 0x21fc1c48de901ed 0x21a40238297044a 0xcc02a805110c2) (w 0x54006880d10f6 0x18dc66940a7802e 0x1824018886710fe 0x17440686f1014e)) (q (w 0xcf442783fb1042 0x3400a82eb10f6 0x1d5c271405d802e 0x1bac2a58b2501ef) (w 0x10d2124c42b0a36 0x10f442787f10186 0x5c0068015187a 0x12c4290813d0066)))) (q (q (q (w 0x21ba175c5fd0dd6 0xc219ecf050682 0x269401843418c0a 0x107e2e7844687f7) (w 0xc221ac6650061 0x17ac01844478bca 0x12362f3803088bb 0x9ca24ac5ed0061)) (q (w 0x173c33942738b9e 0x9be2e7826e89b7 0xc2252c5cf0949 0x173c38344e18c12) (w 0x14062ef803089fb 0xc229cc5cf0c19 0x1984018426784ce 0x158633580308ab3))) (q (q (w 0xc22ddc66f0061 0x199c01845c38bc2 0x98613080308bbf 0xc2132c2650061) (w 0x281401845e196de 0x179e5c580308bcb 0xc22f5cac90061 0x268c01845ed958e)) (q (w 0x18166aa80308bf3 0xc2304ca670061 0x36ec018460d9b1a 0x100620080308c3b) (w 0x38ca311cd9b0061 0x173c73746258b9e 0x8862e782208cc3 0xc2332ce6d0061))))))))) (q (q (q (q (q (q (q (q (w 0x178c018428d851a 0x199e77780308bc7 0xbf2335c5cf1d6d 0x271c01842fd8b9e) (w 0x19be38180308cdb 0xca2339cb0d0061 0x3b1c01843298b9e 0x187e2e7861e8cf3)) (q (w 0xb922cbc5970061 0x113401842e58b9e 0x11362e787a08063 0x21ea0a0c5cf0281) (w 0xb3c2fc45cf85b2 0x1fc42c2880900ae 0x1a1600b8015001a 0x207c31b86ed1425))) (q (q (w 0x168c2d4853f03a2 0xb3c33384730aea 0xcc1c7805700aa 0x128c3f885851012) (w 0x7c190805d013e 0x54006880d0d0a 0x543f38797002e 0x1e5a02ec00d002e)) (q (w 0x206404fc7e71aba 0x14c028805d14ae 0x17600b8015001a 0x173a239cf051011) (w 0x345202ec05d067a 0x21a4023838d013a 0x2024265850f0066 0x14a440c87970a46)))) (q (q (q (w 0x5c00a800d00ba 0x54006809e808f 0xd2c758405d802e 0x34029801501c2) (w 0x20240198051002e 0x543cb83a30a4e 0x20643f38017001a 0x5c006801500ba)) (q (w 0x7c6b1881e813f 0x15c16785f90856 0x3400a87f10fce 0x54006880d002e) (w 0x149c78240e1802e 0x1e5c04f80e11012 0x54006805d1032 0x138422e405d802e))) (q (q (w 0x15602e805700aa 0x5402380a71041 0x17416c8017001a 0x207a02bc05d014a) (w 0x14c0b281d11a8e 0x173c023882100a2 0x3400a879700aa 0x1fc2028c05d002e)) (q (w 0x10f421584cb00de 0x14428785271012 0x16b42f780330d72 0x15c3cb84b100aa) (w 0x11c410805d0b9e 0xce00b800d002a 0x11ca028c6bf00ad 0x2064028881f05d6))))) (q (q (q (q (w 0x173c02a87970066 0x5c023882100ba 0x922006c015001a 0x17f421586371b06) (w 0x2cb200ac54b0dd6 0x1b6a00bc6ad0d66 0x26c44f8883b167a 0x3fc00b83670ef6)) (q (w 0x3cc4de40338aaa 0x1460088818808f 0x23ec45589051219 0xab416480ac80a7) (w 0x2c6c74b82e1134e 0x124c048817b032a 0x15600683b50912 0x13f202bc00d0159))) (q (q (w 0x34708405d801a 0x27e0068a7e80df 0x2b12052c00d0efd 0x343da40a7801a) (w 0x386006832e815b 0x27ba124c00d14e9 0x3453e42c9801a 0xb660068a92859f)) (q (w 0x2e9a175c00d1739 0x34234432f801a 0xd2e00683a4867b 0x108a1d1c00d08dd) (w 0x3458d43a5801a 0xcce00683328847 0x3142234c00d0bd9 0x346c5446f801a)))) (q (q (q (w 0x13f60068d3c88e7 0x31ca264c00d0991 0x342004585801a 0x168e0068cd08803) (w 0x88a2e7c00d147d 0x341384223801a 0xa36006828c84e3 0x9a22f6c00d18e9)) (q (w 0x345244269801a 0x1a1600689568ccf 0xb42350c00d12b5 0x3414a42d1801a) (w 0xdce0068372852b 0x10a353c00d0ed1 0x345134043801a 0x1b3600686cc8d73))) (q (q (w 0x16d22cec00d0b39 0x342d945b5801a 0x1136006844c8b67 0x66a381c00d0f49) (w 0x34169419b801a 0x56e006815a85a7 0x1432383c00d15c5 0x340c8450d801a)) (q (w 0x55600681548323 0x16d2006c00d0fc5 0xadc3284087810e 0xabc06681848b6b) (w 0x7d421141858032 0x1c12328c50d0d4e 0x1ea46cb8a5100c2 0x1de421f89d30e16)))))) (q (q (q (q (q (w 0x2edc08c81150ee6 0x3ec6098b351886 0x16b41c5834d018e 0x18441dd411584a6) (w 0x2b545288c3f0172 0x39f443c870b137e 0x31c1bb81b70cc2 0xbd4129838b069a)) (q (w 0x273c3fa89d30d4a 0x2e455f443f91b6 0x6dc56a8a5105d2 0xd3406383770fea) (w 0x1de205cc2530716 0x236c68e8773087e 0x6fc0688056836f 0x3292068c41305ee))) (q (q (w 0x168a0dfc7d313a6 0xfe44798a2d076e 0x2e446588b0085ef 0x32821bbc43d0d6e) (w 0x258a21fccad0202 0x18dc27346118e26 0x3b45a64661856e 0x1ee2076c77d02ae)) (q (w 0x35ec2ab81df1de6 0xf2407688411a92 0x1de67b80770796 0x22741cb80c311ad) (w 0x55e1c58cd481db 0x15a353c1d71211 0x18ec27347118256 0x1c7438a44e791de)))) (q (q (q (w 0x2e23abc06b0106 0xd2419740b98866 0x105a3b4c4130832 0x1d41974771865e) (w 0x10441ed82688eef 0x1bc1d447698ed2 0xe0c02c8c308eff 0xfca1fdc26707f6)) (q (w 0x73c16c82f905d6 0x1b8c37086990d2e 0xfce134816485f3 0x302a2acc5590d31) (w 0x30c4c746978466 0x155455188b88d33 0x263436b86db0dda 0x149c5d7897e8f07))) (q (q (w 0x1c241b347878a1e 0x1e962aa86dc8f43 0x108c162817b0e05 0xf644c747a98696) (w 0x23bc09287808f6b 0x399422e4125869a 0x30ac44e87c98d82 0x258a3f0c9d9049a)) (q (w 0x19143f08adb0856 0x26fc4c688d70ad6 0x4941a6899f0ef2 0x1f0c44e47e191de) (w 0x22741b889628fc7 0x27c412684e10f92 0x267c3bc89bf0ef6 0x2634322834d13b2))))) (q (q (q (q (w 0x33cc4b14371847a 0x191411e87e106e2 0x267c3bc89bf131a 0x496477834d024a) (w 0x71c6a180e51041 0x353c2fc83f70396 0x1b1c393866d0bd6 0x7f411184171242)) (q (w 0x263432280331172 0x11141a2834d06d6 0x132c360850f12c6 0x182c11e885b12fe) (w 0xe3444e838b11ae 0x2482072c389126e 0x17f411186d50d8e 0xcc4bf89631172))) (q (q (w 0x2524438850f0a4e 0x1384360898d12de 0x262c31f8937069a 0x136436d41c7931a) (w 0x88c49086c70d6a 0x20ec48c80ff1172 0x1ff43fb89bf0efa 0x31c0e385ad1bfa)) (q (w 0x262c31f8937069a 0x3940e3c23d131a 0xe341c5889d11ae 0x39647781250712) (w 0x31e2092c1c711dd 0x20ec160840b0166 0x1de44d8876d0f3a 0xf2c1e4823d133e)))) (q (q (q (w 0x4941c486ed063a 0xd344b7894910e2 0x23bc4c5863f01ca 0x139c4c54125931a) (w 0x235c3388779137e 0x1982092c8ef024a 0x267c0e3c779137e 0x262c092889d071a)) (q (w 0x4961a6898d11de 0x22e402c878d08e5 0x74407d80331626 0xd1436084170a1e) (w 0x2634008860b126e 0x18244c741cb871a 0x8f40e588d70ad6 0x1de44df83c10c8a))) (q (q (w 0x22741c6898d133e 0x154c21f41cb869a 0x26fc2718c990b96 0x10ac3bd877913e2) (w 0x21c4322823d133e 0x258c1a6898d12de 0x25fc36084cb0a1e 0x2bc40e5860b10b6)) (q (w 0x182c42d897f12c6 0x1e6402b43718396 0xd144fd8acd082e 0x1b041b88389126e) (w 0xdc60e583c10c16 0x17ae07f855516c1 0x263c330c5ad0bf1 0x56c49086c713fa))))))) (q (q (q (q (q (q (w 0x25fc26585eb1172 0x1b042878e650a4e 0xe2c0e5834d018e 0xdc446b86710ee6) (w 0x2a5c304466d931a 0xf0406389370182 0x1de4385838b0396 0x72e1b888d70ce2)) (q (w 0x72c336856b0681 0x235c3388779137e 0x105a0e5c98d06e2 0x72c092437183fa) (w 0x33ca072c8ef01ca 0x235c09b861d184e 0x8f444e89630f86 0x496484898d0c8a))) (q (q (w 0x71e4c581c71319 0x71c56780ed131d 0x23bc44e8125047a 0xecc45c40ed81ca) (w 0x1e0c5188921196a 0x1fdc3be883b0baa 0x263c67b84e70ffa 0x24242fe827d0e62)) (q (w 0x263431f80ed01ca 0x4964b188ef047a 0x25fc2b28513155d 0xe0457486e5021e) (w 0x1fcc3e981c787be 0x31c4c78cf709ce 0x24240768963131a 0x71c4c741cb81ca)))) (q (q (q (w 0x31c27387f30fa6 0x39448480ed12c6 0x43c1bb897e838f 0x2a1c38b84df1dee) (w 0x246449086dd07d2 0x1fdc35686c71076 0x24dc1c984e71996 0x72c1f2898f038e)) (q (w 0x8f409289630bfa 0x18fc07680e51212 0x33ca092c98d11de 0x33ca0e3c5ad1c0e) (w 0x132c4c785f903ae 0x11144b186450a26 0x262c191823d12fe 0x263406388ef024a))) (q (q (w 0x39607680e51212 0xb3a076c0750535 0x17a2092c411040e 0x9bc1bf41cb86aa) (w 0x262c228873e83af 0xe6450a44e7931a 0x208408187d71212 0xfe406082430482)) (q (w 0x1e2c4e7834f018e 0x3941128ac10ee6 0x4444e89210d8e 0x132c2f5456b931a) (w 0x1b0442d850f12fe 0x17a645c898d0c16 0x26c441d84e70ad6 0x2274112834f1582))))) (q (q (q (q (w 0x263449086c70022 0x24241cc8b7c8ad7 0x246c53445eb9242 0x20ec3fb83288c13) (w 0xad419c84e70cde 0x1b1c07286091316 0x22742b5898d1242 0x1c8a273c011131e)) (q (w 0x6b4309466d8c6e 0x1b1c4ee85bf07fe 0x262c228866c835b 0x444b7894910e2) (w 0xe644848921131a 0x3364507439989ce 0x39944bf85e10bd6 0x1b0442d8963049a))) (q (q (w 0xe6419d860b0526 0x15ac4c780c709ce 0xe66008889d01ca 0x2424366834d0bd1) (w 0x394534860902b2 0x30430586c10732 0x4444e80c707f2 0x17246fa86a682b3)) (q (w 0x16b42f98159044a 0x10044bf842b0996 0x1b0442d89630a1e 0x4444e80c10c16) (w 0x2a1a0acc0c707f2 0x3ac13e43ff824e 0x9ac6d086b889cf 0x2084135c0730122)))) (q (q (q (w 0x353c5bb82d9125a 0x14fc45c80cd076a 0x3944c686dd0f4a 0x56431b898a8ad7) (w 0x1e4c38945bf931a 0x20ec3e587f709c6 0x9f464982250ad6 0x17f4215810101e2)) (q (w 0xe644b788710406 0x26340ac84511316 0xfe4008889d0182 0x144c26585bf018e) (w 0x2084121826a8407 0x258c101897f1532 0x39406683b51a9e 0x80e008889d0732))) (q (q (w 0x2424227832904cd 0x20ec3be87f71566 0x80c45c87a51082 0x11444c583990b7e) (w 0x2274060898d02b2 0x56606383f90022 0x2dc2101c3e90c3d 0x9ae00781050122)) (q (w 0xedc19b85a3131d 0xca60ac893701ca 0xec419b87b50821 0x5660ac893701ca) (w 0x10ac2758a0113d1 0x22e44c6855501fe 0x258c0ac89210652 0x18444e089e88733)))))) (q (q (q (q (q (w 0x16b44c580ff0856 0x143c36084e10c16 0x56449089630732 0x5664c683291172) (w 0x18dc38987f91461 0x258c4c5842b0b5a 0x263436084e10c16 0x13a435787128653)) (q (w 0xe2448443998856 0x293c389456b856a 0x258c4c5842b09d2 0x1b0435486ab0c16) (w 0x3fc4c685550652 0xbcc3a943298a1e 0x180c50c85d30f72 0x5622dfc5ad0bee))) (q (q (w 0x113436045e18d32 0x26fc389898b0c16 0x3fc21584eb0f9a 0x16b44c789630aaa) (w 0x24dc2f08329131a 0x17a648481590712 0x1f3435489bf0e25 0x17f427588530bd7)) (q (w 0xca431b89630856 0xca607f898d0aaa 0x1e1c21589b908b5 0x3fc360885b12c6) (w 0x26342f484e10aaa 0x54c523445b8bc2 0x29a20a9c26904c6 0x262c305874b0eee)))) (q (q (q (w 0x39422d85e10652 0x20843ba898e8bd3 0x3942f482410486 0x25fa2f4c45b0bc2) (w 0x34fc4c584cb0646 0xd3c2aa80ff0652 0xffc2d689210d8e 0x39412082431042)) (q (w 0x3044c6845b0c3a 0x17de06385e10bd2 0x17dc30483291315 0x17842f480c108b6) (w 0x15a194c0e5018e 0x302195c3390656 0xce419b89370ad6 0x116e07280c702b2))) (q (q (w 0x29343ef83dd0181 0x2a02120c12b0482 0x353c3eb80c1197a 0x4ac6a182411042) (w 0x31c15b80a903de 0x116c19488b901ca 0x34141ed80c08153 0x40c68d87d700ae)) (q (w 0x97c5474241824e 0x103c135832f1042 0xadc65e81fd0a9e 0x31c054824108b6) (w 0x9ae19488b901ca 0x20846a1837b17c9 0xfbc175807508ea 0x9ac06080a90482))))) (q (q (q (q (w 0xca445c80e5018e 0x218c24384c487b7 0xa4413186b900ae 0x1cc04880450c12) (w 0x1eec4108d4f0486 0x90413580c107b6 0x22e407280c70152 0x1062054c45b0652)) (q (w 0xe2449b8aa3197a 0xadc22d80a91212 0xca445c815901ca 0xf741c040a98bc2) (w 0x227407284230256 0x24241c98937072e 0x56605488d70716 0xe4c49b8bfd131d))) (q (q (w 0x2a446b838b1212 0x2d243d0424182b2 0x8dc31b85ff04d7 0x262c194c55501fe) (w 0xe4c1208aa31172 0x2a446b8397113a 0xacc7584241931a 0xec44bf80ff1242)) (q (w 0xc8c11b8963197a 0x24dc0ac82410ed2 0xe5c1c98909113a 0x235c07282b70716) (w 0xd944bf41598152 0x2a446b832312c6 0xd02120c0ff02b2 0x1e1c36089630896)))) (q (q (q (w 0x3fc2aa80a911ae 0x2424559877b13e2 0x9060ac898d0482 0xace44e80a91855) (w 0x16cc76742418482 0x235a1b2c0e50342 0x100436043db8fc6 0x31c06083dd8682)) (q (w 0xcfc65e8372881f 0x39415b8341081e 0xcfc65e8d8886e7 0x103e45c80e5056e) (w 0x16b411b8c3713f1 0x2a446b89630bf6 0x37d21b9c37302b2 0x16b411b85fb0856))) (q (q (w 0x17d405c8df488b7 0x273c11b85ad08b6 0x34743bc870b0ee6 0x2e41a086cc8173) (w 0x235c4b788711212 0x30449b813d0152 0x3346a780c7081e 0xacc07283731242)) (q (w 0xbf222dc2411172 0xed422d859707d2 0x103c06083731242 0x22e405480e5018e) (w 0x235a060c2b30482 0x3044c580a9198e 0x26340ac834f0d8e 0x2a8c65e809e8483)))))))) (q (q (q (q (q (w 0x22e407282b7126e 0x27c65e8cb6813f 0x39415b89371546 0x18dc36d409f9172) (w 0x3fc4f489b11076 0x1b1c0ac809f0aaa 0x3044c5824108a2 0x263c05483db131a)) (q (w 0x20845e48e94813f 0xb541d5817d0302 0x27c49080cd059a 0xb0c1a5424181ca) (w 0x91402a83648567 0xec4054819b0352 0x39401f82b30122 0x357408a8622848b))) (q (q (w 0x2a8c2398909113a 0x914166824110d6 0x25bc43882250bfe 0x3044c580a911ae) (w 0x2fa4496882107f2 0x263c07283b107b2 0x38fa120c09f1242 0xec40f884730846)) (q (w 0xec41a582d6848b 0x9141638bbc8587 0x208404882410586 0xec41ec8be9125a) (w 0x27c49080e5131e 0x15c0bd8a34858f 0xb0c15682c70e5a 0x24b441080910482)))) (q (q (q (w 0x3941d883d917d2 0x90604f8921131e 0x248407283b10a19 0xec421180ab013e) (w 0xb1e04f892101ca 0x11417084910c9d 0x248415883b10182 0xb3616380e5013e)) (q (w 0x2b3c31b85ff0e11 0x32c06282cd044a 0x227408380ab041e 0x2a446b8bbd04d2) (w 0xec4060898b02b2 0x3941568555131e 0x22e4163809f1242 0xec472e898d0482))) (q (q (w 0x27c490898f01ca 0x60c21184108157 0x2fa40558821146a 0x24844c783b107b2) (w 0x3542055c0e5013e 0x262c0ac88d70ec2 0x93405480c11cea 0xfa4055893706fe)) (q (w 0x3964c7809f1242 0x144c25c8cc10881 0x15bc04b84fb09ea 0x41e26581b107a2) (w 0x262c054823911ad 0x2ac49b898d0182 0x89c080847c8307 0x1e6c4d58ec317ee))))) (q (q (q (w 0x1f040c181070816 0x1bd43d387950fca 0x35243dc87bf0dfe 0x206c4208e810c7a) (w 0x25fc08780e50fb6 0x21c44848717150e 0x56446b896f1292 0x33dc4c7809f1242)) (q (w 0x2a40608e751316 0x26340638011113a 0x2d5204fc0ab126e 0x65c740863d1a92) (w 0x3964d589db1d86 0x315c1e58bc316b1 0x1e6c3ad8db10816 0x39d404f807701ca))) (q (q (w 0x2ac49b8cf70022 0x252443880c11316 0x2a446b898d12de 0x17fc1e2407782b2) (w 0xec4328409f8c6e 0x2ae04f899a8153 0x30611b85f504f9 0x2372072c1811c6d)) (q (w 0x174a083c92713f2 0x17cc0acc49d0942 0x10ac69741838b5a 0x127424d85ad0be6) (w 0x20f8942 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(5,14942159955973048942596),(6,869298094457823392),(8,532505),(9,128657491853445),(10,68727060832329),(11,4612172457770584793108),(13,128657491853459),(14,128657491853475),(15,1080952980809744496),(22,10478187500625012670484),(24,1032507584885688883509633712196),(25,563009332955086877),(33,108312969625746),(35,1387139475246915609),(40,729666712316706881),(41,6936795488423919403036),(42,547231461933678811951114969221),(43,11678236816),(45,732894659248524229666949767173),(46,631422266376334271550346960999),(49,1059715363866708168012323954724),(52,54503702640835042062978554688285376516),(53,9740205143287027277828),(54,124523196739431040662667272),(55,106115691405456),(56,8854941615169537884180),(59,1835104),(60,92368641532036),(64,90673605782061409068417053),(67,4807512974381951388001302459089029),(70,59152755423216014142467534786706587652),(76,3394597271413702721556),(77,1540348728224448591),(78,844301706370745649709459906566),(79,576529479363919913),(82,9408708769088655433885),(83,132504104607902),(84,106115422855321),(85,1143984681680044073),(86,131403519107230),(92,31132717839916415039242246),(94,4612122903329129250861),(96,4722929492203607097385),(97,140199075184697),(99,119),(102,102815948365981),(104,7121298999747059966103),(108,29231460138606606613491561500529595238517309808646),(109,1603338648190296100),(110,562193327265861663952377045139369488449555),(112,132503030833310),(113,7896075762185391144988),(114,986392784549552285),(117,1787965338432978950),(118,8560081976655388811409),(123,37178453918294713073025092),(124,1387159818091298871),(126,6247175296520185276058351991652358),(131,1387210951086800952),(132,1144046259633397885),(134,1391665617346043924),(137,4612172464367922872349),(138,2109625638004576573779548345409542),(139,1523770),(141,1711489362825265260),(144,4237315833064019527126321420898362420329840646),(145,51513223638715148482154902050486550546),(146,9408708775685859319961),(148,972895730300821651),(152,824246153520513171),(153,65289041672118841482879120),(155,132502493790265),(156,963857191877664914),(157,963870386419851410),(159,12885819456),(160,1144045712696664167),(161,5172484897581976183271150592647193),(165,1603340847884607533),(169,58337423097463289532391577),(170,8006756223334684565657),(171,508963386433052713),(172,13208400238713586335823),(173,132504104689821),(175,131955422265485),(177,14020102025498623172653),(181,85837127659277656353087508),(185,117653717565465),(186,186923486994461),(187,972895729294188692),(188,995408225913012252),(191,106115556941882),(193,1612353544697536585),(194,981888085410554019),(195,463922444504735764),(199,85838345315523856779345932),(200,7121285480700766822549),(203,169329153204260),(204,1531292598890332180),(205,584366036150313937223810293917),(207,37782510954694210216296513),(210,1607855444105052273),(213,1603350193733443629),(214,784731263351183957837851416302838739620272708882624872454),(218,309514027251028544266684522521),(219,1080956277062688823),(220,11437409201753141207071),(223,8376927351593282970459234346778646),(224,105015911309436),(226,65893578467996486855745682),(227,302093036882272054403798548516),(229,124826203092707527279206455),(233,1531274456679522324),(235,7010587002410225647719),(237,169329153204269),(239,34714232180086052550100216904138896271808756162566),(241,51678910642772820878224011584212615190),(242,693275741697817789794676277265),(243,4722929483404561285140),(246,1947304459941199242945950717706246),(249,10920981429183293235238),(257,9408920444869084110951),(263,531481386784776265),(264,1603350194404270085),(266,234973840262091569683185329389895085664624758602383364),(269,124825206662251983023669283),(271,4787228080435482101047027972669580),(272,94019519832167),(273,106115422822557),(276,32522202727454805345425670977653844378806063775748),(280,32702359268957250212452739273979496957139239354372),(282,14020102025498287939661),(285,169328549142533),(290,58337570657902331346264204),(291,93393356902365987801956372),(292,855784545856987280),(293,4722929494951312564244),(295,1582191373794258791636246970105860),(298,100066832859161),(300,10846928735012546469922),(301,122608030015634),(302,9924807708507631837218),(304,92919941062758),(306,96218610196582),(307,100616656707686),(308,106114550341785),(309,4612172464367922872340),(310,819750800968704162),(311,783718705347706983),(312,72845344643623477803466892),(313,819750800901554279),(315,3394597271413501386781),(316,107605466460562917945614372),(318,4722929492203674206244),(321,255041944922841813697035534344),(322,4612194978516493901849),(326,70124818805112594830000230),(330,1148550408681275536),(338,27404360062709763976092039114932252269254893764612),(339,463918595274367017),(340,2150098839976533167854894152990724),(345,7121285482900595450013),(346,1148518521636069520),(348,1148550411030044744),(353,58337570657905630082474124),(356,9408924951217490362525),(359,140200686117008),(360,8560068465856641007774),(361,1148536115432898704),(364,140200551866512),(366,1932111866281787412),(367,119697676243873784570331181),(370,131957435752551),(371,29231460126353284001037765573684676426837801451526),(373,140200551833744),(379,77077876306875637824356396),(380,9408924975959790911680),(382,7010609527556194762855),(384,819723306264944699),(388,871548477452536442068228374545),(392,18777495598732707710884511605890203654),(395,732891937394493123879929782280),(401,132505581052057),(403,1582186420220897410657437207363590),(404,68727060373533),(405,97318390276254),(407,106115691372688),(409,132503030800542),(410,140203706032315),(414,112710814679172),(416,16175145062),(417,100065759690809),(439,12138489081886663032870),(440,869299193499590809),(443,3984960639067233001494),(450,855784545655709849),(451,77076031605454366693408922),(458,96718788228417969417740333),(460,107606942294684201046843412),(465,120407396073604),(466,108312768168068),(477,33854018603800831694340102),(487,93696104717478324525588505),(490,4722659250933976006685),(491,869297543829512349),(494,17114734694),(498,11400664367031531667492),(499,508963386500202541),(505,7969862730238389305480),(506,508963387104223277),(509,46527868366325788954176555152228687892),(511,1148520721598849171),(512,1148550411701657702),(513,10920940896786848227336),(516,279803768724218858952743911441),(526,1080956273908129837),(527,1630311),(529,106114751766686),(530,109412279795844),(534,15385161086952525897769),(535,1603338648525807621),(538,140203907735654),(539,1613956),(540,13691822227),(543,6896264404573424369045181716144134),(544,179227241021511),(545,179227241136199),(546,1753287),(547,130857454583910),(548,479174399717941774146602776945495844134981),(549,463910897484898324),(550,631422266376442359040915480679),(551,140200283398310),(553,500951474279872621045580939012118958964783),(555,4340913555048982131126227812106385),(558,127556637737062),(563,14942340130748496445506),(564,869295343665283174),(567,869298094457856160),(569,106114550341789),(570,6752287546632903573640),(571,12483739699),(575,465525886129820184426455963180521574744080),(577,50583440916499),(582,130857454321766),(583,99139628415845147576156228),(586,130855172620390),(587,1085497266528452777),(588,4353823445351038877703),(591,4169356013961134506004),(593,131955422757008),(594,100067035111527),(595,11544100901),(596,4169401049958750461988),(601,871548476862218111511356252177),(605,1603343596999221293),(611,123159329734800),(612,1148524020469473449),(621,1080995317913337959),(624,15637749862),(627,8052433563082687043745164797558790),(633,4237560836867048489304748960768922110855790596),(636,187470491082772),(638,1148524020133896349),(640,131407277514854),(641,486445388564725801),(643,128101426372633),(644,15906594988),(646,869298094726291616),(663,316950433158370914135517200404),(665,17046896705),(666,1932112965927657498),(668,131957033074791),(670,122060556427291),(673,8276163991409976885158448925786157),(683,14020102025498623320093),(684,8892393622248250277990),(688,140203773485158),(694,8032096675049588280127517135863814),(696,576529478290178073),(704,1008928926708973726),(705,262470492037476332791782326278),(706,1148524019664142480),(709,93393098625424360997068820),(713,871539107576435633693464436761),(717,96718788372538105363038237),(718,7121285480700766822554),(721,1148524020469465245),(729,584378730055891841214181515404),(730,16108068909),(733,140203772993638),(734,316950432863150942564624302130),(735,32702415033070411585892720963776847972304901439522),(737,131407277252710),(743,106114751733918),(746,169328750559277),(747,100066832883737),(749,1531292598621413401),(750,4237577169921956737691160898535579338364133382),(751,132507191599206),(753,1049456922959487078),(754,1044943977483411558),(755,1148545460073734246),(757,12581242475850884522052),(758,65289927142860925175013524),(764,140203907399782),(769,108203214796076295335501894),(770,108863933456486),(771,14056905423509875359780),(772,77077913155329988798742681),(774,1085496718383169638),(777,18777292744922180246144588776728625158),(778,3837386668332997255209),(782,12282306662),(785,140200685985894),(786,131952670482535),(790,1711438235534450780),(798,1711438235534499917),(803,1391671665465262121),(804,14020088508101597437981),(809,31132533331943281297489928),(810,3837364157481820127252),(812,11438129874457992822839),(813,11543289900),(814,1648379043718709294),(815,1648378493627318318),(816,140203907399779),(818,128099950329896),(819,1085460430070202504),(821,11275149415),(824,169328482033705),(825,104465886945382),(826,11068532868722635128873),(827,15384998937021754146836),(828,1148550411701239910),(830,4169428079253632786452),(831,319424197616757348533497569350),(832,99139628415845147576139784),(833,139653681987788),(834,72846488337257945927811229),(835,122606016749714),(838,31435687263672109933821972),(843,1603343594650181673),(848,1085497266528395422),(849,1053962173263577112),(850,1612349146650828841),(860,95668317429913),(862,6494015113553259995269),(869,14757953772948514619450),(872,29319698004833102656118792),(889,14351864145614343290884),(890,14352044320389790793794),(891,14499438098204019703812),(892,983017480915924708765370204164),(893,9924645567924050903044),(894,14794586003383372529668),(895,14794766178158820032578),(896,14610172612439680614406),(897,66498041364285305107202188),(898,15089787958356128956422),(899,869298094457856157),(900,11400650846886532186148),(901,3481897),(902,11400664367030457630740),(903,3547417),(904,824254399589310608),(905,13134644792563606298692),(907,1148536115030319257),(908,3318025),(910,3219725),(912,3350797),(914,14462598659850004201478),(916,14794640053176776130566),(917,15532708014095745040434),(918,8707732492637753811089),(919,8560050433312564969509),(920,554002134774251556),(921,3252503),(923,468422744321892377),(925,140200618688569),(926,3514649),(928,3984960638516537376804),(930,107606942218118059579342916),(931,4612235514212950319145),(932,3547421),(933,8892375584757178097817),(936,71947061700085864401974235576005795846),(939,188188647669256628425568886788),(942,4501446951832549523492),(943,1148550409084133529),(944,3547433),(945,3219755),(946,7969750132551123648656),(950,3481901),(951,3547437),(952,869295345208918160),(954,1148524020133732499),(958,3547445),(959,869298094726135952),(962,34156139126037918580375564),(964,3547447),(965,3383611),(971,89070240825416),(975,767558489734897463723427012627),(977,3547457),(978,1711438235534458909),(979,3252551),(980,8117436689976502100125),(983,3481929),(984,3514697),(987,14499618272979467206722),(988,14610298737421724516418),(989,104465886945443),(990,3481959),(996,127554490146918),(997,3449173),(999,584364827150657803404757401740),(1001,3383639),(1003,77075773269958246540673171),(1004,3514711),(1006,3481969),(1011,756693807639068712),(1015,3514721),(1016,139648849559684),(1019,3449189),(1028,963859390498111574),(1038,316950433490457340159290130482),(1039,89070240825468),(1042,4722929492200654143508),(1043,62870636617056572025176197),(1044,8191340761511590469789),(1046,20771398479256600583629474769317969924),(1047,1396149973103861782),(1048,92369446019100),(1051,11437512781245968695303),(1052,1080956277935153192),(1057,37726371519691933227391263385283316031883854266372),(1061,15237560108916996194354),(1065,37783433354957087375556676),(1068,267426484172910318936398544964),(1069,15571017881),(1073,62870636635070970534658181),(1097,1787965339372404740),(1100,15532667476200869404729),(1113,986394433817075869),(1126,1148520721598988442),(1129,1053962173263708200),(1140,2548021),(1150,1085495067303846033),(1162,12618036865012607672345),(1164,169328146489364),(1165,1148518521636069513),(1166,96718677692073663105728537),(1170,1711438235534368827),(1174,855787295844049043),(1177,105565331324985),(1185,65893984296366659362726035),(1189,38690238328066108966756372),(1191,316950433490412303610844315673),(1199,140202632290487),(1210,12282282143),(1212,128657491853436),(1214,7895936133009253769302),(1230,96718788444595699803684909),(1231,169328549183533),(1237,3416373),(1239,1711438235534458939),(1240,3449141),(1242,15772393628),(1243,2150158270771006118228631549427716),(1244,3416405),(1246,169328549224468),(1247,3481957),(1248,2924853),(1252,93696104717478324525719593),(1253,237708969987889299084955287558),(1254,7121294492840642314268),(1255,3383607),(1257,3383655),(1260,1396149973103861798),(1261,3416445),(1265,391843957598060569),(1266,169328549183513),(1267,119307279974472),(1268,169328750559252),(1272,3514709),(1273,3121461),(1274,37783433354950488090935316),(1275,3246996292278258311188),(1276,169328750559273),(1278,15237560108916392214578),(1280,2793781),(1281,47832447000584),(1284,316950433490434828759296966704),(1286,316950432973853925004884025369),(1287,1612345297286537254),(1289,316950432973831394360752996384),(1292,13208400238161817026598),(1293,128657491853384),(1296,4103511359879034376757658085426249045511487494),(1298,2548009),(1302,797230050293841964),(1304,1711436586065690653),(1307,8560081978304991658116),(1308,3416421),(1309,3023205),(1310,4722875442958751342633),(1312,3121453),(1313,1878051628054413332),(1315,869295345141883030),(1317,486445390443913254),(1322,140203706032311),(1324,100616656674966),(1325,4169401058205624705053),(1326,316950433490412276672071237644),(1328,1616849447407878180),(1330,486445388296224809),(1332,1085462629294833800),(1336,187470088273940),(1337,396361850943848453),(1339,106115422937238),(1341,1044931881915932808),(1345,6085460710890110692861538700902412),(1346,7121150361716091158664),(1347,140200283398294),(1350,123616244075262640916799494),(1358,1711438235534327859),(1362,196266584064036),(1363,1540348728224448519),(1364,553999933335076900),(1366,99135754527523827993837585),(1367,12618104422856315822102),(1368,1603342497420738628),(1369,169328549224477),(1371,1391682661991268460),(1373,111225344855152483302383633),(1376,169328750559268),(1381,193137688850243785514731831302),(1382,869299193029795985),(1383,169328549068825),(1384,1387139474575925268),(1387,1711438235534458979),(1390,100616455266451),(1391,118209782268057),(1392,1387141124581597225),(1394,1531272257321074713),(1395,1387199398697910292),(1396,118210252169369),(1400,391853303514193940),(1401,1531277205794529300),(1402,107606942200094863365799956),(1403,1531277204519100436),(1404,186923486879773),(1406,1603343596999221284),(1407,972895730301067417),(1408,195720318345289),(1413,8892154895179686641800),(1416,508963386097508372),(1422,195720653889581),(1423,93694961032856553415655449),(1425,316950433490434827659516706864),(1426,316950433490434818862349959241),(1427,1144042409799164013),(1428,1896074823731003460),(1429,316950433158370913583748030484),(1431,14647039066893768007684),(1433,1022593785159866996892843524169),(1434,1387139475246972948),(1435,169328482000916),(1437,169328549224484),(1440,2292167329273735326001680028868676),(1442,3984965148164418510868),(1443,169328549142548),(1447,4722929499899786092564),(1448,11437512781245968597014),(1452,10920981429183494561800),(1454,16175005865),(1456,3394597271413501345812),(1457,2941225),(1459,11806492703663564595232),(1460,11806492703664705478697),(1468,103367511445551387431854150),(1469,169328750395412),(1474,4169428079253632819225),(1475,463042169349179571497212215443),(1478,911162558709718157058575507504),(1480,12618104419557713690646),(1482,15385161086951720943684),(1483,117659959255191),(1484,102816619552937),(1487,1711436585126092892),(1489,108205871442480931344859239),(1490,4612172464367923036196),(1494,104465886994601),(1496,999917878961709203),(1501,1085498366912733360),(1502,9408708775136103604384),(1503,17046929429),(1506,89464347826477860947042312),(1507,846786653983331405525146026057),(1510,1144019321196298385),(1511,881516070503195146088406614037),(1512,881516070503195146088742158357),(1513,92369177583640),(1514,1058450378654703789),(1517,32644576212316588014338068),(1518,8191327264457341984921),(1519,8154384221869138354346),(1521,4612127416274806833188),(1522,779215655408902277),(1523,968380035307593881),(1525,118210252169363),(1526,13135468948547038543908),(1529,12101460469257546833928),(1530,106115422937254),(1532,47832917008409),(1534,1148524020133920928),(1536,13208400242012188368934),(1537,111225898279988842824474669),(1538,911162558709718157057434427433),(1539,421969742677092898114105378711087295365124),(1541,1603343594650181668),(1542,13208332675371313324073),(1543,186923151458323),(1544,732894658104826098746225098777),(1547,1531272257321115668),(1549,4722929486155219402781),(1550,103669742927474992215539753),(1551,15053020599040051101762),(1552,1603338648525807652),(1554,11806425167262682382353),(1556,812122821726079750340384202820),(1561,23576857594766550171230217),(1562,2271892346101135253292025345753104),(1568,3800443658733900865572),(1569,463909248217456660),(1572,2693490377929156534280),(1573,10330573028832560971783),(1577,12281241623),(1579,96718788444595699401023535),(1580,38689795687284131500785737),(1581,1531277205727543316),(1582,1603343596932366372),(1584,973128469445687182570123968548),(1585,14610330273065281896514),(1587,2596457943596564305863289562537990),(1588,1860053724232704050),(1589,169328750559257),(1590,96718788228419618752290857),(1595,15237830327094399754299),(1596,7707632599819501670745856251396102),(1597,1603340847951454243),(1600,108207679151342560238952546),(1605,11437801045707047976967),(1606,186923151458371),(1607,140200686051478),(1609,576529477887787076),(1613,8043699253277296402579),(1614,15385052980216275828741),(1615,1148537216421052599),(1616,29924234800717893378031620),(1617,140203907703006),(1620,106390194929469984315006999),(1621,1603340298195673129),(1622,186922882859027),(1623,1715922041469288516),(1624,2924887),(1626,1148524020469522592),(1628,4169401060404647591944),(1629,316950433490412303611649531924),(1633,209460723597348),(1634,1391682661991022651),(1635,38690238463187841683177513),(1636,37783433354948290946506777),(1637,4722929499900859719716),(1638,38690238463182896699383849),(1639,8892199942721302167709),(1641,4722929492203607433289),(1643,262469585527588075253608267780),(1649,169328549183493),(1650,8634058123376297779257),(1651,17114194087),(1653,48383075483667),(1654,96718788372538105765756959),(1655,96718788372538105363095583),(1656,14056968488198980911154),(1658,886442141503232741825787453510),(1661,107606942200097062389055508),(1664,140203705983159),(1665,765081099126245985893602328601),(1667,32644834493765666227241028),(1671,2810197),(1673,869298093518225553),(1674,186922480246809),(1677,6235706646178032681105),(1678,20669980713),(1679,111225898279995991730290733),(1680,38689205188783198704107549),(1681,911162558709727160407928733737),(1687,19608344260406572436250161416688418884),(1688,12618104422856315822150),(1689,14315015690164528848900),(1690,1582216129874555527191914881269764),(1693,9408924973208125759665),(1696,111225898279995991998603281),(1698,118761685221488),(1700,1711438235534499947),(1702,7969682547216201883684),(1704,10920981429183494561830),(1705,4722929475159163674665),(1708,972865490711019541),(1709,1252046328155013143),(1710,4899282969),(1711,4612194955974827909128),(1716,463918595274227732),(1718,96718788372538105362980881),(1720,29231460138606606613491561500529595238517309833222),(1721,463910897484898326),(1722,34155549001384689297596486),(1723,1616842849667137604),(1727,1044931881914916901),(1728,1711438235534450733),(1730,1765463836863447070),(1735,1603340847951675433),(1737,13135468946345599369252),(1738,15237560108916727758898),(1739,108203214755541699262816303),(1740,103367511405016790553763859),(1742,1711438235534458931),(1745,792726454156722215),(1746,107606942240636057716105236),(1747,107606942218118059310743572),(1749,1148524020469522608),(1751,105015105847459),(1752,11806492730053186011177),(1753,15385147566806989733924),(1755,139646634565697),(1760,131950053171265),(1761,13134590746619298521124),(1764,105564391145529),(1765,14905446625006743543842),(1766,105565330546729),(1767,105565331456057),(1768,105564391800889),(1769,414379547988213765),(1775,13208400243661858463782),(1777,534854781218009700555769921681),(1778,1080963973643706393),(1779,7121204404911619604625),(1783,963870381587243033),(1785,96718788228419618752356384),(1786,3837364157482826915876),(1789,1603343596999467044),(1790,1603350194404778020),(1791,139652473626736),(1793,140203907358895),(1794,195720318050340),(1795,13171524772660922433586),(1796,869298094726373552),(1798,37782732144464316309250086),(1799,972861633695227913),(1801,139650191007769),(1802,132506252026009),(1804,12483272827),(1806,15571099801),(1807,119988322769652000655196164),(1808,14020088508102336061532),(1809,539060440918986535972388533450929365827590),(1810,8560081978854747472005),(1811,1044930232648343685),(1813,4722929499900859965476),(1814,76774906955189633609343124),(1815,11068816619138860818468),(1816,140200014897321),(1821,8321835033),(1824,4612172457768638513172),(1825,563000534915981332),(1827,1085473625686220960),(1829,117653515870233),(1830,37783433336936091527749677),(1832,169328750469140),(1833,12544348973408136495124),(1834,563003283695050772),(1836,1085498367650930864),(1841,4722659250933976137769),(1842,14564253849),(1844,16106987561),(1845,1148545462758285495),(1848,1044950023857815697),(1849,11437373172956122243097),(1851,10201563177),(1854,131952670539813),(1856,208915800236123),(1857,11437427216151650689062),(1859,131948911861785),(1860,131951596797993),(1861,105557411569689),(1862,11275304985),(1863,1540287703718486089),(1864,1391680462162591780),(1865,13208400242012188368963),(1867,507612242114560930430376452229),(1869,111225898279995991730429997),(1873,14362026009),(1877,195720318353475),(1880,186922815791124),(1881,186926976655433),(1882,169328549224473),(1885,117655730970696),(1887,96718788444595699400810513),(1888,968374536876777616),(1889,20669988883),(1890,6494015113553259995281),(1896,111225344864155832655814697),(1897,1148538315932745878),(1898,824241753258901528),(1900,139652338999399),(1901,13208400238713586335751),(1903,1391671665062608932),(1904,6936768500367971418155),(1908,139652540924057),(1909,139649251614745),(1910,486445390108368921),(1914,56629010030633),(1916,17047027737),(1919,1391679362986172466),(1923,123315045777652445849600045),(1928,95118695833658),(1930,15637995689),(1931,1603340845535617060),(1933,169328549068829),(1934,119997251088369715425460230),(1936,59152755405880320047005803218288558084),(1939,14362091609),(1942,12618577314011329257494),(1943,131403183644839),(1945,6085386449600359341903236829511696)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2185296 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2572113c6ed013d 0x147c10742399aba 0x90644b80c712ba 0x60c11b842b14c1) (w 0x25742fd80c70b5a 0x2574793820e8307 0x385403b860b10b6 0x9040c188d1018e)) (q (w 0x28e4580895c8307 0x18dc2f881591002 0x31c2d6818312e6 0x152c018415992ee) (w 0x10ac04d80770faa 0x216c4ae850f0a52 0x56427080c70d82 0x25cc200897a8063))) (q (q (w 0x1b040ac895d002a 0x26c6878eb08307 0x1dc291895d12da 0x1b0428780fb0306) (w 0x13840638031112e 0x1232018c97702b2 0x26e1a084350cb2 0x23440c1c393044d)) (q (w 0x137c36d420f8062 0x1ec441d836908b2 0x1ff43fd87f70efa 0x1cc44ae8afd0856) (w 0x17fc11b849d0936 0x89e31b803111a2 0x2954120c5c306fd 0xb361ef8e1d058f)))) (q (q (q (w 0xb3403b801512b9 0x25ec113838b1206 0x23440ac820f1262 0x3994360420f8062) (w 0x25ec113c3410bf2 0x25dc0ac820f12e6 0x56411c889682b3 0xcd2018c03111a2)) (q (w 0x56616484730cd2 0x1da102c20500ed 0x14a403b420f8a46 0x7fe0ff80768473) (w 0x1da164c55d00ed 0x15dc03b42cd897a 0xb5e2ba807685ab 0x1da1a5c57b00ed))) (q (q (w 0x130c03b43658af2 0xf1625f807686e7 0x1da1edc5a100ed 0x167c03b440f8a4a) (w 0x82e105807688a3 0x1da22dc55b00ed 0x7e403b447d8ae6 0x7de0fb807683f3)) (q (w 0x1da106c20d00ed 0x16ac03b42098412 0x126e2d28076890f 0x1da24ec5a700ed) (w 0x161c2c040778b52 0x12e62c384c68943 0x157a25ec5870a55 0xe3475a44bf8b0e))))) (q (q (q (q (w 0x13161c989f88987 0x300a263c38d1ce5 0xe344f144fb8de2 0xe1e1f483868a47) (w 0x2f1a25dc63b0975 0xe2455945258d6e 0x14ae1c98c488a53 0x331a13bc38904ed)) (q (w 0x18dc031454f8d8e 0xba6174845280c7 0x11fa04ec38d0139 0x17d408a44538d76) (w 0x11fe0188c66822b 0x77a2adc6b71665 0x4447241df8dda 0x1ba2afc8890abb))) (q (q (w 0x340c568456b8116 0x15be1cb8319045e 0x9ba2b9c9e51109 0xc4565421d843a) (w 0x15d6018882c84df 0x1ee22bbc0310e01 0xc439245798062 0x160601887288af7)) (q (w 0x1eda2c3c0310e09 0xc437f45978062 0x168601886f48b3f 0xa92233c03108cd) (w 0xc463042a58062 0x169e01888428b4b 0x7b22d4c031180d 0xc466b41ed8062)))) (q (q (q (w 0x17860188d708b57 0x93a2f4c0311a69 0xc460f424f8062 0x85601882148bef) (w 0xc9a308c0311c45 0xc411843278062 0x187e0188a8c8463 0x30ca328c0311941)) (q (w 0xc406c46598062 0x3f601880fc81b3 0x3c82336c0310ea1 0xc463c466f8062) (w 0x1a9e01889b68d33 0x8a2356c0311e0d 0xc404642298062 0x177601885dc811b))) (q (q (w 0x30d20efc03103bd 0xc418846b58062 0x1b360188c628623 0x184a16fc03105bd) (w 0xc404e46138062 0x13ce01884f2813b 0x482173c03105cd 0xc42a141218062)) (q (w 0x45601881148a87 0x6b221fc031087d 0xc42df41ad8062 0x2e601880b88b7f) (w 0x7b2018c0310b05 0x280c1e680b7816e 0xf3c2c58b1f0a46 0xd3c1b18773139e)))))) (q (q (q (q (q (w 0x11ec04241ed818e 0x3cc2b740858046 0x5b4074818a879b 0x11ee107844481d3) (w 0x1434208820d00dd 0x5c41cf450d8762 0x196405883c7054a 0x363c13c8029053e)) (q (w 0x26fc20182bd0582 0x1de43c5870b0eda 0x1cc4262834f0ee6 0x1b02014c2370726) (w 0x2b5c2e541718472 0x1de44d889bf1076 0xb543724523832e 0x160e36389f48adf))) (q (q (w 0x1c1a2c5cd3b17f9 0xf6c3b846d5876e 0xf4c09d43db86e6 0x5740b3840f0826) (w 0x7e410680568deb 0x1bfe070869a83f3 0x193e23584710c9d 0x33b2380c2d50a09)) (q (w 0x5bc3534705878e 0x173c20b416d82da 0xa045b18a0e8e0f 0x3b607680568e47) (w 0x2fd211ac6ad0469 0x1412356cd011902 0x261a392c2d5041e 0x40c3f847278a16)))) (q (q (q (w 0x1be416f4729820a 0x1cfe7618f1c8e63 0x40c68d813100ad 0x28e43a24131824e) (w 0x544b547459372 0x1d4e0638b508ea3 0x253a3b4c23d04f9 0x8dc31b806305ba)) (q (w 0xe5c28e854b01f6 0xb7649687f080c7 0x1dde06682e10122 0x3340d0803f05b9) (w 0x5f402a87f085bb 0x3943414055819a 0xacc0cd82dc81cb 0x154341419b8762))) (q (q (w 0xb2c0cd40558302 0x66e02a83b10756 0x116c159caf312d5 0xacc16442cb8a7e) (w 0x1dec4f882cb0d06 0x40c4528e13166a 0x684073803f0fe2 0x1bc1e9808b1222)) (q (w 0x3341d882250336 0x66e02a859d0a7e 0xb24031c6eb00c5 0xcdc46f833f1332) (w 0xec4396806f0eee 0x68439488a501ca 0x1bc3bb83ab058a 0x3341d8819b0e5a))))) (q (q (q (q (w 0x39602a859d1336 0x2bc33b87810b51 0x237c1e0806f046e 0x193c6e98e47199e) (w 0xd3406383b112b2 0x147470988b31222 0x3340738729114a 0x116c02a859d0a7e)) (q (w 0x39424986831166 0x20a42b581a0815f 0x124c3418537015e 0xec402a859d01ca) (w 0x237c031899a80ab 0x1a0c13882431332 0x60415682450fe2 0x11cc0c988a502fa))) (q (q (w 0x7f42ce8205037a 0x15406683b11c5a 0x122c06b805680c7 0x3a5c01b82e1055a) (w 0x5f40bd87f1007e 0xde0668093034e 0x604381808b0efd 0x18c0c880370d06)) (q (w 0xde1d880550f52 0xec42d9803f010d 0x1fc415880910586 0xdc23684711936) (w 0x6542ce4055819a 0xb0c1218ef880c7 0x326c3f882b10122 0x33401b846d08e2)))) (q (q (q (w 0x229425f86f4810f 0xe402a8063010e 0x1fc404882c3007e 0x11c41588c9b07ae) (w 0xec4066803708da 0x1563848d1c806f 0x1a0a031c65f0d11 0x99c5fa40878ab2)) (q (w 0x24e3758b8c8123 0x2be265843d1ae9 0x296a06bc23d0951 0x19143b440e58a36) (w 0xb3407080868323 0x126c243847d06ca 0x5c43a88dfe810f 0x3862d684e11336))) (q (q (w 0x23dc1b383b7177d 0x20ec36d86450b72 0x1f443e58e470efa 0x994271899904d2) (w 0x25ac22e842b002a 0x152c070850f1cca 0x1ac4270899b02e2 0x24fc2d686af0d52)) (q (w 0x64e311826881c3 0x2de0a380b70291 0x196032831f0805 0x16420a3c20b082d) (w 0x114a05fc595017e 0x2fc26584e30892 0x5261988268817f 0x656269811d09e9))))))) (q (q (q (q (q (q (w 0xfac1f681fb170d 0xed4081892d05b2 0xc6c18685768337 0x1cfc16f41bd8c22) (w 0x7dc02b424593b6 0x1d43b841f78412 0xa32138c29102a6 0x3fc24f428d89c2)) (q (w 0xa3403a84688563 0x9261978248851b 0xf7c56642b380ea 0x5240a942c3856a) (w 0x25ac00a899a8293 0x15a162c2c302a7 0xb2e095837b159a 0x9c42e7840d0709))) (q (q (w 0xb2a138c149001a 0xe04165c27104c6 0x39c3058070859b 0x103403a8de70536) (w 0x3414682cd065e 0xb2c138824d0292 0xa2c3b8400d858a 0x9c6138814900ea)) (q (w 0x9c40b2800d0471 0x592006c1490596 0x52413882c58a4e 0xb0c00689870596) (w 0xa346b48986801b 0x323c1c1824d01ce 0x526523826902ba 0xa2403a832f06f9)))) (q (q (q (w 0x5260a48271801a 0xa345fe8d4d130d 0x52409585cf044a 0x81c1244289801a) (w 0x2ff44c342078512 0x5540a4812b0b9e 0x17cc6104249840e 0x2e4465882898b5a)) (q (w 0x341128249087a 0x2ff476c850f021e 0x81c0aa828d0b9e 0xb120a4c1490256) (w 0x4bc523827104d2 0x9a40ae41498292 0x1ab41de4155948e 0x274c1ef83710822))) (q (q (w 0x17c458e87f312d6 0x524475828d0b5a 0x182c1bd874a840f 0x259a124c12b0cce) (w 0x4ac2e78249040e 0x3401f824302aa 0x3614681491d76 0xfe0a4877512d5)) (q (w 0x1e5c3dd83df12d5 0x360a4800d007e 0x4bc2938a4707e5 0x2c42006c2b3001a) (w 0xf4431403f869e 0x23b407f803e807b 0x38920a4c91f116e 0xdcc01e415580e6))))) (q (q (q (q (w 0xae201ec3470412 0x12e434d42078dbe 0x9c64be87d68493 0x5c2146c4450bc9) (w 0x334a159c985002a 0xf44c286450dde 0xacc4c183330536 0x2844b0800d126a)) (q (w 0xccc51b403d80ea 0x23b401e82b31306 0xad403a80a112c2 0x22da01ec28d130e) (w 0x10ac32a80ff0262 0x8941ff891f069e 0xce4713829b1012 0x16b42f9803d08ea))) (q (q (w 0x38c40508075051a 0x4c64c38961056a 0x26140b280150411 0x9c44c3428d8d7e) (w 0x2024093828c84e3 0x1d4305898312c2 0x1bb431b8c588567 0x1b8c4c284ab0cae)) (q (w 0xa34104837b10c6 0x1144be88b701ca 0xacc5f282430112 0x3449a84750672) (w 0x260c4b084e1130e 0x11603a80a10c16 0x260c1df82030291 0x367448c41498312)))) (q (q (q (w 0x59c4c280e70dda 0x20ec40a84fb0472 0x52c3fe87f70efa 0x18ec0a488b703f6) (w 0x24d403a804511da 0x25842708987001a 0x116098860b1306 0x4c627d8a3b1639)) (q (w 0x1164c380450569 0x18dc36381a50b89 0x52e2f885ad0dda 0x24d448f81a5930a) (w 0x99c0228427001a 0x377c32b8d008407 0x18dc2e287f313a6 0x109c1018985018e))) (q (q (w 0x17c42d6824d008a 0x246c534898304ce 0xe12101c8ed130e 0xa445f2832b05d6) (w 0x246c02183a50406 0x80e4768045130e 0x11b4248808f043d 0xad471883390872)) (q (w 0x23b410183ff04e2 0x80e0228987001a 0x87e022800f086d 0x4c435c823902cd) (w 0x24d433d8149116e 0x260a098c961056e 0x3401e81310c16 0x99c1318203056e)))))) (q (q (q (q (q (w 0xe9402089871236 0x4c201ec045043e 0x104101800d1c62 0x10c5858983074a) (w 0xf456e891b008a 0x10c14b84e1130e 0x261c01e8add1236 0x6944c1403d808a)) (q (w 0x247c30e84270cce 0x97c48d844f12ea 0x3449a8045007a 0x106574803d930e) (w 0x10e03a820902c9 0x15c0e7841f17b9 0x2b7c13182670086 0x10401e812f081e))) (q (q (w 0x2b7c20f82668083 0x149c01e8aff007a 0x165c6c2403d807a 0x37ec51d8e9a808b) (w 0x8946d1412f8c76 0x121a098cd4d1ad2 0x8720a4c167019e 0x11c425041a599ce)) (q (w 0x5d407f8a70839f 0x27c44df8da68407 0x502104c77b0ef2 0x87e34e869f0c42) (w 0x18c4121c6430061 0xa3611e865484e3 0x13ca14bc1f9082d 0x1df441d835f0c06)))) (q (q (q (w 0x40410984ad13a6 0x1fcc3fe87f71a9a 0x2d1452588590cfe 0x5431b87130472) (w 0x10f406385f30b5a 0x2ac41dd42b38a26 0x2ab43778ca905e6 0x239427b8a0f0ba6)) (q (w 0x274c3d789bf0fda 0x1f343e5844d0fa6 0x8e42a584e30f8e 0xacc479860b0d82) (w 0x214421e85130996 0x17cc2d6865b11ce 0xb0e06388f511d6 0x216c00a860b11e5))) (q (q (w 0x23d416188ed0e4a 0x8e2161c8eb083e 0x1b0447988f5002a 0x23ac16184e1044e) (w 0x353447542c391ee 0xc8c47686c10682 0x35cc7078652858b 0x23841c588eb0896)) (q (w 0x26a162c889058a 0x1b02165c773139e 0x230c25382c50682 0xb1647988890586) (w 0x129c62085f911ed 0x132c28788eb1cca 0x8e42a5852711da 0x222416188f3058a))))) (q (q (q (q (w 0x5447542c591ea 0x1b02166c8f5058a 0x8e433d82dd8a72 0xb1444482c3059a) (w 0xb0c0c188c285bf 0xf7c16342eb91ea 0xb0c4618d1d11c2 0x1df447b82390d82)) (q (w 0xb7c32d8d8f0ffa 0x17fc31b82eb11ca 0x230c47a82c5059a 0x35da161c8890586) (w 0x195c69785d30b12 0x307474785650dc2 0xb362ae82c2858b 0xb7e1618d5d11d5))) (q (q (w 0x22a41118c6b11c5 0x1f543be89b90bb6 0xb0c09e81370fb6 0xf7c10f42eb859a) (w 0x43c470838107b6 0x1adc21e8b91122a 0xb34360850f0586 0x196c04e8ae4843f)) (q (w 0xbac10f861d11c2 0x1b0428788eb0996 0xb7c46183450c16 0x23cc16682c310a2) (w 0xb366ae82c2843f 0x83c5ae82df1185 0x87e479821f11da 0x1812175c72511ed)))) (q (q (q (w 0x23ac23d82c31dda 0xc3610788ed0996 0x238404ec09d1a29 0x18dc16f88c3061a) (w 0x143c10f82c310a2 0x83c47684cb11d6 0x19f417588ec861b 0x138478a82c301f6)) (q (w 0xc3436082cd1186 0x87e47a88eb043e 0xb362a680f51971 0x23ac10f801511e9) (w 0x196c27c8e5285d7 0x3ec10f851d11ea 0x23cc16f88c3026e 0xc36161813d05d6))) (q (q (w 0xc6e1ef8c9f0979 0x2d7418688e111ee 0x23cc2af82df1186 0x87c161813d05d6) (w 0x17641798258843f 0x300413342598ba6 0x173c14b4267849a 0x34606884108587)) (q (w 0x1d4a16fc2050831 0xd5c3cf42eb8232 0x1b0c3628578861b 0x18f46a484f28663) (w 0xd1e16a84448673 0x3afc62b83cb01f9 0x3f63be87a30cda 0xdd2184c1e90611)))))))) (q (q (q (q (q (q (q (w 0x72425043578796 0x316c35341c98a76 0xd9611e85cc86bf 0xeec40585690b2d) (w 0x28642e982f30cba 0x1d52179c5ad1db6 0x96612c80690e32 0xdc626784cd0d4d)) (q (w 0x1504271438389c6 0x7640f4857a870b 0x1ebc3de825883d3 0x27f4298852484b3) (w 0x249a1d2c7d309a2 0x3cc5a343ab8762 0x10641f185ce8777 0x31477043bf8826))) (q (q (w 0x10441e082cf073a 0x8944608337077e 0xd3c0c88ac1043e 0x1df441a878b0d8e) (w 0xf5e31b89af1082 0x23040618125077d 0x22d2092c3d7066e 0x1fdc092821f0976)) (q (w 0x49631b89af1076 0xefc208820d059d 0xefe37588c10992 0x4941ebc5fd1169) (w 0x30c2b94125877e 0x7e21dfc8c1001a 0x20ec4d786eb1c62 0xd3c5fe83bf1362)))) (q (q (q (w 0x1b6a1dfc8c10c6e 0x26fc41d85c509ae 0x1dcc3bc89b113fa 0x1b1c31b834f018e) (w 0xacc38080e287b7 0x130c21588850472 0x22c442488b5083e 0x10ac218823087e7)) (q (w 0x27f43fb85c50b5a 0x20ec116823f13a6 0x1bac4d78e2b106a 0x21242d683db07e6) (w 0x18dc1a780c71162 0x2fe21edc1250d8e 0xa5c44280e30782 0x22d400a8171041e))) (q (q (w 0xf6c27086c10bce 0x230409283bf1156 0xef415b833707ae 0x38e45f839b024a) (w 0x1612092c4c90b45 0xe6e701805d159a 0x87a1dfc51109c5 0x78450943d791fa)) (q (w 0xf6e1f583a683c3 0x2fa0f0c55103c1 0xc5470640bf8d76 0x7d40e6876487e7) (w 0x182c42d440d8142 0x138c2f58b24884f 0x10de28984cb0856 0x173a013c0270ca1))))) (q (q (q (q (w 0xec410f44398696 0x10f435b82c48893 0x132c21586010b5a 0x17e41a386e0858b) (w 0xcfc10f4347886a 0x10061a08400867f 0x323a049c6370125 0x7340e7444d839a)) (q (w 0xd2c16141cf89b6 0xb0e27086e50bce 0x1f4c4e98cf51d1d 0x2fca229c6b7087a) (w 0x10e4372436f86de 0x5e44bc4297852e 0xcf41d184be82f3 0xe8e0088886867b))) (q (q (w 0x33c21cca7b04e5 0x11b625c8e710146 0x25a2238c69d1cb2 0x4444d448b8a96) (w 0x8c24287568923 0x482253c2bb057a 0x1db441d8a831b02 0x8c1b487791362)) (q (w 0x1bbc0018001004a 0x3bfc09040038092 0x31c56086c7069e 0x17a454140258dde) (w 0x15ec3b1800908c2 0x1b1411a85e08243 0x9bc09082358a86 0x187c2cd8d81004a)))) (q (q (q (w 0x1242bd87630006 0x1bbc202840b03b2 0x2cec560826e804b 0x12411784050ef2) (w 0x35b418a840b03b2 0x92254c6ef0726 0xd84012c9b11076 0x1d8c00181211126)) (q (w 0x12a42bd85770eda 0x35b4202859b045e 0xe4c377840b03b2 0x150a001c049062a) (w 0x2562090c5a10d8a 0x12b64488951044e 0x12b44498cc30241 0x20c38f871b0e42))) (q (q (w 0x17ec01184850c6a 0xaec15e84a71a46 0x1c2c3b687dd0502 0x2a72011c049045e) (w 0x20f43bc83610a96 0xbc417782f50046 0x35b4202859b045e 0xc541c986ef123a)) (q (w 0x1db40128ac08047 0xc5401184a90006 0x1bbc1c98d6d045e 0x9fc026826e8007) (w 0x2b8411780030ce2 0x35b420287610efa 0x1e8c377840b03b2 0x360411a4023862a)))))) (q (q (q (q (q (w 0x19e44b340258dde 0x17fc12985ef049a 0x331456040498c02 0x5e622d81788243) (w 0xa3211ac6f11a41 0x1bbc492428d869e 0x129e22987f2890b 0x27045a344a99602)) (q (w 0x12ec4e085d4895b 0x12a62d684a88973 0x1042264ce31052d 0xbc4137432f865e) (w 0x1844189857684df 0xc4e31d8c0485e3 0x347a268c1011939 0x18ec01444d38632))) (q (q (w 0x136e13484168053 0x37e0b280df02cd 0x2322279c3c3127d 0x6e227ac8fb007a) (w 0xab410f41b98376 0x18c432183708377 0x1b1c1a78a3113fa 0x1f1c116823f018e)) (q (w 0x3822156c7cb1076 0x87c15681170762 0xf642084371847a 0x13de19b83b11332) (w 0x3ac427cc7251305 0x13ee4b3841f15ee 0x2bdc292c4e102e1 0x228407f896709f6)))) (q (q (q (w 0x84c12c44fb8022 0x17cc289843d085e 0x259c038842b0512 0x18742d689bf018e) (w 0x1df4294890d007a 0x9d427d87d10f9a 0x24ec00888a101fe 0x84e57c896680e3)) (q (w 0x14e475885e31305 0x84c11c86c112ce 0x1554123425981fe 0x259c4cb8b370856) (w 0x3fc27088db1cfa 0x7a123c34d0bde 0xfdc6d783030d7a 0x106420b821f0762))) (q (q (w 0x19542e78225047a 0x4a4392850b025a 0x24341a685ef0416 0xc0e11c86c11e2a) (w 0x15943d7848f00ed 0x61c289843d0f9a 0x10ac18189831d62 0x91c2d681b712ce)) (q (w 0x1b042f7820b01fe 0x30820c3c90d0472 0x26fc1b389670d62 0x1f443e68e7d0efa) (w 0x17bc0c3800d04b2 0x61e07f82390d82 0x265c0dbc6450065 0x2a44c1821f0a22))))) (q (q (q (q (w 0x1df45bd811717ce 0x61c07f82130fa2 0x24ec00688db046e 0xab42dc8a30848f) (w 0x265c08b86c704b3 0xd9c11e821f0152 0x254443c87d10efa 0x61a156c34d01fe)) (q (w 0x20ec15641878426 0x91c48681870f96 0x4944cc41879276 0x126c24484a2824b) (w 0x3932109c23900ee 0x71c14684d509b2 0x138411e842b0b5a 0x31c36086450bde))) (q (q (w 0x181c36d41c78d8e 0x152c322823d0856 0x259c0e3850f0472 0x2284006890d069a) (w 0x265c36383b7043e 0x49609283b3022e 0xbda061c0c31331 0x152c2c189990c8a)) (q (w 0x265c111811701f6 0xa32061c13d0186 0x87c2d6842b0be6 0x45c4b3861d0daa) (w 0xedc16f42478446 0xab61fc821f145a 0x260c10781c7132d 0x24346f282ad03da)))) (q (q (q (w 0x259c08b834f048e 0x21e445e80c30446 0x2dea061c0fb07f2 0x1f2c3be883b04b2) (w 0x1b1c2aa84eb0fa2 0x21e42158997038f 0x259c28f80fb12a2 0x6ac04842478186)) (q (w 0x130c27b890d043e 0x1f443e6877d137e 0x10ac4cb855509d6 0x30c4b3851f01f6) (w 0x22f2061c247022e 0x30c4508125030e 0x114c3e340c387f2 0x11e4179412589c6))) (q (q (w 0x2ab422c8b010c5a 0x1ebc4df883b1d1e 0x1f343e587d313a6 0x10ac2f984e30f8e) (w 0x10f428884cb0a96 0x324c1388df4848f 0x152c1c4848319a6 0x9662d6842b0a36)) (q (w 0x324c36e8ceb0485 0x20ec3168389032e 0x138c3e887cb0efa 0x24ec4a888790856) (w 0x146c4cb854b0186 0x11d4721821e8487 0x25d4227814f022e 0x9c6073825f14b2))))))) (q (q (q (q (q (q (w 0x2f44928f11043d 0x2bc427c42ad8dde 0x8e436089671e2a 0xd8c4d8883b055a) (w 0x7c0738389069a 0x1c445e8103020a 0x266400888a1132e 0x1872156c0c31276)) (q (w 0x121c06a89670262 0x5340a7853f0a96 0x296413882b502a2 0x7c156890d007a) (w 0x22840738103020a 0x1c445e893b0022 0x3564cb80c31332 0x114c289843d00d9))) (q (q (w 0x10ac39285ad1306 0x17bc78a84e100b2 0x7fc360816712ce 0x24ec00888a10472) (w 0x30c4cc8071117a 0x1794486414d81aa 0x91c22284e10486 0x31c4a884ed0996)) (q (w 0x30c49d814d0dde 0x17b20a8c967132e 0x1df40cb42438d72 0x1a642bb884101d6) (w 0x33bc241824305c6 0xf4293890d0712 0x1fac25981511306 0x146c2158b950f36)))) (q (q (q (w 0x22844a8887912ce 0x266403888bd0022 0x30c49d86ef01aa 0x1c64cb814d0a96) (w 0xc5a061c3df0991 0xadc1dc40d580c2 0x5461da821e829b 0x87a121c3b7043d)) (q (w 0x193410f42718676 0xb7e325821e855b 0x87a171c2b70779 0x23c10f42e185c2) (w 0xb6e16d821e811f 0x87a179c337043d 0xcb410f42af855e 0x226044821e85ef))) (q (q (w 0x28da045c08b043d 0x29410f4303856e 0xc5e5ea821e814b 0x87a196cbbd043d) (w 0x108c10f433797be 0xec64a1821e8677 0x87a1dac4fd043d 0x38b410f43b79c4e)) (q (w 0x336066821e8773 0x87a1deca69043d 0xadc79743f78d0a 0xb46168821e8847) (w 0x87a1c3c2b7070d 0xadc284442f88ea 0x11d6304821e856f 0x87a237c46f043d))))) (q (q (q (q (w 0x61410f432b8656 0x2a6054821e830b 0x87a23cc6d5043d 0x143410f4087810e) (w 0x66e0cd821e891f 0x87a251c6ff043d 0xeac10f4037806e 0x5560aa821e8757)) (q (w 0x8a210fc42b0d19 0x36644dc8a3900be 0x20041b78c1d0c86 0x303421e8a4b1ad2) (w 0x8a6300842b04a6 0x132c2d6842b0249 0x6c0098050824b 0x2342d883828037))) (q (q (w 0x173457a85c90c72 0x3c54282405198ba 0x23ec008888a811b 0x91e35b824686df) (w 0xe0e63487c71919 0x3be26780ef09c9 0x237a00dc01d0035 0x1c446d401d801a)) (q (w 0x10ac28d8bce8967 0x27c42f7896715e6 0x13263bc89bf0ef6 0x259c7348bd115e5) (w 0x26fc3bd89f10966 0x1324360850f0ef2 0x12cc73e8d1d0a96 0x3932267c6eb00e2)))) (q (q (q (w 0xed41d9851b1c32 0x22f465a89671cd2 0x152c25981870326 0x64e2598e89027e) (w 0xed435a85931179 0x2647218631099a 0x1ab40f281170b06 0x10c440087390fd6)) (q (w 0xe5c6ae87370cee 0x2544259851d01f6 0x7962d680c70a96 0x1d1c65a86c702fd) (w 0x61c45e83b503fa 0x257c2b281e51142 0x12cc73e81930c4a 0x243409f854b00e2))) (q (q (w 0x1bbc3758999099e 0x2be44e6805282ff 0x1fec35589f11c9a 0x17d4144851b1882) (w 0x95444582271202 0x4fc46282370a96 0x32c19640539222 0x27a40d5872f022e)) (q (w 0x1f343be89bf159e 0x3ec2a58af30fa2 0x241c293888b026e 0x152c48085f3024a) (w 0x1004701850f0b0a 0x14c1a28b5d0c16 0xc6a029c13f1222 0x23020c9cb5d001a)))))) (q (q (q (q (q (w 0x6ac1b881e588f2 0x1f343be89bf159e 0x16b44b58af30fa2 0x3ec521873907f6) (w 0x64c452888112b2 0x2d7409b850f0a96 0x4fc029800d068a 0x191428189288637)) (q (w 0x1b44460847902b6 0x8dc1cb852100ce 0x152c2658c4080cf 0x229419189871e4e) (w 0x19e4b5823700ce 0xd3c726820303c9 0x261c1e989290d8e 0x357445283230e96))) (q (q (w 0xd04360850f0a96 0x8dc4b5860100ce 0x75a0f2c8df00cf 0x113437240198032) (w 0x19a400c8c8f0272 0xf7c2228a550bf2 0x87446687ce8033 0x1b94343837f0442)) (q (w 0x11cc06283df17d6 0x295433486911d82 0x4d40538bfd1b56 0xd04062cc8f1cd6) (w 0x9a42c541359cd6 0x295400c86690e96 0xc6c0f283df026a 0x17e2029c13f00a6)))) (q (q (q (w 0x380c26d4135888a 0x89c305805c8273 0x75e74688a280bb 0x1df40ac8ac1022d) (w 0xa2407f87fd110a 0x2f4c44a838b0896 0x6640184159910e 0x8244f886310c86)) (q (w 0x33ac4de86550ef6 0x147c215884d1196 0x66607d834d1aba 0x233c08ac2370229) (w 0x5642eb819910ca 0x75c1ee85ad0cd6 0x13c08a415986d6 0x71a027c0fb1886))) (q (q (w 0x294453811581fe 0x233c215851b1c9a 0x1b1c2a5884d1196 0x45c3928d451dea) (w 0x19ac1e083d907c2 0x89c09c8527083e 0x229a0acc67b02b2 0x23742aa8645014a)) (q (w 0x144c33581250952 0x11142fc813907c2 0x132c04e40a591aa 0x16b40a1409d8a32) (w 0x78c26341438cd6 0x46428c81430782 0x19ac2d6843d018e 0x8f425382888233))))) (q (q (q (q (w 0x46444380a5067e 0x17e433585ad11aa 0x34ec3a54119888a 0x46446283df014a) (w 0x29608c88c50032 0x45c314820918d5 0xa5c1b983d90d42 0x4f407d8137097a)) (q (w 0x16140508b5d0a1e 0x1a8208cce03068a 0x226c1b984a90c52 0xe6c05085f3097a) (w 0x16142f9842b0232 0x2d7430583dd1c06 0x1a82052c0a5068a 0x214c1eb862908da))) (q (q (w 0x17cc30586c71c9a 0x228c2a5842b0142 0x2be45008ab28233 0x46408b8223110a) (w 0x2d7428783451116 0x10e414c4119826e 0x82423b89e48287 0x1a8420b862907b2)) (q (w 0x3ec0a180cf0196 0x28409b842b0232 0x149c1078e6b0be6 0xf7470182d30a1e) (w 0x4661a28b5d0c16 0x19ec48780530e49 0xb4c1a48159018a 0x107c08c83f91c06)))) (q (q (q (w 0x3574052411987ba 0x2a1445b41998232 0x8dc32980ff00b2 0x39c6b9810f0716) (w 0x11142fc82a70896 0x226a0ebc119014a 0x17e415381d71c96 0x75e08c8445014a)) (q (w 0x29413a80191115 0x6660cc81d70232 0x8e422c85891881 0x353428984cb1d1e) (w 0x1fcc3e9842b087a 0x78e14487fb0f62 0x6640f1875f120d 0x8dc30085f903ae))) (q (q (w 0x29608c8445014a 0x240408ccef5119d 0xf04052822700ba 0x174027889480bb) (w 0x1b8c52a80a51202 0x13c0ac8134809f 0xf8c053890104ea 0x13e0528a550dc6)) (q (w 0x233c305847107b9 0x29c52a80a5009e 0x462027c6e307c6 0x1a743058341014a) (w 0x29c480804f06e6 0x1b8c1e083e3059e 0x2402027c0a514aa 0x10d40528159018a))))))))) (q (q (q (q (q (q (q (q (w 0x4e400c405d809e 0x81c09c401987be 0xbaa062c04f014a 0x3143c488950722) (w 0x240412986a5100e 0x29402e89610032 0x9d402784350cae 0xf642c181168033)) (q (w 0x32c34f84170c52 0x64c2458143019e 0x4dc305804f086a 0x3ec4b48e030b0a) (w 0x31444a8019119e 0x6d408b405d814a 0xf041ec890112c2 0x17414b80c3041e))) (q (q (w 0x22545ae813712d2 0x29400c80c5119e 0x19ac30a40199c06 0x233c19f830b086a) (w 0x7341c08901068a 0xd2416780a70dca 0x66052804f0032 0xa241b7855b0fe5)) (q (w 0x132c06382370452 0x1fcc0188d92809f 0x190c31885450ee6 0x33ac254812508a6) (w 0x226c2f988a30856 0x143c4488845112a 0x8e42d6873b041e 0x4423d85f90032)))) (q (q (q (w 0xc633d8019027e 0x228c4438513009d 0x224442288951136 0x17611b81e2809f) (w 0x1c94008804f0bde 0xd1c360860b083e 0x19ec00c813f0062 0x3404640844e814b)) (q (w 0x274c3be8ac1022e 0xa2448387f30ffa 0x21b42d682370172 0x442f780c7014a) (w 0xd1c360841f0e4a 0x6409f83930062 0x15b427840a58cf6 0x1724359889308aa))) (q (q (w 0x1df451c87d906c2 0xc3c321863100be 0x201c4008805063e 0x283c39187410506) (w 0x8dc2d68393018e 0x23c16d405f887a 0x88410e8a1b07e6 0x19a43498691049a)) (q (w 0x340422782950cc6 0x2f8c05c81171202 0x8dc26582d70696 0x25844b482b90b5a) (w 0x13c1c980a510ca 0x1c9433d813f0022 0xd1c360860b083e 0x15d2047c0190062))))) (q (q (q (q (w 0x18c42a287c7195a 0x49411f822d08a6 0x78c2d6842b0952 0x232c46a88dd0a26) (w 0x13c04788cf109a 0x182c20f87250022 0xc436083470bde 0xc633d8019027e)) (q (w 0x228a027c0111129 0xb9c560408f8022 0x210407887a30efa 0x152c377848503ce) (w 0x2941e188c4814b 0x31dc3d18c8b080a 0x1b1c41a8841139e 0x30e06386ef090a))) (q (q (w 0x29410a8df31189 0x4040788c8b1582 0x1e2c63487a30efa 0x20d442081e7139e) (w 0x1b1c06184850a96 0x2961a780c70dde 0xa1a061c6f90379 0x26c4385879d0006)) (q (w 0x8bc18a83610ef2 0x32e3148cd2818b 0x182c1ee86ef05f2 0x4fc0478031009e) (w 0x13a08cc67b0032 0xc404786ef0196 0x19ec00c813f07ba 0xa5426086a0826b)))) (q (q (q (w 0x4fc2be857f0036 0x198c09a867b0032 0x91c24841198232 0xc404786ef009e) (w 0xf7433d8019027e 0x4d424b41399122 0x20fc3f785910956 0x4641998117090a)) (q (w 0x146c37785650afe 0x23c018854b009e 0x6409f80110272 0x1c1406141198cf6) (w 0x3ac30840c38dde 0x125c2558599042a 0x2b0406182710196 0x1e8c3be87ef0e0a))) (q (q (w 0x210441f81010f16 0xd3c24281e7106a 0xf7437781170d8e 0x152c2418891108a) (w 0x13c018851b011e 0x6409f8011026e 0x276c39840c38cf6 0x5441ba87811356)) (q (w 0x60476981a1021e 0x130406980c90036 0x125a00dc34d018e 0x404442801b0196) (w 0xdbc4a580e701fe 0xfb416c83e90666 0x328c06186e50782 0x152c24181390232)))))) (q (q (q (q (q (w 0x4442288910a36 0x23c377804f026e 0x19ec00c813f0062 0x11fa00dc3dd083e) (w 0xc4377804f0e76 0x444438891108a 0x6409f808f0036 0x40410a401b8cf6)) (q (w 0x65c4a58405080e 0x1bbc1a783890786 0x1e8c41a878b0d8e 0x1f2c60788410efa) (w 0x30e2a584851076 0x20d406189cf1915 0x1b1c2a584850706 0xe241b5834f018e))) (q (q (w 0x26142938d448187 0x26c2d6881c8197 0xe240f380c309aa 0x1b1c377834f018e) (w 0x121441a89cf0a96 0xc433d8019027e 0xc8c21388c48137 0xf448340c38036)) (q (w 0x26c26280c311aa 0x32c24288410efa 0x6409f801b0062 0x152c40e409b8cf6) (w 0xd3c06386ef0d8e 0x8f423a88dc8187 0x17cc0f1805d044a 0x30c4b4801b044e)))) (q (q (q (w 0x132c27684450cc2 0x6409f80310136 0x114c03640d38cf6 0x89411e83bd00b2) (w 0x10f46fa88dd00db 0x6c09e85f30172 0x25a4215887d0a22 0x198406180d3121e)) (q (w 0x26c26584ed088a 0x19ec00c813f0062 0x26c27684450bf2 0x25a416288dc8137) (w 0x6941fb40d38a22 0x306c314844f116a 0x372406089010322 0x49443288cf0172))) (q (q (w 0x19ac06986ef0a96 0x4f433d8019027e 0x144404d81170036 0x13b422285f90062) (w 0x14ec1c383b68183 0x4ac12f84a10f2e 0xffc543844f056a 0x66c066879681a7)) (q (w 0x2f445a827102aa 0x24041a6838904ee 0x2f62a582b901a6 0x152c05e85f30249) (w 0x2f6265851109da 0x17cc21e806d03c5 0x182c05e89690856 0x111433085f90182))))) (q (q (q (q (w 0x6409f84ed0a22 0x45c00d80310cf6 0x17cc12c406d8136 0x2584483886d128a) (w 0x182c01e822710b6 0x6c03680cb0dde 0x19ec00c813f0062 0x25141c9847e817b)) (q (w 0x2312060c6ef11aa 0x195c749825908fe 0x15940cf84ab0946 0x373c2858505025a) (w 0x191406085270e2e 0x19ac6698edb0c52 0x31c113841f0b5a 0x200405e809b022e))) (q (q (w 0x1bbc2a5842b172a 0x1b40658019027e 0xc428d867b0036 0x65c05c82ca8063) (w 0x372438b82371202 0xc44328961119e 0x26c08b806d017a 0x4f433d8019027e)) (q (w 0x6e4b580198036 0x261a018c5fb00b9 0x17600c89110646 0x922036c01b0062) (w 0xc140e2846b056e 0x49c05384db0146 0x2fd453b82210256 0x244400683d30152)))) (q (q (q (w 0x91c4b5409b8032 0x237c6db803d1336 0x26c09f89591222 0x26e03680190cf6) (w 0xf44cd84cb0185 0x4fc2d6891111be 0x45c03680190cf6 0x6400e409b8136)) (q (w 0x64036809b1222 0x1b600c8910803b 0x3446f80671335 0x1b02033c01900da) (w 0xbbc33a406d9dd2 0x641a0806c8137 0x237a00ec01d00ce 0x6402e896b0062))) (q (q (w 0x8e4360834116ba 0x103403b401d803a 0xc610580a70d2a 0x37a02ec0a10265) (w 0x46a033c00f00f2 0x19143fb81a31076 0x234a051c1ab05c6 0x29e16d82df055a)) (q (w 0x53c01a80390146 0x29a01ac8cf00f2 0x894121810b0076 0x59c0738655051a) (w 0x3bd4467842b006a 0x19c1aa87650b5a 0x96c23e81170d8e 0x4ec27680cb0a0a))))))) (q (q (q (q (q (q (w 0x15c3b282ff00ce 0x17bc00e836b00de 0x106402e8341083e 0xc40a383c10416) (w 0xd633d82390d82 0x26d42b181411775 0x1dc243815b0a6e 0x51c01a8373179a)) (q (w 0x82c36083410062 0x8e400e836b0032 0x266c02f87268063 0x94c30089591102) (w 0x25ac20f8d73021e 0xd633d813f0032 0xf2c1e483fd0d31 0xe61c78e830502))) (q (q (w 0x230429682c90d05 0x3c408080ff0d4e 0x7dc043853f09d2 0x123422e85df088a) (w 0x190c01c824d0c1a 0x16bc2d886290c8a 0x37d42e680650d5e 0x27c438589bf1076)) (q (w 0x1de44d8842b139e 0x266c68e87730ef6 0xe3c11b80350682 0x25644b588df0c02) (w 0x8e4018813f1102 0xc600e80190cf6 0x266c4ac888108fd 0x644cd86ef071e)))) (q (q (q (w 0x644b5867b027e 0xc400e801911be 0x230428d81b6806b 0x25ac46f899b046e) (w 0xc400c815b0152 0x152c429403b806a 0x237c215851b0c02 0x1914363801912d6)) (q (w 0x17e00c899a80bb 0x2304215851b0229 0x19e440895912d6 0x6402f805d0486) (w 0xec08b80350062 0x10640fe806680df 0x266c00c805d067e 0xd401d811700de))) (q (q (w 0x92018c0190062 0x2d9c1ca80258c3e 0xd5a01ac38f062a 0x2e7c2e5403b823e) (w 0x17632184310aa6 0xc430583f900d9 0x3fc48c40678032 0x45c0ad80a91182)) (q (w 0x1f444fe877d0d8e 0x10ac26584e30f8e 0x143c2a5896b130e 0x37fc070817110b6) (w 0x19ec4cd8067027e 0x31c018860b0032 0x14ca00ec01d069a 0x243a018c01d0032))))) (q (q (q (q (w 0x228c43e8985013a 0x35a46bf821e80cf 0x3baa036c5f30b5a 0x434261406f8c16) (w 0x17c2a5805301f6 0xc400e88a50036 0x1872029c0190cf6 0x237c488834500da)) (q (w 0x261c6ae809d01f6 0x220400d86c1041e 0x14c00c801d114a 0x1bc33d8031027e) (w 0x6c00e8019114a 0x19543598eec8033 0x16b4215823d0c8a 0xe340f6401b81f6))) (q (q (w 0x3c5c48c401d81f6 0x1f443e6877d137e 0x2462018c23d0c8a 0x345435986af1dbe) (w 0x10ac07d823d0062 0x280426140318c8a 0x14e07d855509d6 0x27a411780371251)) (q (w 0x17f4467403786d2 0x1b62e38dc300bf 0x22d400c80151179 0x18ec254406f917e) (w 0xcd417d88b7091e 0xf6414b82c30ade 0x17f407188ad1182 0x6445e806f116a)))) (q (q (q (w 0x21e179848e80f3 0x13841598725116d 0x1b0421588bf1e2a 0x22c44248239116a) (w 0x444428019117a 0x1bc03c88af1182 0x1e6075857680df 0x22fa051c1971d86)) (q (w 0x229c00c88bd0306 0x7da053c8af00de 0x14e416340b9860e 0x22f445a801502e2) (w 0x23041ef806f0032 0x2bf445a40a7814e 0x22ac68e8779137e 0x1bc41888a7014e))) (q (q (w 0x29e00c88bd0c6e 0x1bc4538d5d1109 0x1be45f80a7116a 0x1ba053c6c91095) (w 0x8bc04040bd840a 0x145c61440818632 0x32e2aa81128183 0x644cc83291335)) (q (w 0x266451e896a81a7 0x1dbc71740e38032 0x1b7434188410c4e 0x121c29f82c908b6) (w 0x195c25580e30472 0x10b440984d30626 0xc6411785b50bfe 0x266c00c89990c7e)))))) (q (q (q (q (q (w 0x24fc23c893f03fa 0xe5c04f40e380de 0x26644cd80e3114a 0x27e06989110032) (w 0x2aa069c0191331 0x27e04f80d30726 0xfe400c81091335 0x26641e6896a8157)) (q (w 0x17bc06540e38032 0x266c31f817f02e2 0x38c452822f0cf6 0x14fc0a440d381a6) (w 0x144c24f84e301ce 0x1fec4c389f10996 0x302c21584690bc6 0x266411c81710a72))) (q (q (w 0x9d400c896b127e 0x34c0378205045e 0x25aa071c0ab127e 0xdc3bc870b1822) (w 0x266418c8397045e 0x1bc07d893f0032 0x38c45280ab01a6 0x2664375899a806f)) (q (w 0xde01b80ab8032 0x261c1cb84cb0131 0x143c11c820f114a 0x8dc31b826a8133) (w 0x644cc86c10bde 0x11240688a7681a7 0x2644948bf507a6 0x1bc07f855501a6)))) (q (q (q (w 0x644cd810908f2 0x244404f80ab006e 0x21c018896a806f 0x237c488800d114a) (w 0x42204cc99b006e 0x2664cd80990032 0x147c23c81c700dd 0x10ac452801b01f6)) (q (w 0x25ac30e800d0be2 0x266c00c84b30212 0x256444080991252 0x6e01b88df1222) (w 0x187431b80fb1655 0x237c488801b12d6 0x26601b80190966 0x1acc3558ab706c5))) (q (q (w 0x26604c899a813f 0x25ac055c5ad1689 0x18dc02085ef09c2 0x6425988df1222) (w 0x34611c86c1006e 0x34e2f886370a5d 0x274c4fe86030b55 0x1b1c0a588350852)) (q (w 0x16b42f88637135e 0x1d438840e3887a 0x4260fb816702c2 0x8b41ae80e312d5) (w 0x12cc0638881047e 0x24a43638e2b0032 0x34407381091732 0x8e4020893f0a4a))))) (q (q (q (q (w 0x12cc04c88a5001a 0xdc46f89110032 0x12ca00dc99b0036 0x6c01b801902a6) (w 0xde00c84b28037 0x15c2020ccef0aed 0x82204cc01902fe 0x25ac31b851f0856)) (q (w 0x644cc801b0986 0x3542068c99b01f6 0x9441e489d9144a 0x544cc40e38642) (w 0x42e4b580191336 0x43629489f303bd 0x184c4e586370d1d 0x1e6c62b88131102))) (q (q (w 0x644cc86ed0036 0x1cc1d887f08227 0xee40b382c908b6 0x24a406681510e52) (w 0xc741e084f311be 0x6c20584070642 0xfe411c80191332 0x6bc41740cd83fe)) (q (w 0x1e0406681130796 0x1bb4452801b0f36 0x33603780191332 0x3524080822d0d4d) (w 0xd84761863d1d02 0x22044d589db137a 0x1bb400d834d12b2 0xf52089c0191332)))) (q (q (q (w 0x315c08681d50796 0x1bb4089879b019a 0x266400d89591102 0x33608580d10032) (w 0x2acc086c24300dd 0x1ff4179877d0832 0x384270871307ce 0x644cc801b069a)) (q (w 0x3472089c42b127e 0x18dc08988df0c8e 0x24fc10581710856 0x644cc801b019a) (w 0x25ac06888a50216 0xf2c2ee40cd9336 0x20ec62b855703be 0x17f44b540d18f3a))) (q (q (w 0x33600c8999019a 0x1cc02b8daf0fe1 0xe34452829100ea 0x24fc1c588df0b9e) (w 0x1ce00d80cd0712 0xa3c085cd590ca9 0xde41268073044a 0x4b42e784170782)) (q (w 0x273c2858129021e 0x2c0415987f3130e 0x2c9c4b5842b01c2 0x5c42f784e11e2a) (w 0x256444082390416 0x644cc834d018e 0xe2c46f8389127e 0x6c066838d114a)))))))) (q (q (q (q (q (q (w 0x643a889988037 0x378a00dc99b0036 0x1ba039c07501be 0x144455740cd83fe) (w 0x1abc4f88c1681bf 0x10ac1b386550ef6 0x44e2a58e2081c3 0x237208cc43d037d)) (q (w 0x54467411b94ca 0x243a092c4b311ba 0x3b44597411b8236 0x1c2c3ee857716b2) (w 0x398c43e87790796 0x38e07181831a3a 0x24344a88035132d 0x4a65e288dc806b))) (q (q (w 0x1382095c18902f1 0x1b043cb85ef0952 0x202431b81830fce 0x6411c8725003e) (w 0x2d8200fc01b084a 0x3ec28a84cb002e 0x8c04d8404802f 0x36cc420879b0ede)) (q (w 0xc74376854b1c42 0x912011c22f0c7e 0xfd432f409b9356 0x7ac04b8d4107a2) (w 0x152c3a78791101e 0x3a043d2859f08ce 0x352436e81630c7a 0x102c0d888130c7e)))) (q (q (q (w 0x224404d879b080a 0x4b618e86ed108a 0x18fc059823d0581 0xc7404d879b0816) (w 0x2244422876f0dda 0xba2059c12d1082 0x27c27482bf0902 0x15dc2aa80ff05de)) (q (w 0x204c31f80b303d6 0x1e6c202840b0362 0x1dbc18e86ed0136 0x1f143a6883b0f96) (w 0x22444228ec30df2 0x4b4420877d0476 0x3ccc257868a813f 0x30942bb82ef05ea))) (q (q (w 0x1be438f809f03c2 0x1df43b7823b1d86 0x102c0d8812d1082 0x26c3cd8813080a) (w 0xc743768891108a 0x6c39d88a30c7e 0x2ce00c88a0813f 0x10ac42c409f813e)) (q (w 0x171a096c5ad0be6 0x169a099c5af0c66 0x1b6a09ac4310866 0x210209bc5530c86) (w 0xf0c4d781ad0cda 0x23c49e4139869a 0x4ae095806e811f 0x1caa09dc0191cd1))))) (q (q (q (q (w 0x50606386c7069e 0x20a0a1c1a900dd 0x9ec15e41478e3a 0xa841ac8c7b0436) (w 0xa20a4c2330b62 0x2b42014c3210bfe 0xb5400d414f81e6 0x56667886d682a7)) (q (w 0x31c363834f18d1 0x4e61c4813882b7 0x1ba0b0c1bb07b5 0x1524184415182a2) (w 0x14c436585810b3e 0x2152002c009000a 0x12e025804d0ea6 0x18fc36e8a411e65))) (q (q (w 0x1d8c15589550a96 0x309420581e90e3a 0x1194230800918ae 0x2544378831d1a42) (w 0x76a004c34d0032 0xf0c004404d9356 0x1bc4026879b133a 0x3e2004c01912a2)) (q (w 0x1d9c3b589fd1362 0x186c30c86171e66 0x17dc2c6862f0d16 0x3e61a680c70a92) (w 0x8ec7618e1f06c1 0xaec32085e882c7 0x195c6ef4179857a 0x72400286e9017e)))) (q (q (q (w 0x356c276851113fa 0x8641d787530246 0x5e414e82170546 0x4400080070456) (w 0x1fac3ea8801018e 0xc7469083c10036 0xf2c2bb8733069a 0x118c15540018792)) (q (w 0x1d8c54181790bd2 0x186c34540058af6 0x133406c862f1e66 0xbc27584e90b1e) (w 0x2a0c002810100fe 0x15ec38e80f90ec6 0xc74690840b0b0e 0x1de43b6877b13e2))) (q (q (w 0xf2c612857702c6 0x411e834d0792 0x15ec38e80f9022e 0x1dcc4098d210b0e) (w 0x1de43b6877b13e2 0x58c4d8883b004a 0xd341e58c250aee 0xc74004840b0792)) (q (w 0x26c441d80348003 0x6400084b30ce2 0x3702000c0191b82 0x2da425940058032) (w 0x1600c8005133a 0x58c2598c250aed 0xf2c00089ab0ce2 0xd3400283c30792)))))) (q (q (q (w 0x1e6a000c0190012 0x110a000c001009a 0x58400d400589de 0x2542004c057000f) (w 0xb5c00d40258032 0xd600c8878805f 0x19c2026c01912cd 0x10203fc00111d2)) (q (w 0x2fe612804198ae 0x9fc0ec804904dd 0x10140018d6d16ce 0x26c090879b0eb6) (w 0x6c00c841d045e 0xe4c062854b0726 0x31c41b80008007 0x243a000c389069a))) (q (q (w 0x8e011887d00fe 0x26c4386841b01a1 0x155407f86ed0a52 0x1fe00c80708093) (w 0x5fa04dc0c902bd 0x1c473e40c58032 0x34638b801a8193 0x652042c0b10109)) (q (w 0xe5c0a740d98d76 0x48674384b281f3 0xe120a7c51306ed 0x17fc269415f899a) (w 0x24e2fe809282c3 0x1dc6bb0075 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,11437801034162779906093),(1,27916384369426829452527916192570351622),(2,1468229559991722007),(3,103366643802156),(4,846779544887230508),(5,14942159955973048942596),(6,106115154387097),(8,532505),(9,128657491853445),(10,68727060832329),(11,4612172457770517725209),(12,241),(13,254),(14,26296498025602235836342278),(15,48967141055677158451314753),(17,55010294193511187549102121),(18,917571),(19,29924234791689253646573574),(20,34154589667097418238599196),(22,10478187500625012670484),(23,14967070816),(24,68724376051737),(25,563009332955086877),(26,917511),(27,917544),(28,284378078454004205857713878808332016630350614450274310),(29,93694961046367352297766943),(30,100616656592982),(31,508963386701488148),(32,65803276479373310033696691318098624518),(33,7969754632302258954336),(34,32040076422541273087885342),(35,1387139475246915609),(36,37783101119882585864118278),(37,170436516577287),(38,917576),(39,10201137217),(40,3969995448134918446751351018937627358022123524),(41,4612082372581683077145),(42,37782916828102025445449764),(43,11678236816),(45,732894659248524229666949767173),(46,1711563579859771428),(47,92366560895016),(49,61151911447828160451754000649919266862),(50,89464347903048401199374353),(51,963870386016976969),(52,54503702640835042062978554688285376516),(53,9740205143287027277828),(54,13134838447348254523428),(55,1277980),(56,16107511920),(57,65289890285401574774874257),(59,999917878492004448),(60,19948973290745842756616198),(63,1384560),(64,11068555393317841739805),(66,1207009233309114377),(67,869297543761887276),(68,79724056453164),(69,86321394720812),(70,1049460773465284777),(71,12886147196),(72,869297544702009446),(73,13577366650332568428592),(76,68725986754585),(77,16107839629),(78,391853303446839302),(79,864774695701291032),(81,6247145585657011012569289925459974),(82,450660953796425137817949503518),(83,15237542088469494849586),(84,106115422691372),(85,3984965150913197580308),(86,131403519107230),(87,34155954847772008421916745),(89,10201464856),(91,3122235010845991046696866956687952678718963718),(92,1076465325107781728),(94,106113677393948),(95,8032626523360999759972740639416326),(96,99136086636484344456749124),(97,4612127424522687619131),(98,8658067553),(99,119),(100,16107044901),(101,563009334028828701),(102,88520954478620),(104,118210050842777),(105,4722929494952386002964),(106,732891937394493123879929847825),(107,508960089106292781),(108,12617996333166656675859),(109,1603338648190296100),(110,562193327265861663952377045139369488449555),(111,12618104424505985916950),(112,3837319124234325491732),(113,1427401518614660641967050977162608234939416580),(114,508960089106292765),(116,85837127659278206108901395),(117,1787965338432978950),(118,70124191575281692797288601),(119,1531274456746663955),(123,37178453918294713073025092),(124,1387133426993438745),(126,8782600305185820018015303624794118),(131,1387210951086800952),(132,65288746551240207293907040),(133,4381396661447762716336430808186916),(134,106115556016156),(137,1711436585461710945),(138,37782178796195197095223302),(139,1523770),(140,8376927351593282970459234548105238),(141,6715371515744644554800),(144,16107044889),(145,51513223638715148482154902050486550546),(146,131952670416936),(148,732911282716629872596381704200),(149,1053963817161850908),(150,3984960639066763239494),(151,316946806270213590854920413220),(152,4381436280365350460380188533923860),(153,1603340298195673124),(154,68623870028553816568803559975227113478),(155,208915598884941),(156,174245343343134341881541254771044727848966),(157,860201),(159,12885819456),(160,1896084169177055291),(161,8117414157133011845148),(163,14499483130901624365060),(164,1022646077916202674487325696035),(165,4612194981814693535803),(166,105565801365549),(167,486445390443913238),(168,103916398542876),(169,14967038048),(170,8560081976654650449964),(171,508963386433052713),(172,316950433490457345657250922546),(173,227057540292667),(175,1531277205727543364),(176,13577380161132322725929),(181,85837127659277656353087508),(182,2150123604822501335320604474130436),(184,15570509920),(185,117653717565465),(186,186923486994461),(187,972895729294188692),(193,68727060570153),(194,981888085410471980),(195,1080948030725160989),(199,85838345315523856779345932),(200,576529478759940141),(203,169329153204260),(218,309514027251028544266684522521),(220,1396168115045720095),(224,105015911309436),(226,65893578467996486855745682),(228,122609909063777),(229,124826203092707527279206455),(231,594283460402916228907131527265),(233,1531274456679522324),(237,169329153204269),(241,5645172117547057225764),(249,10920981429183293235238),(252,106114550341728),(261,106113677860960),(262,106113677795424),(263,14564384864),(264,1603350194404270085),(265,8855437042469060083808),(280,3991987215448883082574797200850706318120501252),(282,34155733365228339298959389),(284,14563876960),(285,169328549142533),(288,1076488416798367846),(293,4722929494951312564244),(295,163424709428498568361369796612),(298,100066832859161),(302,9924807708507631837218),(304,92919941062758),(306,96218610196582),(307,108205613125040442998374504),(309,4612172464367922872340),(310,819750800968704162),(313,819750800901554279),(316,107605466460562917945614372),(318,4722929492203674206244),(322,4612194978516493901849),(324,195719982555172),(338,3345258796717459895782673628447339088464445444),(340,2150098839976533167854894152990724),(343,102815814148140),(344,4169356013961134506013),(356,121509793472608),(358,4169401049956334379016),(360,8560050449808729817132),(365,8707655929794820931628),(366,131955892224103),(368,8707709976288884260908),(369,103916332351533),(370,131957435752551),(376,539060440919026155796043308789213509582854),(377,106114751733804),(379,106114751782956),(382,7010609527556194762855),(384,819723306264944699),(385,8560081976653509591085),(390,93696104703966974746730515),(392,2292174755704602402217194485432326),(395,1058450378654703660),(403,158471136067117589551607054342),(404,68727060373533),(405,97318121750572),(407,869298094457880720),(408,1783494180170465346),(411,8154384221869138329644),(412,63144577098891861835603147674970275844),(413,106114751643692),(414,995384587889705057),(417,100065759690809),(421,140202699120736),(431,462801633251032092418657395631086737866756),(434,1603340847951675437),(460,107606942294684201046843412),(465,92369177813032),(466,8376927351290867061626189736648754),(469,869298640253304876),(477,1387139474575826969),(479,12544222869869724057668),(482,114912723607648),(487,93696104717478324525588505),(498,11400664367031531667492),(499,508963386500202541),(506,508963387104223277),(513,10920940896786848227336),(516,279803768724218858952743911441),(519,119311441272928),(527,1630311),(529,131403116503085),(535,6752269528935523483692),(539,4722929494951648223305),(543,841829150948904340824411774982),(544,179227241021511),(546,1753287),(547,130857454583910),(548,106115557187628),(552,122610110439520),(555,4340913555048982131126227812106385),(557,121510732996704),(567,869298094457749548),(571,12483739699),(575,316950432567917456895978577926),(577,50583440916499),(579,990910679237263456),(583,869297544231649324),(584,117657945423937),(586,130855172620390),(588,4353823445351038877703),(589,999920078052130912),(590,999920077515260000),(591,4169356013961134506004),(592,1004422578033639521),(594,100067035111527),(598,196266584023060),(601,16107044904),(604,508946894027161645),(605,195720653643821),(607,121510666272865),(610,169329153237033),(612,93398375051785776669622308),(616,1878058225124057093),(624,15637749862),(627,8052433563082687043745164797558790),(634,7084238822330750910504),(640,131407277514854),(643,128101426372633),(657,38690238400112708492386340),(658,92919001038944),(660,169329153204253),(661,2693517401176188198920),(666,1932112965927657498),(668,131957033074791),(670,122060556427291),(679,38690238422625758222893097),(688,140203773485158),(699,1783450743219552262),(700,1783483732595408962),(701,1765436344710070278),(705,4612172457768638677012),(715,1769972933713297474),(719,1806001730732261442),(720,1751958535203815490),(722,118790096367881736153481252),(733,140203772993638),(734,316950432863150942564624302130),(735,3991994022591602976792940465919756256688799778),(737,131407277252710),(743,106114751733918),(746,169328750559277),(747,100066832883737),(753,1049456922959487078),(754,1044943977483411558),(770,108863933456486),(782,12282306662),(798,1711438235534499917),(804,14020088508101597437981),(808,3652860692343604428804),(812,2804112281281264459785),(818,128099950329896),(823,7220795337631801182715327836897284),(824,169328482033705),(825,104465886945382),(826,11068532868722635128873),(830,4169428079253632786452),(832,99139628415845147576139784),(843,1603343594650181673),(849,1053962173263577112),(851,262470491963644302907209203716),(870,1783487582161289282),(889,14351864145614343290884),(891,14499438098204019703812),(893,9924645567924050903044),(894,14794586003383372529668),(898,96718788372538105564430367),(899,869299193029853342),(901,3481897),(903,3547417),(926,3514649),(930,15385071003414301442116),(932,3547421),(942,4501446951832549523492),(944,3547433),(951,3547437),(958,3547445),(962,34156139126037918580375564),(964,3547447),(965,3383611),(971,89070240825416),(977,3547457),(978,1711438235534458909),(979,3252551),(984,3514697),(996,127554490146918),(997,3449173),(1001,3383639),(1006,3481969),(1011,756693807639068712),(1019,3449189),(1039,89070240825468),(1042,4722929492200654143508),(1043,62870636617056572025176197),(1047,1396149973103861782),(1051,11437512781245968695303),(1052,1080956277935153192),(1065,37783433354957087375556676),(1069,15571017881),(1097,1787965339372404740),(1100,15532667476200869404729),(1177,105565331324985),(1212,128657491853436),(1231,169328549183533),(1237,3416373),(1239,1711438235534458939),(1240,3449141),(1244,3416405),(1246,169328549224468),(1247,3481957),(1252,93696104717478324525719593),(1255,3383607),(1257,3383655),(1267,119307279974472),(1272,3514709),(1275,3246996292278258311188),(1278,15237560108916392214578),(1284,316950433490434828759296966704),(1286,316950432973853925004884025369),(1296,4103511359879034376757658085426249045511487494),(1304,1711436586065690653),(1308,3416421),(1317,486445390443913254),(1326,316950433490412276672071237644),(1336,187470088273940),(1337,396361850943848453),(1362,196266584064036),(1363,1540348728224448519),(1364,553999933335076900),(1367,12618104422856315822102),(1369,169328549224477),(1373,111225344855152483302383633),(1376,169328750559268),(1383,169328549068825),(1395,1387199398697910292),(1400,391853303514193940),(1403,1531277204519100436),(1404,186923486879773),(1406,1603343596999221284),(1408,195720318345289),(1422,195720653889581),(1425,316950433490434827659516706864),(1428,1896074823731003460),(1440,2292167329273735326001680028868676),(1442,3984965148164418510868),(1447,4722929499899786092564),(1468,103367511445551387431854150),(1469,169328750395412),(1474,4169428079253632819225),(1483,117659959255191),(1489,108205871442480931344859239),(1490,4612172464367923036196),(1494,104465886994601),(1496,999917878961709203),(1513,92369177583640),(1517,32644576212316588014338068),(1526,13135468948547038543908),(1530,106115422937254),(1543,186923151458323),(1549,4722929486155219402781),(1554,11806425167262682382353),(1573,10330573028832560971783),(1577,12281241623),(1579,96718788444595699401023535),(1580,38689795687284131500785737),(1582,1603343596932366372),(1589,169328750559257),(1590,96718788228419618752290857),(1597,1603340847951454243),(1609,576529477887787076),(1621,1603340298195673129),(1623,1715922041469288516),(1628,4169401060404647591944),(1629,316950433490412303611649531924),(1636,37783433354948290946506777),(1637,4722929499900859719716),(1638,38690238463182896699383849),(1649,169328549183493),(1650,8634058123376297779257),(1653,48383075483667),(1661,107606942200097062389055508),(1667,32644834493765666227241028),(1673,869298093518225553),(1678,20669980713),(1688,12618104422856315822150),(1689,14315015690164528848900),(1696,111225898279995991998603281),(1700,1711438235534499947),(1704,10920981429183494561830),(1705,4722929475159163674665),(1710,4899282969),(1711,4612194955974827909128),(1718,96718788372538105362980881),(1735,1603340847951675433),(1738,15237560108916727758898),(1739,108203214755541699262816303),(1746,107606942240636057716105236),(1752,11806492730053186011177),(1760,131950053171265),(1764,105564391145529),(1765,14905446625006743543842),(1766,105565330546729),(1767,105565331456057),(1768,105564391800889),(1783,963870381587243033),(1786,3837364157482826915876),(1790,1603350194404778020),(1794,195720318050340),(1795,13171524772660922433586),(1808,14020088508102336061532),(1821,8321835033),(1824,4612172457768638513172),(1830,37783433336936091527749677),(1832,169328750469140),(1834,563003283695050772),(1841,4722659250933976137769),(1851,10201563177),(1856,208915800236123),(1861,105557411569689),(1862,11275304985),(1864,1391680462162591780),(1873,14362026009),(1877,195720318353475),(1880,186922815791124),(1881,186926976655433),(1889,20669988883),(1890,6494015113553259995281),(1898,824241753258901528),(1901,13208400238713586335751),(1930,15637995689),(1933,169328549068829),(1942,12618577314011329257494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2185296 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xf9a023c38d008d 0xd3c2a74163869e 0x5fe28a8cc882f3 0x2ba032c39300c9) (w 0x6410940af8a26 0x46635b81188327 0x4ba0cac6b70749 0x4400e412f8be2)) (q (w 0x6662f981e2803b 0x2da07ec38901f9 0x1abc11840b79896 0x67e1f4801a8337) (w 0x6a0d2c6df0035 0xf6400d41a987be 0x6b62dd801a8357 0x6a0d7c3f10035))) (q (q (w 0xf8400d41b187de 0x6ee1f1801a836f 0x6a0dec3ed0035 0x158400d41bf87d6) (w 0x7561a5801a838f 0x6a0ebc6e70035 0x1b9400d41d98dc6 0x6e370801a83bf)) (q (w 0x1ba0bec17d00dd 0x604037417b82f6 0x40e081806e8303 0x1ba0f0c3b300dd) (w 0x7ec03741e383fa 0x79e100806e83cb 0x1ba0cec19d00dd 0x22c0374105820a)))) (q (q (q (w 0x7a60f8806e8117 0x1ba0f5c1ef00dd 0xb2403741ed88b6 0x68e0d1806e83df) (w 0x1ba0d3c1a700dd 0x624171406f8342 0xe621080388313 0x14120d0c1af03bd)) (q (w 0x77a0d7c20f02a6 0x1b020f8c38109fe 0x2361078153011a 0x2340fbc0151279) (w 0x18120fdc92f027e 0x7ec49a84450cfa 0x7ee497813f01f6 0x18140a78c531495))) (q (q (w 0x13b4222893d0c6e 0x23ec0fd888f09ea 0x7ee4978275027e 0x47c12b84b500f1) (w 0x53c525812d023a 0x1e62898199087a 0x24f400a86370a4a 0x217449a809d111e)) (q (w 0x7ec497813f1256 0xcac13280ec823f 0x3b6112823d05a2 0x24f400a820f0d81) (w 0x47c497813f09c2 0x7ec20f81ae83f7 0x24bc09f81f7023e 0x7de78a81ae823f))))) (q (q (q (q (w 0x7ee08f8e8b1191 0x6c24a81530889 0x2a9457e41fd838e 0x24f431b8237125e) (w 0x7fe47d8dcd069a 0x59c24380590d01 0x3ac427180e70a7e 0x178c49a84cb0a26)) (q (w 0x1fec3d889f103fe 0x1b04497842b15fa 0x8dc06580cd0472 0x4fc2ff893d0c6e) (w 0x7ec447811f1192 0x8e400c82dc83ff 0x47c0ff81fb111e 0x4fc00a892e823f))) (q (q (w 0x1a9a08fc93d023e 0xda41b0810106a2 0x7ee26583be827f 0xf040ffc65703b1) (w 0x75e0cf81d68403 0xeb2101c1c90751 0x54415781850302 0x75c17283a6830b)) (q (w 0x67c0ec4205833e 0x152104c657040f 0x67c1364055846e 0x2a946c741bf837e) (w 0x29c457b4213846e 0x77a10ac23d01fe 0x6dc02b42178352 0x10ac08a41b78376)))) (q (q (q (w 0x86611e8ba4822b 0x76200dc1530035 0x1fdc5f6421b8362 0x210441d877d043b) (w 0x8764d8821c843f 0xd344938091121d 0x6a420b4091869e 0x122441382e08443)) (q (w 0x249a044c0890926 0x6a40ec42238602 0x5440bd83a8844f 0xdfa0dec1bd02f7) (w 0x67c1c041b18362 0x8ae1068d128453 0x104420982f703f1 0x79c19d832e845f))) (q (q (w 0x85a118c46f03d2 0x6ac0ef4243805e 0x91e32b8226848b 0x7e2124c1ab03b1) (w 0x75419d4253835a 0x95e0d581df082a 0x414081842f003d 0x15c11c810900ea)) (q (w 0x104c0dd833a803f 0x43412cc1e30832 0x224157833c84b7 0x6040be84bf066e) (w 0x1be045814300de 0xea2044c10d0461 0x67c18b423182a2 0x15c0a8800684bf)))))) (q (q (q (q (q (w 0x12820f2c1e503d6 0x5440cf820502f6 0x6ac0f0841282f7 0x7540ef41eb817a) (w 0x2f40d484170b9e 0x43c126811884cb 0x4660cf822906fe 0x89c1bf85390b85)) (q (w 0x9a611c86c10352 0x1124124825304ad 0x9160a9824484a7 0x14e400d8501035d) (w 0x85a0d7c01902e2 0x2eb40fc426d82a6 0xcc40ac41f98352 0x324c2a9865101d6))) (q (q (w 0x132c289843719d6 0x8fc2158637018e 0x31640fe801284df 0x6fc0f681ef0956) (w 0x126c03b86570fce 0x54c00d8bb103be 0x9f40c2826f11aa 0x233c09c85fd118e)) (q (w 0x60c31b88cb109a 0x4e1a680cd027a 0x126c01d81531305 0x165c29f82510af6) (w 0x19474086d90072 0x273c385883b0c62 0x26c41f28aa91bea 0x354c21587730ef2)))) (q (q (q (w 0x3244b38d1d0276 0x4c4a888790966 0x34c2009c34d019a 0x1143d384dd0882) (w 0x1b1436183310dba 0x1f4c4fe883b0076 0x17c421885b7139e 0x9f429187731362)) (q (w 0x18dc1a680c7032e 0x8046a040458996 0x15dc192840b080a 0x1e8c3ee803b18ae) (w 0x20d4420883d139e 0x3b0c075833900ef 0x8fc1168637069a 0x3c408e80dc837f))) (q (q (w 0x35242cf86a70e86 0x20ec01d8e810c7a 0x6fc3b989b1139e 0x132c022822d047e) (w 0x8e4009403b869a 0x20bc0d985348027 0x19bc12783cb0372 0xe4274810101e2)) (q (w 0x363c6fa86d30d5e 0x259c09d842b00ca 0x1dcc4e7887912a2 0x174385877b13e2) (w 0x20ec0648779137e 0x1bb42598d1d1362 0x2432009c0130073 0x4e00988c50306))))) (q (q (q (q (w 0x9f4125835d04dd 0x232c42688cf11aa 0x27f2022c1830c6e 0x4043b988930ca2) (w 0x27dc5548579027e 0x10ac3188ceb1926 0x9f426585131aa6 0x12cc064898312ce)) (q (w 0x31c022895110f2 0x67c1208206808b 0x1e2c154839c80bb 0x16bc2d883fd061e) (w 0x13143ae852b0ee6 0x16402e8117069e 0x2aa4073810102ce 0x144c2158ceb13ee))) (q (q (w 0x3244c189670996 0x1bb44a888790966 0x17bc29c85e3008a 0x6406680130d82) (w 0x12ca009c11f0472 0x45a022c13b00be 0x1b041a7853900ba 0xe4486842b0426)) (q (w 0x259c25986450472 0x4c02281910dda 0x243a009c019023e 0x22c0a1812b04be) (w 0x45c00381bd00ae 0xda468e8ac101ce 0x3acc4c24039846e 0x126c04d81530286)))) (q (q (q (w 0x7f40958239090e 0x26fc1408289049a 0x1dec3bc89f10e16 0xc842ff82370072) (w 0xe6066899712d2 0x12541e281ad00ad 0x54c017844512f2 0x4ac243849b03aa)) (q (w 0xa04144824d03fa 0x8e43bc870b137e 0x25a401c8151020e 0xc842ff8237019a) (w 0x4c00c811f132e 0x372a017c01311ba 0x8ec0f9800b05da 0x1d841a883530cea))) (q (q (w 0x1ff4109876b0efa 0x18ec25d842b043a 0x265c4b4860f0052 0x8cc095887d12aa) (w 0xe841bf890e8017 0x45c12681430346 0xda456081f301ce 0x8cc3be876103b6)) (q (w 0x1ff425d89688053 0x1dac160807b0052 0xc54119863b043a 0x2e066800b132e) (w 0x2c014c5ff132d 0x47c0098019005e 0x2ca005c01311ba 0x4e45180110306))))))) (q (q (q (q (q (q (w 0xbe005811f0022 0x2c01783a31191 0xbe1c9811e8017 0x10dc6e440398016) (w 0x37446e7817711aa 0x17646480370dda 0x45c2d6819b0281 0x97c332822d047e)) (q (w 0x6741cc8da504d6 0x1f2c3fb805d01ce 0x339441a883b13a6 0x14fc0f681ef0dba) (w 0x2374376884d1196 0x1b042f780371b9e 0x17e4648dd10472 0x14e402b81ad0435))) (q (q (w 0x92c4674065819e 0x2354032816701ce 0x121c24d81d502a6 0x1bb411c86c10032) (w 0x172032c03711ba 0x17c11e826b01ce 0x20e42f780650a7e 0x33411c88dd0d82)) (q (w 0x232400c8dcf1ba2 0x77a005c00b0072 0x54c00d849b0172 0x25c05d80628037) (w 0xe638a880b00d6 0x191421580f71c99 0x27c4758804c80bb 0x3fc4c18f1b0ef6)))) (q (q (q (w 0x17e00c82370306 0x2614031ceb112d1 0x3c6c3bd89f101fe 0x3c6a032c00b046e) (w 0x17c032406b846e 0x33ea02fc11f0016 0x26fc09d804d0856 0x1ac3bd877913e2)) (q (w 0x155411b818301fe 0x13a429f801a80cb 0x103c21585c90d5e 0x8dc3bd89f101fe) (w 0x25a40358779137e 0x19400580190052 0xe4c08f800b00be 0x144c02e401b823e))) (q (q (w 0x6c00940298996 0x2e8a009c11f0022 0x504463819f0412 0x16b4116823f0336) (w 0x17bc33280cb1b4a 0x1fdc46283990d82 0x20ec4e980fd0f96 0x1bb43d288351082)) (q (w 0x213446588390aaa 0x8e406380370032 0x237407f8011110e 0x2e00988c90016) (w 0x17141ad86cf1c0d 0x132c0638b451a0e 0x98c0d840138856 0x176126830c8037))))) (q (q (q (q (w 0x17e0a7836d1495 0x15a032c23d0561 0x1c19582731d8a 0x5440c281bd09c2) (w 0x9f408b86c1044a 0x21b41c481390472 0x1bb431b8907128a 0x72c1c4803a80d7)) (q (w 0x20d443289011282 0x18dc06386dd086e 0x10a045c4cb0dda 0x1c0d38057172e) (w 0x562003c0cd02a2 0x1c08b84770d8e 0x126c24381d50136 0x13842d6808b0a7e))) (q (q (w 0x1ac26582390d82 0x31c00886370dda 0x1a2003c071019a 0x1a9c38a81950f56) (w 0x8b431586390dee 0x16b403c8ceb14e6 0x10ac289843d0332 0x8e4360896909c2)) (q (w 0x243c2658389069a 0x1c43e8955130a 0x1e038801104ea 0x1fdc2948b011201) (w 0x1b74420883b0efa 0x1a62aa86370dda 0x243c4b4838915e1 0x1c07f8069130a)))) (q (q (q (w 0x1fc0b885ef09c2 0x6f400440078032 0x7540d0400982a2 0x274c0ff826680d3) (w 0x1e9441a829106f6 0x18dc0698225003e 0x31c30e807f0dda 0x42407381710bde)) (q (w 0x15c02180750656 0x7e11c801b00d2 0x1d400f813112d1 0x39c034832b00ae) (w 0x8e430e801b0212 0x9f2003c007007a 0x12401d85fd04de 0x1bb4499834d0272))) (q (q (w 0x224445180b30c6e 0x1244008888b108a 0x1fcc08c8116803f 0x10ac2898b010296) (w 0x18dc027861d0bfa 0x7c00888a30166 0x5c2003c0070922 0x234003401f83ee)) (q (w 0x2402003c11f0016 0x13841fa89070332 0x47c005823d02e2 0x10e65786da8077) (w 0xee005803b00fd 0x39c4b486ed01a5 0x6c11e81090332 0xf403f82390c3a)))))) (q (q (q (q (q (w 0xee08f800b0076 0x1c01d801f0015 0x47c0088007013e 0x2e2b280d8800f) (w 0x225200fc25b000d 0x17fc31b82130856 0x221c45180b30716 0x222a00fc34d003e)) (q (w 0x1c00f825b0112 0x3ec24c801c803f 0x444353403b818e 0x31ec62e84dd016e) (w 0x84c4e483cf0422 0x1cf44df82370bfe 0x21b42a28553139e 0x1dec3bc88d5128a))) (q (q (w 0x31ac01d85830ee6 0x18dc1a680c701f6 0x95c08b85d707f2 0x1c05e810d06d6) (w 0x14fc107849a8077 0xec0a980fb0b06 0x95c08b85d70c6e 0x1c05e810d06d6)) (q (w 0x7c00c8e8d0242 0xec04482548077 0x84a00fc007003e 0x221c44a838b0856) (w 0x2c328403b869a 0x72c24d886512c2 0x10cc26b84dd0fa6 0x14fc2a285530856)))) (q (q (q (w 0x19c402a82130ee6 0x19141a680c70716 0x154c32880128017 0x12e408080f10a8a) (w 0x127c28980291996 0x213425988d50cca 0x191400c823d0016 0x5c408b85390d8e)) (q (w 0xec11c81af03d6 0x6400380bd008a 0x12e44b4400b8c8a 0x265c1c581eb022e) (w 0x7c003800b11ba 0x34cc3c2400b8032 0x10cc46785a101aa 0x1c2c07d80310a8a))) (q (q (w 0x86406d813306ca 0x267c3bc89bf0c8a 0x38140228121047a 0x8f44cf8779137e) (w 0xd3400f80138c8a 0x3a34005838d0032 0x25421f400b8016 0x137c2a282a513fa)) (q (w 0x4dc36d810109b2 0x1dbc4f8883b1ca2 0x1fec3fb815b0efa 0x10ac34b87f30ffa) (w 0xc64322823d018e 0x2402014c6c7069e 0x45c014889504d2 0xa600c800703d6))))) (q (q (q (q (w 0x1c05982691219 0x9a4487403b8032 0x12600c80071146 0x1c44382691189) (w 0xec02480290032 0x1b2005c00b003e 0x8f409080130d62 0x2b3c3bc89bf0c8a)) (q (w 0x25a41cb8019047a 0x4e005801f1aba 0x4c46e8031119d 0x2ca005c01f0016) (w 0xfe4009c329030e 0xa600c8007003f 0x15ec18880611abd 0x45c2cb89c9079e))) (q (q (w 0x317406d82530a8e 0x18dc6fe8ba51d56 0x26fc11b80c70bfe 0x1dcc4e7804b0ef2) (w 0x4841c5836b1a3a 0xa600c80070052 0x3694332819b1b29 0x274c3e587f70732)) (q (w 0x8b411f88351076 0x17bc3638e411462 0x31c0548171022e 0x3fc2aa80190966) (w 0x235412281168077 0x221c1c680170b06 0x20e42aa80ff0076 0xd3401488cb109a)))) (q (q (q (w 0x7a00bc019000e 0x74c4c1401f8032 0xca4486826d0aaa 0x3cc1b4877b13e2) (w 0x6411b801f072e 0xec0bf8bd2803f 0x45c1a786c71c82 0x9b411788d50892)) (q (w 0x20e42aa80ff0352 0x7c465884d118a 0x5e00c8007002e 0x25a40d78af11309) (w 0x228c00fc8dd0716 0x237471d800b01fe 0x1dec4f880628053 0x8bc4c283ab16f6))) (q (q (w 0xa448781a904da 0x5c46e823701fe 0x32a00bc00b000e 0x191411e8019008a) (w 0x622014c00b002e 0xdfc0938423038a 0xe0412182270826 0x82c00f890f0352)) (q (w 0x237473b80ff000e 0x2e00580170052 0x5e05e810d0829 0x2514436803b04b5) (w 0x1c1a00fc2751136 0x2252014c89b0416 0x83428780730a26 0x12611c80728077)))))))) (q (q (q (q (q (q (q (w 0x224442281151129 0x7c086803b0092 0x54c0db820d0456 0x45c00c80710c6e) (w 0x7542e7848f08ee 0x3fc0558894803f 0x114436085ef09c2 0x5c01487070416)) (q (w 0x7542e78153003e 0x1c00c80710c6e 0x6a40fc8706802f 0x1cc01d889a803f) (w 0x12201dc20d0a1e 0x12e444a4055841a 0x5c02a80b300af 0x7c0db81ab022e))) (q (q (w 0x1c005815303aa 0x17c270844680c3 0x226c4458895088a 0x6dc0d2806100aa) (w 0x7c00b864502a6 0x186005800703aa 0x2f405980651129 0x18401487070416)) (q (w 0x2c003801f002e 0x3a8a00bc15303aa 0x43200fc01702a6 0x8ac4b0842b00a6) (w 0x5fc0864029920e 0x1fc31b822b00a7 0x6ac08b86c7036e 0x2c00f802900c3)))) (q (q (q (w 0x1c0db801702a6 0x1fc25c8960803f 0x12e4480406382a6 0x45c1e0807f036a) (w 0x2c03180698356 0x6ac08b801f002e 0xc44804063800e 0x7c031806b871a)) (q (w 0x15542c1401f802e 0x12b458e40638c6e 0x3cc0318117010e 0x2f422886c109c2) (w 0x1c0ea807f0e0e 0x18e00f80170016 0x3cc1c68b451201 0x17bc27085ad1bde))) (q (q (w 0x114403f86c10c6e 0x7c0318417017a 0x1c0ea85cf02a6 0x88200bc0170016) (w 0x7542e7801703f2 0x15a00bc00b000e 0x4340b184e102e2 0x2bc4445401f80fe)) (q (w 0x12407f889b112a 0x8ac106808d003e 0x7e0d58117036e 0x434034803112c1) (w 0x7c0db822b011a 0x1840b980288063 0x62400f81b7011a 0x6ac0db822b0062))))) (q (q (q (q (w 0xe7c29e86a2803f 0x12743c781c7078a 0x10c29f8899088e 0x17c215835509c2) (w 0x226c44a888b0996 0x111403f86370076 0x23402a86c7041a 0x37bc03580528053)) (q (w 0xa4046807f0c6e 0x45c11586c7003e 0x77c1e081ab036e 0x2c0038017042e) (w 0x15404e88a2802f 0x21f40d481b7121e 0x7e046898512d2 0xbcc20b820b00cd))) (q (q (w 0x74451402992d2 0x45c05081d50326 0x21f405e81eb0e0e 0xa4032808d130a) (w 0x26144b4807f121e 0x228a00ec01f011a 0x994006861d170a 0x2344b48985003a)) (q (w 0x1c005801700fe 0xc84731890e800f 0x646e081250306 0x5e23f804c8017) (w 0x12cc0128035132e 0x2e00c8dc10016 0x761e082310445 0x1dc24185bd09cd)))) (q (q (q (w 0x44c1a685110996 0x232c42688c511aa 0x7e0c1854b0c6e 0xf040ef81c9003a) (w 0x88c1e380a48053 0x8d40144031822e 0x243c0118321069a 0x646e0801f11ba)) (q (w 0xd340018230803f 0x265c4c1890d1836 0x7c2598025006a 0x77c00c8dc10392) (w 0x1c00583c10062 0x846b680e28007 0x5f44d8881f0f3a 0xc84487801d032e))) (q (q (w 0x760c28183046e 0x1e8c3be8c250145 0x44c1e483cb1082 0x213446e8839118a) (w 0x8d400e401f9196 0xc84487834d0046 0x646e0801f0306 0xf040ec86570062)) (q (w 0x373c003811f0016 0x149c26486c08017 0x3240018d1d0a96 0xdc0598997121a) (w 0x373c0038019023e 0x9400b40038016 0x2e0c186ef006a 0x224c00bc5670d99)))))) (q (q (q (q (q (w 0x1344557836117da 0x1d6c3e989ab1472 0x9342888d510eb2 0x8a41bf8985021e) (w 0x8dc06381c101a2 0x265c2ff895510fa 0x159c06f401d8032 0xdf42d2810f1daa)) (q (w 0x1c1412683c10af6 0xa046d88c2518da 0x1f4c38589bf0f3a 0x41c3b987791362) (w 0x17fc190801d022e 0x255400c8dc1132e 0x8dc005808f10fa 0xc08f8007018e))) (q (q (w 0x2e00c81248007 0xbc001801d800e 0xea2001c0070016 0x4408f400b8302) (w 0x644cb40038006 0x2e0cf800a803f 0x12c07580411201 0x3440bd86728043)) (q (w 0x84005c19f0016 0x3b0c02781510cf6 0x273c00a86ef04fa 0x21043be87a3106a) (w 0x2aec41d87f71d56 0x18dc089883d0fba 0x54400589008043 0x841c4804f0017)))) (q (q (q (w 0xbc2010c0150cf6 0x3b0c432870501d6 0x1e8c00a86ef04fa 0x1fdc75588410efa) (w 0x20f43ee8abb1076 0x2402011c6370226 0x10ec2f24025802a 0x4d42d68b7909c2)) (q (w 0x303c55380c3014e 0x13b428884cb03f6 0x152c0638025007a 0x20ec3e588350fa6) (w 0x1b1c1a786370226 0x8c1c4804f004b 0x8600a8021022e 0x13c011c03d1201))) (q (q (w 0x1f2c01081750a52 0x44c420883b0efa 0x1c0018637002a 0x25040754021823e) (w 0xd340cb88370082 0x20d44e780c70dde 0x1df476187a3184a 0xa631b81131082)) (q (w 0x2e0058025022d 0x102012c67b0052 0x8a014c19701d6 0x1df43e581751566) (w 0x154471088411076 0x2a012c637004a 0x5d4011400b8cf6 0x44c41d87cb0016))))) (q (q (q (q (w 0xc00380250712 0x842fe811f0c6e 0x2e01085fd112a 0x214c41d86a91651) (w 0x17414940218dba 0x26f40cb822501d6 0x8e063877d0f12 0x2e001800b00fd)) (q (w 0x40c0f2806f0011 0x260c28151103e 0x11642c887a70009 0x1eb43f58041105e) (w 0x1d14204879b0f02 0x16258842b0a36 0x8e3d18023017d 0x117c57e80270b89))) (q (q (w 0x152401187b30ffa 0x2411180050a82 0xdac4aa887d02aa 0x146c2158ceb0962) (w 0x17142a48650800b 0x28e43a28ce302be 0x206c409877d1372 0x33ac002830b0d1e)) (q (w 0x21f428d842b0962 0x4040284005869a 0x57c36680eb01c2 0x10ac28d87d10ffa) (w 0x1df461280288013 0x1467580090f46 0x13844b4851b0856 0x370403f895510fa)))) (q (q (q (w 0x48a002c34d0032 0x31643f985d1139e 0x31c580812d00f2 0x1e8c05f4023869a) (w 0x1bf439a80230012 0x37d411f822d01d6 0x146c21584b119d6 0x144b485ad069a)) (q (w 0x228c03f895510fa 0x25a2002c0191b82 0x1603f800501ca 0x2d0409680eb002d) (w 0x12c421e819919d6 0x25a426585110856 0x255443e80070c3a 0x2c451803d00fe))) (q (q (w 0x26005890f0006 0x2400285fd12d1 0x2c001807f000e 0x274c2df4005823e) (w 0x8b42a085490f56 0x10f40cc80af0182 0x25a4063842b0962 0x255413a80070c3a)) (q (w 0xe24487803d00fe 0x2c451811f000a 0x1608f80110006 0x2004c2030409) (w 0xdac0ed8773139e 0x243394001823e 0x19ec48080d1033e 0x4404f800701ae))))))) (q (q (q (q (q (q (w 0x25a2004c003000a 0x187426585ad0186 0x2408b8901007a 0x47c008809f01ae) (w 0xc00380050002 0x1c06b89008013 0x3cb40eb400b800a 0x4bc3f986570fa6)) (q (w 0xe04339810f163a 0x2c01e819f0a22 0x1bc404f8009029a 0x8f408f8011018e) (w 0xc00380050002 0x1612683788003 0x6001800100fd 0x2372001c10f0009))) (q (q (w 0x149c08540058226 0x1e422f898500b2 0x2554258842b0a36 0x18ec11e811312d2) (w 0x1fdc41d87fb0f62 0x2c743f989d31db6 0x78c2f880c70b5a 0x544874009869a)) (q (w 0x1400680091202 0x20ec31d8001000e 0x25a2002cb1d0fee 0x14324800995f2) (w 0x1fec3fb89f11076 0x160038037163a 0x146c32280c50041 0x644cb854b0856)))) (q (q (q (w 0x462fa800b809a 0x46a00bc11312d1 0x12c40498689048e 0x1fdc41d8815002e) (w 0x4431d8b1d0632 0x1c00282750bea 0x70c05640058002 0x9240ef84130822)) (q (w 0x26ba008c1ab03c2 0x3ec4514017818a 0x4408b8017007e 0x18ec58e87f71076) (w 0x8241334021806e 0xda408b834317ea 0x192445180f3007e 0x1fdc4e9877d1076))) (q (q (w 0x17c458e87f30ffa 0x40038021006e 0x8611e80c7000a 0x175c0d581e105f9) (w 0x192400b827d022e 0x1fdc41d88dd018a 0xdc31d85f1163a 0x40038021110e)) (q (w 0x642010c23d000a 0x22844cb8397018a 0x4408b40238032 0x5e4518017004b) (w 0x195c48780c502c1 0x45c126824917ea 0x5c1cb816303e6 0x1fdc3b0883b102a))))) (q (q (q (q (w 0x18ec58e81570ffa 0x228a00bc5f50046 0x1df441d80f90c92 0x8c58e87fd0fee) (w 0x1c01085f5002e 0xd7a002c0050002 0x5e2a680f501de 0x104420c81e7036d)) (q (w 0x3c08284568043 0x6dc2e780750606 0x3e000800d0376 0x40c3cb8015103d) (w 0xa2c0e6815d020a 0x3c20b81df0e0e 0x78c3e4885b04c2 0x400284e1000e))) (q (q (w 0x8e00a8894801f 0x395474840279146 0x8f401380fb06ce 0x45c007834f0c76) (w 0x400380370022 0xcc4b4400f803a 0xcc048823d042a 0x1b0431d850f047a)) (q (w 0x4003803709c2 0x3e00e800f000a 0x32ac05881470071 0x1c2c4df82c10806) (w 0x20543b584310866 0x12e410e82130ef2 0xc6431d823d0baa 0x91c48740278bfe)))) (q (q (q (w 0x12c41c588150d12 0x25a4013851b1132 0xc6431d834f027a 0x20c07886fa804f) (w 0x12c425b84af10ca 0x2c8c21085b10056 0x1b1c4128ccd14ba 0x18ec18c8027018a)) (q (w 0x4402281170016 0x1400080070032 0x2e0078275047a 0x265c013c3970131) (w 0x972014c0190166 0xa7c32c8083079e 0x4a40f9805b01aa 0x52416082bd04f2))) (q (q (w 0x1dac4e7870b137e 0x175410e87730ef2 0x8f406388a3072e 0x17fc18c863b04ea) (w 0x195c113888a8057 0x5e450483970716 0x17fc01580c50d8e 0x2c014863b0632)) (q (w 0x40038005001e 0x61a002c001004a 0x2f6c4b4400b8032 0x18ec009854d01fe) (w 0xfe4003813d0016 0x9600c823d0002 0x31ec655851d002d 0x1dec3bc89f1137e)))))) (q (q (q (q (q (w 0x20416083bb00fa 0x1dac43e89551146 0x8f410f821d0c92 0x5e2ff83190c76) (w 0x5c1cb80131145 0x1400c80250052 0x41fc8007001e 0x23741798020800b)) (q (w 0x3e0008005021a 0x4e002825b0001 0x4007825b1ced 0x1ec0c6400f800a) (w 0x18e431582db02da 0x13842528b010c52 0x1d244df829b0522 0x164112823f045a))) (q (q (w 0x32e407087d10f9a 0x25a42fe8af90a36 0x255443e82f3001a 0x5e1a7854d01fe) (w 0x2dec3bd89f10011 0x45c00b88dd046e 0x2607f801f0152 0x1643be8ae70535)) (q (w 0x25a457c82cd0fa2 0x3fc1a1890f069a 0x5e4518507003e 0x6c1c081f1039d) (w 0x6a411382170ce6 0x6417986c1002e 0x474688a30a0e 0x2400388a3000a)))) (q (q (q (w 0x140008007001e 0x8417988868013 0x14000810d04b2 0xa440018164801f) (w 0x105c1e081b700ea 0x17bc2f880ec8007 0x5b40cd80a6802f 0x369443286c10cca)) (q (w 0x7440fa802d002e 0xd3c06385510006 0x2d3c4f3822d047e 0x56c4e989cf0d8e) (w 0x1f2c4208749106a 0x2404089883b0fee 0x2094112800d002a 0xbcc07f86eb0c6e))) (q (q (w 0x400e80190966 0xe0048007000a 0x400180a9022d 0x8c0594003800a) (w 0x3c00480070006 0x41fc800a8007 0x2400983290026 0x45c1c581788017)) (q (w 0x2cc04480111116 0x2c05980c50652 0x240028001000e 0xcec01040038006) (w 0x1042005c10d0376 0x2c20981e90676 0x2e0028001021a 0x32ea006c4490751))))) (q (q (q (w 0x3e37586370b82 0x28846cb80b5064d 0x2140a240118b5a 0xe04287810f141a) (w 0x1c6c00886650d82 0x1bac0ee83f90de6 0x1c3c41a89d3050a 0x388441e87dd1082)) (q (w 0x8b400785510c6e 0x3a40b5816f047e 0x31c363815b16f6 0x1d240c7818b106a) (w 0x21043be80f303ba 0x3e2a886371c42 0x2194007800d022d 0x62c0b489010352))) (q (w 0x21043be8749008e 0xdc31b82851c42 0x9c07981dd0aa2 0x400280090016) (w 0x3000e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h42 h50 h63 h89 h92 h100 h105 h113 h123 h124 h125 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R (R (R u121 (R (R (R Z2945 u89 89) u105 105) u113 113) 121) u123 123) u125 125)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2185296 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R u1 Z6 1),(R u1 Z6 1)⟩,Z798,Z1623,(R u50 Z2663 50)⟩,⟨⟨Z267,(R Z3937 u63 63),Z267,Z267⟩,Z992,(R u37 Z1912 37),Z2869⟩,⟨⟨(R u42 (R u26 Z460 26) 42),(R Z4038 u100 100),(R u42 (R u26 Z460 26) 42),(R u42 (R u26 Z460 26) 42)⟩,(R u71 Z1171 71),Z2205,Z3325⟩,⟨⟨Z635,Z4142,Z635,Z635⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2430,Z3574⟩⟩,⟨⟨⟨Z35,Z3837,Z35,Z35⟩,(R u65 Z849 65),(R u37 (R u1 Z1678 1) 37),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z320 71),Z3956,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1028,(R u37 (R u7 Z1974 7) 37),(R u57 Z2919 57)⟩,⟨⟨Z514,Z4058,Z514,Z514⟩,Z1200,Z2241,Z3380⟩,⟨Z699,Z1476,Z2479,Z3618⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,Z891,Z1788,Z2769⟩,⟨⟨(R u7 Z344 7),(R Z3979 u63 63),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1102 u30 30),Z2053,(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z548,(R Z4079 u100 100),Z548,Z548⟩,Z1224,(R u42 Z2330 42),Z3443⟩,⟨(R u71 Z739 71),Z1553,(R u50 Z2557 50),Z3689⟩⟩,⟨⟨⟨Z158,Z3913,Z158,Z158⟩,Z947,(R u37 Z1874 37),Z2833⟩,⟨⟨(R u65 Z418 65),Z4000,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1128,(R u42 Z2135 42),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z595 u92 92),(R Z4106 u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R (R u26 Z1310 26) u30 30) u58 58),(R Z2379 u126 126),Z3515⟩,⟨Z774,Z1588,Z2627,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R u1 Z17 1),(R u1 Z17 1)⟩,Z802,Z1631,(R u124 Z2682 124)⟩,⟨⟨Z285,Z3941,Z285,Z285⟩,Z999,(R u101 Z1933 101),Z2882⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4043,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1177,(R (R Z2219 u105 105) u123 123),Z3333⟩,⟨⟨Z652,Z4148,Z652,Z652⟩,(R u26 Z1395 26),Z2437,Z3579⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3853,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u50 Z868 50),(R u50 Z1724 50),Z2753⟩,⟨⟨(R u71 Z330 71),Z3961,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),(R u57 Z2923 57)⟩,⟨⟨Z523,(R Z4064 u63 63),Z523,Z523⟩,Z1205,(R u124 Z2268 124),Z3386⟩,⟨Z704,(R (R Z1496 u89 89) u125 125),(R Z2486 u128 128),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3897,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z915 u90 90) u114 114),Z1819,Z2773⟩,⟨⟨(R u71 Z364 71),Z3984,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1107,(R Z2060 u100 100),(R u57 Z3123 57)⟩,⟨⟨Z570,Z4089,Z570,Z570⟩,Z1228,(R u42 Z2340 42),Z3458⟩,⟨(R u71 Z746 71),Z1558,(R (R u50 Z2565 50) u58 58),Z3708⟩⟩,⟨⟨⟨Z162,Z3919,Z162,Z162⟩,Z958,(R u101 Z1890 101),Z2841⟩,⟨⟨Z441,Z4004,Z441,Z441⟩,(R u7 Z1137 7),(R (R u42 Z2142 42) u58 58),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z599,(R (R Z4112 u100 100) u126 126),Z599,Z599⟩,(R (R (R u26 Z1314 26) u30 30) u58 58),Z2386,Z3528⟩,⟨Z778,Z1592,(R Z2643 u113 113),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,Z811,(R (R Z1654 u92 92) u128 128),(R u37 Z2703 37)⟩,⟨⟨Z290,Z3946,Z290,Z290⟩,(R Z1017 u92 92),(R u101 Z1937 101),Z2886⟩,⟨⟨Z496,(R Z4049 u63 63),Z496,Z496⟩,Z1189,(R u42 Z2224 42),Z3341⟩,⟨⟨Z679,Z4158,Z679,Z679⟩,Z1402,Z2456,Z3610⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R u1 Z43 1),(R u1 Z43 1)⟩,Z876,(R u50 (R u42 Z1729 42) 50),(R u50 Z2758 50)⟩,⟨⟨(R u7 Z335 7),Z3966,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1058,Z2028,(R u57 Z2927 57)⟩,⟨⟨Z531,Z4068,Z531,Z531⟩,Z1213,(R u37 Z2290 37),Z3424⟩,⟨(R u7 Z713 7),Z1528,(R u57 (R u50 Z2497 50) 57),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3901,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z922,Z1828,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u71 Z368 71),Z3988,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1115,(R u57 Z2076 57),Z3166⟩,⟨⟨Z576,Z4095,Z576,Z576⟩,(R u57 (R u26 Z1244 26) 57),Z2345,Z3477⟩,⟨Z758,(R Z1579 u63 63),Z2613,Z3715⟩⟩,⟨⟨⟨Z179,Z3925,Z179,Z179⟩,Z968,(R u101 Z1901 101),Z2853⟩,⟨⟨(R u42 (R u26 Z450 26) 42),Z4012,(R u42 (R u26 Z450 26) 42),(R u42 (R u26 Z450 26) 42)⟩,(R u7 Z1146 7),Z2191,Z3284⟩,⟨⟨Z615,Z4122,Z615,Z615⟩,Z1359,(R Z2408 u63 63),Z3545⟩,⟨Z787,Z1598,(R u50 Z2648 50),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z830 1),(R (R Z1658 u92 92) u128 128),(R u37 Z2714 37)⟩,⟨⟨(R u7 Z314 7),Z3950,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1021 u92 92),Z1957,(R Z2907 u128 128)⟩,⟨⟨Z503,(R Z4053 u100 100),Z503,Z503⟩,Z1195,Z2232,Z3357⟩,⟨⟨Z688,(R Z4164 u63 63),Z688,Z688⟩,Z1411,Z2461,Z3614⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u50 Z880 50),(R (R Z1763 u106 106) u114 114),(R u50 Z2765 50)⟩,⟨⟨(R u7 Z340 7),Z3973,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1092,Z2033,(R u57 Z3014 57)⟩,⟨⟨Z541,Z4074,Z541,Z541⟩,Z1220,(R u101 Z2311 101),Z3433⟩,⟨(R u7 Z723 7),(R (R Z1548 u90 90) u126 126),(R u50 Z2548 50),Z3665⟩⟩,⟨⟨⟨Z141,Z3907,Z141,Z141⟩,Z938,Z1839,Z2807⟩,⟨⟨(R u1 Z389 1),Z3994,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1124,(R u42 Z2124 42),(R (R Z3181 u30 30) u58 58)⟩,⟨⟨Z587,(R Z4101 u63 63),Z587,Z587⟩,(R u57 Z1253 57),Z2353,Z3508⟩,⟨Z768,Z1583,Z2618,Z3722⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3931,(R Z190 u100 100),(R Z190 u100 100)⟩,Z973,(R u37 Z1908 37),Z2858⟩,⟨⟨(R u42 Z455 42),Z4034,(R u42 Z455 42),(R u42 Z455 42)⟩,(R u71 Z1163 71),Z2195,Z3321⟩,⟨⟨Z626,(R Z4129 u126 126),Z626,Z626⟩,Z1367,Z2415,Z3568⟩,⟨Z794,Z1606,Z2654,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R u1 Z7 1),(R u1 Z7 1)⟩,Z799,(R Z1627 u30 30),Z2666⟩,⟨⟨(R Z269 u5 5),(R Z3938 u63 63),(R Z269 u5 5),(R Z269 u5 5)⟩,Z994,(R u37 Z1913 37),Z2875⟩,⟨⟨Z467,Z4039,Z467,Z467⟩,(R u71 Z1172 71),Z2214,Z3327⟩,⟨⟨Z637,Z4143,Z637,Z637⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2432,Z3575⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3839,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z859 u89 89) u113 113),(R u101 (R u65 Z1692 65) 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z321 71),(R Z3958 u126 126),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1030,(R u101 (R u71 Z1988 71) 101),(R u57 Z2920 57)⟩,⟨⟨Z515,Z4060,Z515,Z515⟩,Z1201,(R u124 Z2255 124),Z3382⟩,⟨Z700,Z1487,(R Z2482 u128 128),Z3619⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,Z902,Z1791,(R u50 Z2770 50)⟩,⟨⟨(R u71 Z361 71),Z3980,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1103,Z2057,(R u57 Z3110 57)⟩,⟨⟨Z551,(R Z4080 u100 100),Z551,Z551⟩,Z1225,Z2332,Z3446⟩,⟨(R u71 Z740 71),Z1554,(R u50 Z2560 50),Z3690⟩⟩,⟨⟨⟨Z159,Z3914,Z159,Z159⟩,Z948,(R u37 Z1876 37),Z2834⟩,⟨⟨(R u65 Z424 65),Z4001,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1129,(R (R u42 Z2138 42) u58 58),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z596 u92 92),(R Z4107 u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R (R u26 Z1311 26) u30 30) u58 58),(R (R Z2380 u106 106) u126 126),Z3519⟩,⟨Z775,Z1589,Z2630,Z3752⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z803,(R Z1632 u30 30),(R u124 Z2691 124)⟩,⟨⟨Z287,Z3943,Z287,Z287⟩,Z1002,(R u101 Z1934 101),Z2883⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z4045,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z1182,(R (R Z2220 u105 105) u123 123),Z3335⟩,⟨⟨(R Z675 u30 30),Z4149,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u26 Z1396 26),Z2439,Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3854,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u26 Z869 26),(R u50 (R u42 Z1726 42) 50),(R u50 Z2754 50)⟩,⟨⟨(R u71 Z331 71),Z3963,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1049 u5 5),Z2011,(R u57 Z2924 57)⟩,⟨⟨Z525,Z4065,Z525,Z525⟩,Z1209,(R (R Z2271 u100 100) u106 106),Z3388⟩,⟨Z705,(R Z1497 u125 125),(R Z2487 u128 128),Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3898,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z916 u90 90) u114 114),Z1822,Z2783⟩,⟨⟨(R u71 Z365 71),Z3985,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1108,(R u57 (R u42 Z2067 42) 57),(R Z3129 u63 63)⟩,⟨⟨Z572,Z4090,Z572,Z572⟩,Z1233,(R u42 Z2341 42),Z3469⟩,⟨(R u71 Z748 71),Z1559,(R (R u50 Z2566 50) u58 58),Z3710⟩⟩,⟨⟨⟨Z163,Z3920,Z163,Z163⟩,Z961,(R u101 Z1891 101),Z2843⟩,⟨⟨(R u42 Z444 42),(R Z4005 u100 100),(R u42 Z444 42),(R u42 Z444 42)⟩,(R u7 Z1139 7),(R (R u42 Z2143 42) u58 58),Z3278⟩,⟨⟨Z602,(R (R Z4113 u63 63) u100 100),Z602,Z602⟩,Z1341,Z2389,Z3530⟩,⟨Z780,Z1594,(R (R Z2644 u113 113) u123 123),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z814 1),(R (R Z1655 u92 92) u128 128),(R u37 Z2706 37)⟩,⟨⟨Z293,Z3947,Z293,Z293⟩,(R Z1018 u92 92),(R u101 Z1939 101),Z2892⟩,⟨⟨Z497,Z4050,Z497,Z497⟩,Z1191,(R u42 Z2225 42),Z3351⟩,⟨⟨Z680,(R Z4160 u126 126),Z680,Z680⟩,(R u26 Z1405 26),Z2457,Z3611⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3870,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u50 Z877 50),(R u50 (R u42 Z1732 42) 50),(R u50 Z2760 50)⟩,⟨⟨(R u7 Z336 7),Z3967,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1072 u69 69),Z2029,(R u57 Z2928 57)⟩,⟨⟨Z535,Z4069,Z535,Z535⟩,Z1215,(R u37 Z2291 37),Z3425⟩,⟨(R u7 Z716 7),Z1529,(R u57 Z2499 57),Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3902,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z926,Z1830,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u71 Z369 71),Z3989,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1120,(R u57 Z2080 57),Z3172⟩,⟨⟨Z577,Z4096,Z577,Z577⟩,(R u57 (R u26 Z1245 26) 57),(R u42 Z2346 42),Z3501⟩,⟨Z759,Z1580,Z2615,Z3716⟩⟩,⟨⟨⟨Z181,Z3926,Z181,Z181⟩,Z969,(R u101 (R Z1904 u69 69) 101),Z2855⟩,⟨⟨(R u26 Z452 26),Z4013,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u7 Z1148 7),Z2192,Z3317⟩,⟨⟨(R Z621 u5 5),Z4124,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1363,Z2409,Z3563⟩,⟨Z788,Z1600,(R u50 Z2650 50),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,Z833,(R u37 (R u1 Z1666 1) 37),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z316 7),Z3952,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1022 u92 92),(R u37 (R u7 Z1962 7) 37),(R Z2909 u128 128)⟩,⟨⟨Z506,Z4054,Z506,Z506⟩,Z1196,(R u42 Z2234 42),Z3372⟩,⟨⟨Z694,(R (R Z4167 u63 63) u126 126),Z694,Z694⟩,Z1447,Z2462,Z3615⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u26 Z881 26),Z1765,(R u50 Z2766 50)⟩,⟨⟨(R u7 Z341 7),Z3975,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1097 u30 30),Z2034,(R u57 Z3015 57)⟩,⟨⟨Z545,Z4075,Z545,Z545⟩,Z1221,(R u101 Z2317 101),Z3434⟩,⟨(R u7 Z725 7),(R (R Z1549 u90 90) u126 126),(R u50 Z2551 50),Z3666⟩⟩,⟨⟨⟨Z155,Z3908,Z155,Z155⟩,Z940,Z1842,Z2813⟩,⟨⟨(R u1 Z398 1),Z3995,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1125,(R u42 Z2126 42),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z590,(R Z4102 u63 63),Z590,Z590⟩,(R u26 Z1291 26),Z2359,Z3509⟩,⟨Z770,Z1584,Z2619,Z3724⟩⟩,⟨⟨⟨Z247,Z3932,Z247,Z247⟩,Z977,(R u37 Z1909 37),Z2859⟩,⟨⟨(R u42 (R u26 Z456 26) 42),Z4035,(R u42 (R u26 Z456 26) 42),(R u42 (R u26 Z456 26) 42)⟩,(R u71 Z1165 71),Z2196,Z3322⟩,⟨⟨Z628,(R Z4130 u63 63),Z628,Z628⟩,Z1384,Z2418,Z3569⟩,⟨Z795,Z1614,Z2657,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3791,(R u1 Z10 1),(R u1 Z10 1)⟩,Z800,(R Z1628 u30 30),(R u124 Z2678 124)⟩,⟨⟨(R Z270 u5 5),Z3939,(R Z270 u5 5),(R Z270 u5 5)⟩,Z995,(R u37 Z1915 37),Z2880⟩,⟨⟨Z477,Z4040,Z477,Z477⟩,(R u71 Z1174 71),(R (R Z2217 u105 105) u123 123),Z3328⟩,⟨⟨(R Z647 u69 69),(R Z4145 u126 126),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1392 u92 92) u123 123),Z2434,Z3577⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3840,(R u1 Z37 1),(R u1 Z37 1)⟩,Z864,(R u101 (R u65 Z1698 65) 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z327 71),(R Z3959 u63 63),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1032,(R u101 (R u71 Z1997 71) 101),(R u57 Z2921 57)⟩,⟨⟨Z519,Z4061,Z519,Z519⟩,Z1202,Z2256,Z3384⟩,⟨Z701,(R Z1494 u89 89),(R Z2484 u128 128),Z3620⟩⟩,⟨⟨⟨Z87,Z3895,Z87,Z87⟩,(R (R Z912 u90 90) u114 114),(R Z1813 u100 100),(R u50 Z2771 50)⟩,⟨⟨(R u71 Z362 71),Z3982,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1105,(R Z2058 u100 100),(R u57 Z3111 57)⟩,⟨⟨Z568,Z4087,Z568,Z568⟩,Z1226,(R u42 Z2335 42),Z3449⟩,⟨(R u71 Z742 71),Z1555,(R (R u50 Z2562 50) u58 58),Z3691⟩⟩,⟨⟨⟨Z160,(R Z3915 u100 100),Z160,Z160⟩,Z950,(R u37 Z1883 37),Z2837⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4002,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1132 7),(R (R u42 Z2140 42) u58 58),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z597 u92 92),(R Z4109 u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R u26 Z1312 26) u58 58),Z2382,Z3524⟩,⟨Z776,Z1590,(R (R Z2641 u113 113) u123 123),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,Z804,Z1634,(R (R Z2696 u100 100) u114 114)⟩,⟨⟨Z288,Z3944,Z288,Z288⟩,Z1003,(R u101 Z1935 101),Z2884⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4046,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,Z1184,(R (R Z2222 u105 105) u123 123),Z3337⟩,⟨⟨(R Z677 u30 30),(R Z4151 u126 126),(R Z677 u30 30),(R Z677 u30 30)⟩,(R u26 Z1397 26),Z2450,Z3591⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u50 (R u26 Z873 26) 50),(R u42 Z1727 42),Z2755⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3964,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1051,Z2023,(R u57 Z2925 57)⟩,⟨⟨Z526,Z4066,Z526,Z526⟩,Z1210,Z2276,Z3390⟩,⟨(R u7 Z707 7),(R (R Z1498 u89 89) u125 125),(R u57 (R u50 Z2490 50) 57),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3899,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z917,Z1824,Z2795⟩,⟨⟨(R u71 Z366 71),Z3986,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1109,(R u57 (R u42 Z2070 42) 57),Z3160⟩,⟨⟨Z573,Z4093,Z573,Z573⟩,(R u57 (R u26 Z1239 26) 57),(R u42 Z2342 42),Z3471⟩,⟨(R u71 Z749 71),Z1564,(R (R u50 Z2567 50) u58 58),Z3712⟩⟩,⟨⟨⟨Z164,Z3923,Z164,Z164⟩,Z964,(R u101 Z1892 101),Z2847⟩,⟨⟨(R u26 Z446 26),Z4009,(R u26 Z446 26),(R u26 Z446 26)⟩,(R u7 Z1141 7),Z2170,Z3279⟩,⟨⟨Z605,Z4116,Z605,Z605⟩,Z1349,Z2395,Z3531⟩,⟨Z782,Z1595,(R (R Z2646 u113 113) u123 123),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z817 1),(R Z1656 u128 128),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z303 7),(R Z3948 u100 100),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1019,(R u101 Z1940 101),Z2904⟩,⟨⟨Z499,Z4051,Z499,Z499⟩,Z1193,(R u42 Z2227 42),Z3352⟩,⟨⟨Z682,(R Z4161 u63 63),Z682,Z682⟩,(R u26 Z1406 26),Z2458,Z3612⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u26 Z878 26),(R (R (R Z1759 u100 100) u106 106) u114 114),Z2762⟩,⟨⟨(R u7 Z337 7),(R Z3968 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1075 u69 69),Z2030,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z538,Z4071,Z538,Z538⟩,Z1217,Z2299,Z3427⟩,⟨(R u7 Z720 7),Z1534,(R u57 Z2503 57),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3905,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z932,Z1833,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u71 Z370 71),Z3991,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1121,(R u42 Z2121 42),(R Z3179 u58 58)⟩,⟨⟨Z579,(R Z4099 u126 126),Z579,Z579⟩,(R u57 Z1248 57),(R u42 Z2348 42),Z3505⟩,⟨Z761,Z1581,Z2616,Z3718⟩⟩,⟨⟨⟨Z184,Z3929,Z184,Z184⟩,Z970,Z1905,Z2856⟩,⟨⟨(R u42 Z453 42),(R Z4015 u126 126),(R u42 Z453 42),(R u42 Z453 42)⟩,(R u7 Z1149 7),Z2193,Z3318⟩,⟨⟨(R Z623 u5 5),Z4125,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1364,Z2411,Z3564⟩,⟨Z790,Z1604,(R u50 Z2651 50),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3833,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z840 65),(R u37 (R u1 Z1672 1) 37),(R u37 Z2719 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3953,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1023,(R u37 (R u7 Z1971 7) 37),(R Z2910 u128 128)⟩,⟨⟨Z509,Z4055,Z509,Z509⟩,Z1197,(R u42 Z2236 42),Z3373⟩,⟨Z697,(R Z1469 u30 30),Z2466,Z3616⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u50 (R u26 Z882 26) 50),Z1773,Z2767⟩,⟨⟨(R u7 Z342 7),Z3976,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1098 u30 30),Z2051,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨Z546,(R Z4077 u126 126),Z546,Z546⟩,Z1222,(R (R Z2325 u105 105) u125 125),Z3437⟩,⟨(R u71 Z733 71),(R (R Z1551 u90 90) u126 126),(R u50 Z2553 50),Z3668⟩⟩,⟨⟨⟨Z156,Z3909,Z156,Z156⟩,Z943,Z1843,(R Z2830 u63 63)⟩,⟨⟨Z410,(R Z3997 u126 126),Z410,Z410⟩,Z1126,(R u42 Z2128 42),(R (R Z3184 u30 30) u58 58)⟩,⟨⟨(R Z593 u92 92),(R Z4103 u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u26 Z1296 26),Z2370,Z3510⟩,⟨Z771,Z1585,Z2620,Z3739⟩⟩,⟨⟨⟨Z264,(R Z3935 u126 126),Z264,Z264⟩,Z987,(R u37 Z1910 37),Z2862⟩,⟨⟨(R u26 Z457 26),Z4036,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u71 Z1167 71),Z2201,Z3323⟩,⟨⟨Z631,(R Z4131 u63 63),Z631,Z631⟩,(R (R Z1388 u89 89) u92 92),Z2420,Z3570⟩,⟨Z796,Z1615,(R u50 Z2659 50),Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3792,(R u1 Z15 1),(R u1 Z15 1)⟩,Z801,(R Z1629 u30 30),Z2680⟩,⟨⟨Z284,Z3940,Z284,Z284⟩,Z996,(R u101 Z1932 101),Z2881⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4042,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,(R u71 Z1175 71),(R Z2218 u105 105),Z3331⟩,⟨⟨(R Z651 u69 69),(R Z4146 u63 63),(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1393 u89 89) u123 123),Z2435,Z3578⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3841,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z866 26),Z1712,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z328 71),Z3960,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1044 u5 5),(R u101 (R u71 Z1999 71) 101),(R u57 Z2922 57)⟩,⟨⟨Z522,(R Z4063 u126 126),Z522,Z522⟩,Z1203,(R u124 Z2259 124),Z3385⟩,⟨Z702,(R (R Z1495 u89 89) u125 125),(R Z2485 u128 128),Z3645⟩⟩,⟨⟨⟨Z88,Z3896,Z88,Z88⟩,(R (R Z914 u90 90) u114 114),(R Z1814 u100 100),(R u50 Z2772 50)⟩,⟨⟨(R u71 Z363 71),Z3983,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1106,(R Z2059 u100 100),(R u57 Z3112 57)⟩,⟨⟨Z569,Z4088,Z569,Z569⟩,Z1227,Z2339,Z3454⟩,⟨(R u71 Z745 71),Z1556,(R (R u50 Z2563 50) u58 58),Z3707⟩⟩,⟨⟨⟨Z161,(R Z3916 u100 100),Z161,Z161⟩,Z952,(R u37 (R Z1888 u5 5) 37),Z2839⟩,⟨⟨Z440,Z4003,Z440,Z440⟩,(R u7 Z1135 7),(R (R u42 Z2141 42) u58 58),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z598 u92 92),(R Z4110 u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2383,Z3527⟩,⟨Z777,Z1591,(R (R Z2642 u113 113) u123 123),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,Z806,(R Z1653 u92 92),Z2700⟩,⟨⟨Z289,Z3945,Z289,Z289⟩,Z1012,(R u101 Z1936 101),Z2885⟩,⟨⟨Z493,(R Z4048 u126 126),Z493,Z493⟩,Z1187,Z2223,Z3339⟩,⟨⟨(R Z678 u30 30),(R Z4152 u63 63),(R Z678 u30 30),(R Z678 u30 30)⟩,Z1399,Z2453,Z3593⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u26 Z875 26),(R u50 Z1728 50),Z2757⟩,⟨⟨Z334,Z3965,Z334,Z334⟩,Z1054,Z2025,(R u57 Z2926 57)⟩,⟨⟨Z529,(R Z4067 u100 100),Z529,Z529⟩,Z1212,(R u37 Z2278 37),Z3401⟩,⟨(R u7 Z710 7),(R (R Z1499 u89 89) u125 125),(R u57 (R u50 Z2493 50) 57),Z3656⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3900,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z919,Z1825,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u71 Z367 71),(R Z3987 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1112,(R u57 (R u42 Z2074 42) 57),Z3161⟩,⟨⟨Z574,Z4094,Z574,Z574⟩,(R u57 (R u26 Z1242 26) 57),Z2343,Z3472⟩,⟨(R u71 Z751 71),Z1565,Z2594,Z3713⟩⟩,⟨⟨⟨Z178,Z3924,Z178,Z178⟩,Z966,(R u101 Z1898 101),Z2850⟩,⟨⟨(R u42 Z447 42),Z4010,(R u42 Z447 42),(R u42 Z447 42)⟩,(R u7 Z1143 7),Z2188,Z3280⟩,⟨⟨Z609,Z4118,Z609,Z609⟩,Z1358,(R Z2406 u63 63),Z3534⟩,⟨Z785,Z1597,Z2647,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z823 1),(R (R Z1657 u92 92) u128 128),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z305 7),Z3949,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1020 u92 92),(R u101 Z1941 101),(R Z2906 u128 128)⟩,⟨⟨Z500,Z4052,Z500,Z500⟩,Z1194,Z2228,Z3353⟩,⟨⟨Z685,(R Z4163 u126 126),Z685,Z685⟩,(R u26 Z1408 26),Z2460,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u50 (R u26 Z879 26) 50),(R (R (R Z1762 u100 100) u106 106) u114 114),(R u50 Z2764 50)⟩,⟨⟨(R u7 Z339 7),Z3972,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1076,Z2031,(R u57 Z3013 57)⟩,⟨⟨Z540,Z4072,Z540,Z540⟩,Z1219,(R u101 Z2304 101),Z3432⟩,⟨(R u7 Z722 7),Z1540,(R u50 Z2544 50),Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3906,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z935,Z1837,Z2806⟩,⟨⟨Z386,Z3992,Z386,Z386⟩,Z1123,(R u42 Z2122 42),(R (R Z3180 u30 30) u58 58)⟩,⟨⟨Z581,(R Z4100 u126 126),Z581,Z581⟩,(R u57 Z1251 57),Z2349,Z3506⟩,⟨Z764,Z1582,Z2617,Z3721⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3930,(R Z189 u100 100),(R Z189 u100 100)⟩,Z971,(R u37 Z1907 37),Z2857⟩,⟨⟨(R u26 Z454 26),(R Z4016 u63 63),(R u26 Z454 26),(R u26 Z454 26)⟩,(R u71 Z1161 71),Z2194,Z3319⟩,⟨⟨(R Z625 u5 5),(R Z4128 u126 126),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1365,Z2414,Z3566⟩,⟨Z791,Z1605,Z2653,Z3778⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3835,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z843 65),(R u37 (R u1 Z1677 1) 37),Z2722⟩,⟨⟨(R u71 Z319 71),Z3955,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1025,(R u37 (R u7 Z1973 7) 37),(R Z2911 u128 128)⟩,⟨⟨Z512,Z4057,Z512,Z512⟩,Z1199,(R u42 Z2238 42),Z3375⟩,⟨Z698,(R Z1470 u30 30),Z2468,Z3617⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u50 (R u26 Z884 26) 50),Z1787,Z2768⟩,⟨⟨(R u7 Z343 7),(R Z3978 u126 126),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1100 u30 30),Z2052,(R u124 (R u122 Z3092 122) 124)⟩,⟨⟨Z547,(R Z4078 u63 63),Z547,Z547⟩,Z1223,Z2329,Z3439⟩,⟨(R u71 Z736 71),(R (R Z1552 u90 90) u126 126),(R u50 Z2554 50),Z3670⟩⟩,⟨⟨⟨Z157,Z3910,Z157,Z157⟩,Z945,Z1844,(R Z2832 u63 63)⟩,⟨⟨(R u65 Z415 65),(R Z3998 u63 63),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1127,(R u42 Z2130 42),Z3257⟩,⟨⟨Z594,(R Z4104 u100 100),Z594,Z594⟩,(R u26 Z1302 26),(R (R Z2376 u106 106) u126 126),Z3512⟩,⟨Z772,Z1586,Z2626,Z3746⟩⟩,⟨⟨⟨Z266,(R Z3936 u126 126),Z266,Z266⟩,Z991,(R u37 Z1911 37),Z2867⟩,⟨⟨(R u42 (R u26 Z459 26) 42),Z4037,(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,(R u71 Z1169 71),Z2203,Z3324⟩,⟨⟨Z632,Z4140,Z632,Z632⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2427,Z3572⟩,⟨Z797,Z1616,(R u50 Z2660 50),Z3784⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
