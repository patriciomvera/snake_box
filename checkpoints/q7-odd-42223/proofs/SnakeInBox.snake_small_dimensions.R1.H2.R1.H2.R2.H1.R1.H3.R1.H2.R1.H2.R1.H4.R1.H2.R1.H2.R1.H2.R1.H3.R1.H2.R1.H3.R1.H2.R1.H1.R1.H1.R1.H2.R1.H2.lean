import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2480437 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12080242740) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 1044949476048404616) (lf 811091)) (node (node (lf 1187975) (lf 15436734566) (lf 1187975) (lf 1187975)) (lf 4228259887) (lf 103367511432038939215151126) (lf 3162383)) (node (lf 6715326495144419672198) (lf 101167352037526) (lf 140202833862875) (lf 3277149)) (node (lf 14966841503) (lf 106115691405487) (lf 15638257893) (lf 98966247473176))) (node (node (node (lf 4630814725) (lf 123157516910646) (lf 4630814725) (lf 4630814725)) (lf 10920940892388331913224) (lf 1925339) (lf 8523800663)) (node (node (lf 11879456909) (lf 125359358771296) (lf 11879456909) (lf 11879456909)) (lf 35737416605737) (lf 5973385241) (lf 3227943)) (node (lf 119309428007049) (lf 1531963) (lf 53332287299617) (lf 3162479)) (node (lf 106113677893785) (lf 9371810785588751483038) (lf 1941613) (lf 11544002604))) (node (node (node (lf 1368199) (lf 13087801408) (lf 1368199) (lf 1368199)) (lf 32438747504683) (lf 647239) (lf 16980484285)) (node (lf 46730922074117) (lf 106114751733905) (lf 6107586587) (lf 3473719)) (node (lf 981871590655615122) (lf 106115557187765) (lf 1876069) (lf 3441023)) (node (lf 1351717) (lf 869299194305118384) (lf 13503516619794991923246) (lf 98967321215016))) (node (node (node (lf 6198790635083801870468) (lf 15301640259) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26941055082509) (lf 5839167571) (lf 140203706269886)) (node (lf 7822230220957683957892) (lf 103915996881045) (lf 123709890928797) (lf 3162439)) (node (lf 2214846487) (lf 9298010295745849426076) (lf 108203214782563847118798886) (lf 14228185172)) (node (lf 125906229469349) (lf 14295867589) (lf 16040730801) (lf 102266124582956)))) (node (node (node (node (lf 1597573) (lf 123157382692916) (lf 1597573) (lf 1597573)) (lf 127005875364007) (lf 647245) (lf 2072805)) (node (node (lf 1302663) (lf 17047347326) (lf 1302663) (lf 1302663)) (lf 11879702699) (lf 122060287959238) (lf 3293455)) (node (lf 48929945346069) (lf 101717107974313) (lf 140202833862815) (lf 3514795)) (node (lf 35736342700049) (lf 106115691372703) (lf 15638257833) (lf 10201096216))) (node (node (node (lf 11074117765) (lf 139650191573046) (lf 11074117765) (lf 11074117765)) (lf 101716705222823) (lf 100344827939109294114897932) (lf 8658018409)) (node (node (lf 14026940553) (lf 126459138850916) (lf 14026940553) (lf 14026940553)) (lf 97318524526761) (lf 119311441764505) (lf 3522857)) (node (lf 7969822186296669536392) (lf 105016045559979) (lf 123710025212065) (lf 3309935)) (node (lf 123708011454621) (lf 70922862583869) (lf 16980484331) (lf 12886179904))) (node (node (node (lf 22541666230281) (lf 117660629778496) (lf 22541666230281) (lf 22541666230281)) (lf 102816082665643) (lf 1695943) (lf 70927023726655)) (node (lf 117108257235091) (lf 7084346957107568115856) (lf 122060556427418) (lf 3440955)) (node (lf 103914386186381) (lf 103916399599773) (lf 57731139018789) (lf 1278087)) (node (lf 55528894308389) (lf 869298094524989600) (lf 16040943791) (lf 13087604776))) (node (node (node (lf 95117487743109) (lf 2064451) (lf 95117487743109) (lf 95117487743109)) (lf 90673421238059478307602444) (lf 48933972254741) (lf 8657838145)) (node (lf 30238650343447) (lf 34638307680279) (lf 139103053717709) (lf 3244363)) (node (lf 4228112407) (lf 35738356244511) (lf 131407143297191) (lf 15033491552)) (node (lf 8412526040113556504708) (lf 14295801989) (lf 130857723297968) (lf 13892943916)))) (node (node (node (node (lf 1597587) (lf 139650057355316) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 1695949) (lf 1876149)) (node (node (lf 927837191354318982) (lf 126458065109076) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 122060220711062) (lf 3408153)) (node (lf 10330573015638421438472) (lf 101717107875993) (lf 140202699579551) (lf 3457381)) (node (lf 10625756967207516225552) (lf 105015911309487) (lf 15638241449) (lf 116558433779736))) (node (node (node (lf 13221798021) (lf 13893058618) (lf 13221798021) (lf 13221798021)) (lf 128105521160357) (lf 14832738501) (lf 7919698008)) (node (node (lf 7674638256168252833928) (lf 139653412798566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702697) (lf 15101272277) (lf 3391797)) (node (lf 32437673615379) (lf 855787295844155546) (lf 8302034753247350751392) (lf 3539315)) (node (lf 123708011454609) (lf 11806492703664705601584) (lf 15906676941) (lf 14228357204))) (node (node (node (lf 92918464454789) (lf 16913006656) (lf 92918464454789) (lf 92918464454789)) (lf 129205167038635) (lf 1712333) (lf 115457138711704186097745982)) (node (lf 99516339658901) (lf 3691405347) (lf 123709890978005) (lf 3408193)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 13134568226422339960868) (lf 12214255623)) (node (lf 95119098552483) (lf 811075) (lf 140203773485287) (lf 117659019165736))) (node (node (node (lf 112711552966797) (lf 14228774996) (lf 112711552966797) (lf 112711552966797)) (lf 130303739076749) (lf 14832803989) (lf 3350935)) (node (lf 84023517438318590189256710) (lf 11437512780695877238806) (lf 9298167940976811344076) (lf 3375445)) (node (lf 10805829783) (lf 34638576148527) (lf 127558852591782) (lf 15436144742)) (node (lf 56628540153895) (lf 12027664488512300269574) (lf 129757943038128) (lf 125355869110316)))) (node (node (node (node (lf 1409359877) (lf 12214460470) (lf 1409359877) (lf 1409359877)) (lf 57727649128457) (lf 1794255) (lf 974951)) (node (node (lf 3288473609) (lf 125358687682646) (lf 3288473609) (lf 3288473609)) (lf 16040452263) (lf 6510288983) (lf 3277083)) (node (lf 88520954912905) (lf 106115288604825) (lf 1843297) (lf 3408231)) (node (lf 106113677910169) (lf 140200551866527) (lf 16040960235) (lf 126454038577176))) (node (node (node (lf 319495) (lf 125356808634426) (lf 319495) (lf 319495)) (lf 8560118005452542083208) (lf 14832738445) (lf 8523833403)) (node (lf 10403111059) (lf 11879686313) (lf 1008925627905638552) (lf 3522869)) (node (lf 102814874558611) (lf 35738222026805) (lf 1013430876934635680) (lf 3219847)) (node (lf 11208532131) (lf 106115691421873) (lf 15906480301) (lf 15436316774))) (node (node (node (lf 92919001391241) (lf 14228676692) (lf 92919001391241) (lf 92919001391241)) (lf 1053937981860438178) (lf 1843409) (lf 17114710238)) (node (lf 117110136316053) (lf 1387141674136125476) (lf 121510733455517) (lf 3178821)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 1892455) (lf 1597575)) (node (lf 99517413531813) (lf 46734412128261) (lf 16040960233) (lf 16912810024))) (node (node (node (lf 647185) (lf 15034081376) (lf 647185) (lf 647185)) (lf 8707709974640019669132) (lf 48934106587159) (lf 3547567)) (node (lf 118208171548823) (lf 105015642742935) (lf 69825498701855) (lf 3359063)) (node (lf 12819095707) (lf 69823216705567) (lf 7047274597) (lf 17046757502)) (node (lf 96218610196643) (lf 14027366537) (lf 974899) (lf 100067638165556))))) (node (node (node (node (node (lf 1106053) (lf 13893009460) (lf 1106053) (lf 1106053)) (lf 127005875314855) (lf 1044953874094915720) (lf 811059)) (node (node (lf 1302673) (lf 2064463) (lf 1302673) (lf 1302673)) (lf 7449485359) (lf 103367511405016791359471638) (lf 3211535)) (node (lf 7895918115861830975622) (lf 855785096552431766) (lf 123710025195679) (lf 3277151)) (node (lf 1318945) (lf 106115691405471) (lf 15638257893) (lf 100065759117336))) (node (node (node (lf 11074084997) (lf 125356540198966) (lf 11074084997) (lf 11074084997)) (lf 97318121824421) (lf 1053962173398220994) (lf 8523800631)) (node (node (lf 14026940557) (lf 126458870415456) (lf 14026940557) (lf 14026940557)) (lf 26941055115281) (lf 6510288921) (lf 3375401)) (node (lf 6789122479188201341064) (lf 94902964506261946789871642) (lf 106390194929471083827036192) (lf 3211631)) (node (lf 123705863938201) (lf 9371810785588483047582) (lf 59930565189677) (lf 12080873524))) (node (node (node (lf 1630343) (lf 12885549120) (lf 1630343) (lf 1630343)) (lf 32438613270563) (lf 778319) (lf 139104060407996)) (node (lf 46732801155093) (lf 12953460905) (lf 14967087323) (lf 3506487)) (node (lf 981886983952621714) (lf 106115557187757) (lf 57731139264581) (lf 3539327)) (node (lf 55528088969251) (lf 869299194305118368) (lf 13503584176538449985582) (lf 100066832859176))) (node (node (node (lf 1155085) (lf 15302418532) (lf 1155085) (lf 1155085)) (lf 59926672416805) (lf 6107603027) (lf 8658083937)) (node (lf 1237015) (lf 12148056213) (lf 139103322218701) (lf 3211591)) (node (lf 4228128799) (lf 1564735) (lf 108203214755541699262988326) (lf 14362001415)) (node (lf 125905424130181) (lf 15369609413) (lf 15906709681) (lf 105564659515436)))) (node (node (node (node (lf 1204359) (lf 125356405981236) (lf 1204359) (lf 1204359)) (lf 6715398561535624495238) (lf 745551) (lf 2072789)) (node (node (lf 1433735) (lf 117661971955796) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 999917878962077846) (lf 3326223)) (node (lf 48929945346057) (lf 101717107974297) (lf 140202699612375) (lf 3228003)) (node (lf 53330676293657) (lf 140200686117047) (lf 15638257833) (lf 13087473688))) (node (node (node (lf 13221601413) (lf 105565599039546) (lf 13221601413) (lf 13221601413)) (lf 101716168335497) (lf 14027432133) (lf 70376663875672)) (node (node (lf 11879587985) (lf 16913301604) (lf 11879587985) (lf 11879587985)) (lf 106114751783085) (lf 15101272279) (lf 3457325)) (node (lf 7969822190145161576584) (lf 105015911211163) (lf 123710025179345) (lf 3482023)) (node (lf 106113677861009) (lf 70922862583857) (lf 15906726061) (lf 1597596))) (node (node (node (lf 9739988966106397196292) (lf 123158187999296) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 129204361732267) (lf 1827023) (lf 70927023595583)) (node (lf 99516339626131) (lf 3691421747) (lf 1810525) (lf 3522875)) (node (lf 121506840682645) (lf 139100906021037) (lf 13134568226422340206660) (lf 11275395112)) (node (lf 55528088969221) (lf 565315) (lf 17114718439) (lf 11274936360))) (node (node (node (lf 95118293082253) (lf 2064579) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292645) (lf 12544200349672429731860) (lf 3162371)) (node (lf 47830836387863) (lf 11437260579116744491030) (lf 121510330736797) (lf 3260747)) (node (lf 6375858207) (lf 69823350956091) (lf 130857454854342) (lf 15301640199)) (node (lf 1368103) (lf 15369543813) (lf 1071986469257216176) (lf 116559775957036)))) (node (node (node (node (lf 1597603) (lf 102266795671606) (lf 1597603) (lf 1597603)) (lf 22542605918217) (lf 1679555) (lf 1745077)) (node (node (lf 1187857) (lf 16913170516) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 1777753) (lf 3490073)) (node (lf 88520954929289) (lf 106115288703145) (lf 8265145767599913156766) (lf 3506533)) (node (lf 88521357631641) (lf 105015911309471) (lf 1908905) (lf 117657945423896))) (node (node (node (lf 7231862348606289805445) (lf 116560715481146) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6789194545579406164104) (lf 15906480325) (lf 8590786648)) (node (node (lf 1204243) (lf 17047715966) (lf 1204243) (lf 1204243)) (lf 12953460911) (lf 123709622493337) (lf 3424565)) (node (lf 1270064574955216914) (lf 103366643761306) (lf 1013431976714764448) (lf 3252619)) (node (lf 7084274890716363292816) (lf 11806492703664705601568) (lf 15906676909) (lf 14362574934))) (node (node (node (lf 92919001325701) (lf 139650862661696) (lf 92919001325701) (lf 92919001325701)) (lf 129205167055019) (lf 15101206733) (lf 115457138711701987074490430)) (node (lf 117108525703317) (lf 3691405331) (lf 139103322218715) (lf 3440961)) (node (lf 8117288054694580748428) (lf 139101174472885) (lf 15906676933) (lf 12214919222)) (node (lf 99517145063587) (lf 1614019) (lf 140203773485231) (lf 123156577386536))) (node (node (node (lf 918820095555379332) (lf 14362001487) (lf 918820095555379332) (lf 918820095555379332)) (lf 6936768500368374268044) (lf 990910679573102740) (lf 3449251)) (node (lf 100615582834835) (lf 11437512784544503480342) (lf 8265136760400524181660) (lf 3391829)) (node (lf 12819112095) (lf 34638576148511) (lf 1071984270166769830) (lf 2064391)) (node (lf 56628540137507) (lf 15503909063) (lf 1007735) (lf 126455380754476)))) (node (node (node (node (lf 2483101701) (lf 13893025846) (lf 2483101701) (lf 2483101701)) (lf 10920688686960707141640) (lf 1925327) (lf 974935)) (node (node (lf 3288604689) (lf 126458199326806) (lf 3288604689) (lf 3288604689)) (lf 16040583343) (lf 5973401625) (lf 3326235)) (node (lf 101715094446217) (lf 864792845495992472) (lf 53332690051105) (lf 3424615)) (node (lf 123705863954585) (lf 140200551833775) (lf 15906726059) (lf 16912678936))) (node (node (node (lf 581639) (lf 126456320278586) (lf 581639) (lf 581639)) (lf 8560118009301034123400) (lf 15906480269) (lf 8255266875)) (node (lf 84672462880915) (lf 106114751766673) (lf 1794139) (lf 3359031)) (node (lf 120407060603027) (lf 35738222026797) (lf 6913040483) (lf 3416479)) (node (lf 11476967587) (lf 106115691389089) (lf 139104127393965) (lf 2064540))) (node (node (node (lf 10268844169) (lf 14362001475) (lf 10268844169) (lf 10268844169)) (lf 1053944579064430763) (lf 15101206673) (lf 17114710206)) (node (lf 99516339626117) (lf 1387141674136125460) (lf 139103053766813) (lf 3195205)) (node (lf 8117414157133615890572) (lf 139100905971869) (lf 57731273482279) (lf 1105999)) (node (lf 95119098552453) (lf 55531042021381) (lf 16040960209) (lf 139649252048936))) (node (node (node (lf 647199) (lf 15301640271) (lf 647199) (lf 647199)) (lf 8707709976289488437388) (lf 52232775720983) (lf 3178761)) (node (lf 118209782161559) (lf 855785096552431766) (lf 52232909938719) (lf 3408215)) (node (lf 14966579355) (lf 69823216672815) (lf 57731273498665) (lf 10470227992)) (node (lf 100616656707747) (lf 14564237449) (lf 1007715) (lf 102266661453876))))) (node (node (node (node (node (lf 1204357) (lf 116560312827956) (lf 1204357) (lf 1204357)) (lf 127005338427555) (lf 1044953874766020744) (lf 679987)) (node (node (lf 1433745) (lf 2064591) (lf 1433745) (lf 1433745)) (lf 4228243495) (lf 103367511432038389123694614) (lf 3244303)) (node (lf 7896026205551422750854) (lf 104465886920854) (lf 140202833862871) (lf 3318163)) (node (lf 35736342749209) (lf 140200686117051) (lf 128108608659625) (lf 102264782405656))) (node (node (node (lf 13221568645) (lf 126456051843126) (lf 13221568645) (lf 13221568645)) (lf 92919941079177) (lf 6241755205) (lf 7986798647)) (node (node (lf 10805715081) (lf 16913268832) (lf 10805715081) (lf 10805715081)) (lf 35737416605713) (lf 123709622509781) (lf 3408169)) (node (lf 7969714099905612644488) (lf 94905178124558541550665770) (lf 123710025212121) (lf 3244399)) (node (lf 106113677893777) (lf 9371806279240076607646) (lf 59930162339885) (lf 12215091254))) (node (node (node (lf 1122313) (lf 13893107776) (lf 1122313) (lf 1122313)) (lf 58827831877675) (lf 909391) (lf 2089087)) (node (lf 86321931657363) (lf 11879653521) (lf 14832853147) (lf 3522871)) (node (lf 121506840682651) (lf 106115557187741) (lf 57731139264549) (lf 10200743943)) (node (lf 29140078370853) (lf 869299194305052832) (lf 16040943847) (lf 102265856147496))) (node (node (node (lf 1207006482650996740) (lf 15435874371) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 59927477755949) (lf 5704933395) (lf 8658083905)) (node (lf 30238247673875) (lf 846777897163456660) (lf 123709890863261) (lf 3227975)) (node (lf 6375612447) (lf 35738356244535) (lf 108203214782563847118569510) (lf 14362402902)) (node (lf 125905692565637) (lf 13758931077) (lf 15906513073) (lf 13087637548)))) (node (node (node (node (lf 1335431) (lf 126455917625396) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 876623) (lf 2072757)) (node (node (lf 1433759) (lf 123159530176596) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 122060287959190) (lf 3211543)) (node (lf 10330573015638421454868) (lf 106115288719529) (lf 122610245099679) (lf 3375461)) (node (lf 53330676293649) (lf 140200686117039) (lf 1908965) (lf 10201194520))) (node (node (node (lf 11074183301) (lf 13087752250) (lf 11074183301) (lf 11074183301)) (lf 128105521160359) (lf 14832771277) (lf 8590901352)) (node (node (lf 14027071633) (lf 139653278580836) (lf 14027071633) (lf 14027071633)) (lf 11879702701) (lf 123709622509721) (lf 3178801)) (node (lf 7969822190145161560200) (lf 104466222637226) (lf 123710025179297) (lf 3359091)) (node (lf 123705863905425) (lf 70922862583841) (lf 139104127639725) (lf 1278031))) (node (node (node (lf 9740061023700435124228) (lf 125357211287616) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 102815948431523) (lf 1958095) (lf 115457138711704186634747966)) (node (lf 117108525670547) (lf 3959857203) (lf 53332555817045) (lf 3350935)) (node (lf 121506572181645) (lf 139100906021021) (lf 13134568226422340206628) (lf 11543830572)) (node (lf 29140078338053) (lf 581699) (lf 16040911023) (lf 13892911144))) (node (node (node (lf 112710479126669) (lf 17047249022) (lf 112710479126669) (lf 112710479126669)) (lf 103915460059301) (lf 12544182333624451366932) (lf 3195139)) (node (lf 47832447000599) (lf 11437512784544503578662) (lf 139103053717661) (lf 3342667)) (node (lf 86441664369572614550798358) (lf 35738356211743) (lf 130857454854310) (lf 15301927012)) (node (lf 56627600613411) (lf 8412670172895966150788) (lf 130857723101360) (lf 117659287601196)))) (node (node (node (node (lf 873787397950718084) (lf 105565330604086) (lf 873787397950718084) (lf 873787397950718084)) (lf 57727112241161) (lf 1794253) (lf 138553767657652)) (node (node (lf 1140957193) (lf 139652204838996) (lf 1140957193) (lf 1140957193)) (lf 16040452267) (lf 5973401685) (lf 3522841)) (node (lf 101715631349911) (lf 106115288703129) (lf 9371954918371161129118) (lf 3539301)) (node (lf 106113677910173) (lf 140200551866551) (lf 7449976939) (lf 123155503644696))) (node (node (node (lf 73735) (lf 117660227125306) (lf 73735) (lf 73735)) (lf 8560118009301034123428) (lf 13758931085) (lf 8523833451)) (node (lf 1812127763) (lf 106114751766697) (lf 14564368537) (lf 3473717)) (node (lf 102815008792731) (lf 104466155389082) (lf 1013431976714698912) (lf 3449251)) (node (lf 8264866511433774596240) (lf 11806492703664705503264) (lf 16980484301) (lf 15033663584))) (node (node (node (lf 10268778629) (lf 1597519) (lf 10268778629) (lf 10268778629)) (lf 129205167022243) (lf 123709085556881) (lf 115457101795695841518534718)) (node (lf 99516071190661) (lf 3959840803) (lf 123709890977949) (lf 3522881)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 130307497435301) (lf 12483354682)) (node (lf 125905424130211) (lf 1630403) (lf 140203773452463) (lf 125355600674856))) (node (node (node (lf 918828891648401540) (lf 14362992726) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488486564) (lf 1761367) (lf 3482023)) (node (lf 118207768879251) (lf 105015777091751) (lf 9298154428528259072156) (lf 3490133)) (node (lf 14966595743) (lf 69823216705591) (lf 130857387475110) (lf 2064519)) (node (lf 56628540203047) (lf 8486466157489704943750) (lf 974947) (lf 16912842796)))) (node (node (node (node (lf 4630585349) (lf 116560447045686) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331929636) (lf 1794243) (lf 974903)) (node (node (lf 9731940489) (lf 16913186902) (lf 9731940489) (lf 9731940489)) (lf 1450033) (lf 6510288981) (lf 3440927)) (node (lf 119307280490633) (lf 833265998702641304) (lf 53332690018337) (lf 3457383)) (node (lf 123708011454623) (lf 140200551833759) (lf 16040943787) (lf 139648178307096))) (node (node (node (lf 1122439) (lf 16912957498) (lf 1122439) (lf 1122439)) (lf 8560118009301034107016) (lf 8707854109071898083468) (lf 8255135803)) (node (lf 1220629) (lf 12953460909) (lf 6241869851) (lf 3408183)) (node (lf 120409073885339) (lf 33539064504365) (lf 7181475939) (lf 3359103)) (node (lf 11476983971) (lf 106115557171377) (lf 9298226494919463764140) (lf 17046929534))) (node (node (node (lf 11342585993) (lf 14362894422) (lf 11342585993) (lf 11342585993)) (lf 1053944579064422562) (lf 1712273) (lf 17114579134)) (node (lf 117108525670533) (lf 1387137825643986964) (lf 123709890928845) (lf 3227973)) (node (lf 1302559) (lf 139100905906333) (lf 61029942616103) (lf 1695879)) (node (lf 125905692598437) (lf 11953868503918561476612) (lf 16040960177) (lf 98967589650476))) (node (node (node (lf 647215) (lf 15302516836) (lf 647215) (lf 647215)) (lf 3288719403) (lf 52232641470487) (lf 3227913)) (node (lf 118209782145171) (lf 104465954168998) (lf 105784551419033653416149022) (lf 3490135)) (node (lf 12819095703) (lf 69823216672799) (lf 7047274537) (lf 92369177608216)) (node (lf 127004935774371) (lf 1044953874766020804) (lf 1007699) (lf 105565196386356))))) (node (node (node (node (node (lf 1335429) (lf 117659824472116) (lf 1335429) (lf 1335429)) (lf 127005875298467) (lf 1044953874766004360) (lf 13651140118577370775602)) (node (node (lf 1695889) (lf 17046683727) (lf 1695889) (lf 1695889)) (lf 7449468967) (lf 122609976533143) (lf 3260687)) (node (lf 1253401) (lf 106115288719541) (lf 123710025162911) (lf 3490145)) (node (lf 53330676293663) (lf 106115691372719) (lf 1908967) (lf 105563317338136))) (node (node (node (lf 10000375941) (lf 16912924726) (lf 10000375941) (lf 10000375941)) (lf 128104447402149) (lf 7315497029) (lf 7986667575)) (node (node (lf 11879456905) (lf 139653010145376) (lf 11879456905) (lf 11879456905)) (lf 11215841098488869093392) (lf 14564384981) (lf 3457321)) (node (lf 7969822190145161576596) (lf 94905178124558541550665754) (lf 123710025212113) (lf 3285391)) (node (lf 123705863938193) (lf 1581121) (lf 15906726117) (lf 12483526714))) (node (node (node (lf 22541666164741) (lf 116561118134336) (lf 22541666164741) (lf 22541666164741)) (lf 96218878664867) (lf 1712335) (lf 70927023824959)) (node (lf 99516071190675) (lf 12953460881) (lf 14967070875) (lf 3359035)) (node (lf 86322065875085) (lf 139101174472891) (lf 59930430971973) (lf 10201653272)) (node (lf 55528357437477) (lf 869299194036617376) (lf 17114718443) (lf 105564391079976))) (node (node (node (lf 86321394720901) (lf 15436636262) (lf 86321394720901) (lf 86321394720901)) (lf 90673421238057828838834188) (lf 1744981) (lf 70927023611969)) (node (lf 47830433718291) (lf 1499191) (lf 139103322218653) (lf 3195211)) (node (lf 2080595991) (lf 35738356244527) (lf 108203214782563297027211302) (lf 15033171975)) (node (lf 8412526037914533249156) (lf 15369674949) (lf 130857723298000) (lf 11543371820)))) (node (node (node (node (lf 1335443) (lf 16912908340) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 12175328519692063703106) (lf 1876181)) (node (node (lf 1695919) (lf 125358553464916) (lf 1695919) (lf 1695919)) (lf 16040468655) (lf 118761685827734) (lf 3375385)) (node (lf 10330573011789929414664) (lf 106115288719513) (lf 140202699612319) (lf 3391845)) (node (lf 10625756950164884619280) (lf 140200686117023) (lf 15638241449) (lf 13892780056))) (node (node (node (lf 13221666949) (lf 12482895930) (lf 13221666949) (lf 13221666949)) (lf 97318121808009) (lf 15906513101) (lf 8590901336)) (node (node (lf 14027202705) (lf 16913317990) (lf 14027202705) (lf 14027202705)) (lf 106114751783081) (lf 14564384921) (lf 3375413)) (node (lf 1269787) (lf 104466222637210) (lf 1013431976714764496) (lf 3473779)) (node (lf 123708011454617) (lf 70922862567457) (lf 16980484325) (lf 1695900))) (node (node (node (lf 84122371432581) (lf 126456722931776) (lf 84122371432581) (lf 84122371432581)) (lf 129204227498147) (lf 15101206733) (lf 115457138711704186634616894)) (node (lf 86321931657349) (lf 3959873587) (lf 1567305453124927564) (lf 3375425)) (node (lf 121508719730837) (lf 106115557138605) (lf 13134550210374361710628) (lf 12080701492)) (node (lf 55528894341157) (lf 680003) (lf 17114718383) (lf 116559507521576))) (node (node (node (lf 95118293049477) (lf 14227767375) (lf 95118293049477) (lf 95118293049477)) (lf 130303739125925) (lf 12544200349672429617172) (lf 3285391)) (node (lf 47832447049751) (lf 11437512784544503578646) (lf 139103053652125) (lf 3457357)) (node (lf 10805829787) (lf 69823350956087) (lf 1071984270166769830) (lf 15435874311)) (node (lf 56628003282983) (lf 1630279) (lf 130857454665904) (lf 123156845821996)))) (node (node (node (node (lf 872488965) (lf 13087719478) (lf 872488965) (lf 872488965)) (lf 57727112224777) (lf 1925325) (lf 1040503)) (node (node (lf 2214731785) (lf 123159664394326) (lf 2214731785) (lf 2214731785)) (lf 12819226791) (lf 48934106603545) (lf 3195163)) (node (lf 101715094462601) (lf 101716973658265) (lf 9371950412022486253726) (lf 3359079)) (node (lf 123705863954589) (lf 140200551866543) (lf 7315742763) (lf 125354526933016))) (node (node (node (lf 188423) (lf 123157785346106) (lf 188423) (lf 188423)) (lf 8560081976655523119240) (lf 15906611405) (lf 8523833435)) (node (lf 10134659219) (lf 97318390276241) (lf 15101272217) (lf 3506485)) (node (lf 120407194837147) (lf 1548349) (lf 1013431976446263456) (lf 3187075)) (node (lf 2886000675) (lf 11806492703664571285536) (lf 16980484269) (lf 15302099044))) (node (node (node (lf 11342520453) (lf 14227767363) (lf 11342520453) (lf 11342520453)) (lf 837765199746654370) (lf 14027432081) (lf 140203773386943)) (node (lf 117108257235077) (lf 1482805) (lf 139103053766869) (lf 3547567)) (node (lf 8117414157133615939724) (lf 139101174472877) (lf 1062977070777794724) (lf 12886007872)) (node (lf 99517413499043) (lf 1613893) (lf 9372022478413690945710) (lf 126455112319016))) (node (node (node (lf 918828892453707908) (lf 15033172047) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488486540) (lf 52232775721043) (lf 3514795)) (node (lf 100615985504407) (lf 101717107859607) (lf 1826911) (lf 3539285)) (node (lf 10671579287) (lf 69823216705583) (lf 1908841) (lf 17046683655)) (node (lf 88859811084653856798556166) (lf 14564335813) (lf 974931) (lf 139649520484396)))) (node (node (node (node (lf 2483200005) (lf 117659958689846) (lf 2483200005) (lf 2483200005)) (lf 10920940888539839889416) (lf 1925315) (lf 8523800679)) (node (node (lf 10805715085) (lf 139652339056726) (lf 10805715085) (lf 10805715085)) (lf 35737416622125) (lf 53332287332377) (lf 3178785)) (node (lf 119309428007061) (lf 864792845361676440) (lf 53332555800609) (lf 3539303)) (node (lf 88521223381137) (lf 7084410014100092207262) (lf 130857723322538) (lf 11275567144))) (node (node (node (lf 1237127) (lf 139650460008506) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 663631) (lf 16980484317)) (node (lf 29138736029701) (lf 11879686289) (lf 6376087579) (lf 3424567)) (node (lf 120409073868947) (lf 35738221977645) (lf 106993846205060452603936802) (lf 3383707)) (node (lf 93469629776035) (lf 7121298999747529801888) (lf 1957999) (lf 94569274638376))) (node (node (node (lf 11342651529) (lf 15033983072) (lf 11342651529) (lf 11342651529)) (lf 1417261) (lf 15101206673) (lf 140203706269886)) (node (lf 7822230218758660702340) (lf 1387141674136010772) (lf 139103322218709) (lf 3342661)) (node (lf 2214846491) (lf 7084401006900703232156) (lf 108203214782563847118798918) (lf 14227767303)) (node (lf 99517145063557) (lf 11953940565910645915652) (lf 16040927441) (lf 100067101294636))) (node (node (node (lf 9961593105864873607174) (lf 15435874383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 103367511432038939215151174) (lf 3178765)) (node (lf 118209782210711) (lf 104465954168982) (lf 123710025195735) (lf 3539287)) (node (lf 14966579351) (lf 106115691405495) (lf 7047258153) (lf 94568200896536)) (node (lf 100617059377319) (lf 972891882010476680) (lf 1007667) (lf 13087703092))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22d644584991119 0x7c42b0860305d9 0x107e20f8014916f 0x8ea45cc1bb04b2) (w 0x24245dc5890406 0x18c245ec1a7032e 0x1cdc35648bf8aee 0xa9e03f82a70d02)) (q (w 0x242356c73b0d61 0x15e431648c188be 0x117c16285ee9187 0x19ce33986b2918b) (w 0x108a359c4950c61 0x1bca463c4d309c6 0x19e436a46f38e76 0x232616582da8dab))) (q (q (w 0x1ad4388c72b0e21 0x19b439c86829197 0x18c2466c00100fe 0x1cfc35d48cf893a) (w 0x234e17686cf11a3 0x1c3438bc73f0e2d 0x71c0f8854d0ac2 0x18c246ac6250a76)) (q (w 0x186431648d78926 0x236e22f853491b3 0x9ec13b81bb04b9 0x19de33b86f491bb) (w 0x8ea37ac1c905b1 0x14d246fc2c500b2 0x6c404848e189aa 0x242472c19d11c7)))) (q (q (q (w 0x6f410748e7834a 0x23ae0e782d891d3 0xb62476c06b0161 0x19c434548ef838a) (w 0x1ac13d467180fe 0x158430182f08d17 0x4d419748f18c4a 0x1a0439b867a91e7)) (q (w 0x181a026c07f009a 0x6b4048467b8e5a 0x23d633b86b68e5b 0x1a4247bc38b0cb9) (w 0x43c358c6b10e76 0x1ae633c86b891f3 0x23ee27284d50845 0xafc13d80a30be1))) (q (q (w 0x7c42b048fd8b66 0x1afe39a86be91ff 0x2e408049018e82 0x1cfc39e490382ee) (w 0x1b1633c86c48e7b 0x1c1a38dc7350e35 0x234c1d847078e12 0x5f4081473586de)) (q (w 0x1b9a469c2fd0602 0x1fc20786830e72 0x1aec39f868e920b 0x502483c10d0d77) (w 0xb0c2f7490982f6 0x183430988929217 0x243e16185e8921b 0x244625b81af0255))))) (q (q (q (q (w 0x20b641687550029 0x14e2489c4930c5d 0x21c4048491588b2 0x125431749178ec2) (w 0x246e22c84049233 0x18b242cc8590029 0x247e2bc891d8cd2 0x248625a80c90251)) (q (w 0x8da491c6ad0da1 0x1f8a492c1dd0b22 0x1a5a493c2b90586 0x1a3634686978e72) (w 0x17c2494c3f30ae1 0x1184236492b88b2 0xfb2497c495125b 0x24c620284030856))) (q (q (w 0x8f411d81b903d1 0x1c3e39d870e9267 0x1aaa39dc2af0121 0x112420246ab8e56) (w 0x7fc11d4935888e 0xe1c17d4937855e 0x24ee0b980909273 0x7ec17d493d851a)) (q (w 0x24e60ff8938927f 0x153a4a0c3830121 0xf5420149439196 0x251e00a894587a6) (w 0x153a4a4c38b0cb5 0xb724a5c53b0af2 0x7ec180494d8596 0xf240b983c0929f)))) (q (q (q (w 0x17ac2aa840692a3 0xfcc247495388b2 0x8f414c895292ab 0x112404882b10476) (w 0x196a4a9c459080a 0x80c11c49578b96 0x256e1ce82fe92b3 0x25760ec82b90479)) (q (w 0x257e15c85b70be1 0xeda4b0c61d0c59 0x75411c49639246 0x259e149809092cb) (w 0x8ea4b4c33f0fe9 0x23d4236496b8562 0x25be0ff809092db 0x8f24b8c37f05fd))) (q (q (w 0x2424b9c23b0372 0xf0c4bac38d071e 0xcfc19c87e092ef 0x25ee30d862e92f3) (w 0x25f622c84b70a71 0x18ba4bfc4e70346 0x34c09249818932 0x26161ca82fe9307)) (q (w 0xcbc199817312cd 0x261e33287bc92cf 0x18ba4a0c3811281 0xd8c19749898cd2) (w 0x263612683329317 0x214a4c7c49d0c5d 0x141432e499186ea 0x265622c85309327)))))) (q (q (q (q (q (w 0x2424cbc2c3077d 0x1f7a4ccc3970732 0x18ba4cdc813067a 0x164c11d499d8c3a) (w 0x268619d883c933f 0x12424d1c3910659 0xd643bd49a587e6 0x26a614b823a934f)) (q (w 0xcba4d1c2491345 0x2444d5c1350726 0x6bc1e449ad9346 0x188c1ba82ee935f) (w 0xa64147823a9363 0x6840d1884a9367 0x173c15885ee936b 0x26e646582d8936f))) (q (q (w 0x18e419249bb8a9e 0x194c2f98650937b 0x194623084808be7 0x194e0bd84c70a29) (w 0x15324dfc58b07e9 0xce416c49c18a76 0x3ec4aa49c3859a 0x1ee43d987a5138b)) (q (w 0x186430d861d0926 0x1dea4e3c62d0c66 0x271e4e386330946 0xa3e055828f0121) (w 0x14cc29781731181 0x19742e785c7118e 0x1eac3a487bb0cb2 0x230628284930f5e)))) (q (q (q (w 0x1eea4e4c45d0121 0x12744e5c7b10c16 0x242460c8c10f6a 0x272a4e6c2c70566) (w 0x23043d989cb892a 0x116429748c18c62 0x11640d78536939f 0x274624984a10ef6)) (q (w 0x27443d884df139d 0x121c1ff49cf8926 0x2746013802b024a 0x79c092800f01c1) (w 0xffc13a84870c1a 0x274403b83ed06ae 0x164c048805b0162 0x17c42ce85c90b1a))) (q (q (w 0x1ecc28389cd0bda 0x138c3d885a9092a 0x6bc29c84df118e 0x124c3d787ab0e92) (w 0x1ec2243c459139e 0x1dec25089cf8c16 0x1ea43da87bb090e 0x23043de86650cc6)) (q (w 0x1962243c62d0c62 0x1ef4460c5050b96 0x1ecc30c87b90c2e 0x255a4e8c4870c36) (w 0x19a43d489d38716 0x1e944e887b5138e 0x186430e87bd0f72 0x1e92243c4870c2e))))) (q (q (q (q (w 0x18743de87b913a6 0x17ba4e3c6170c32 0x2444e689d188ba 0x1ebc3a4838d071e) (w 0x1eda4eac65b0aee 0x1ee42bc89d78c12 0x273a4eac9d50b96 0x1ef4331862f093a)) (q (w 0x1eec4e3848713aa 0x273e1f9856a938f 0x1ee43d989d58b96 0x185c30c861b0f7a) (w 0xfa420149d98aee 0x15fc3db49db80aa 0x15c40fe879f0c1e 0x255407a89db002a))) (q (q (w 0x15dc3d5874907e6 0x15e430787b693bb 0x1dec3d989dd0f72 0x127425184990f62) (w 0x19a44ec862f0926 0x271e24389c70f52 0x1eea4eec2030ae1 0x157432649df8b5e)) (q (w 0x278615880908abb 0x254a4f1c1ad0be2 0x14dc02f81ad022a 0x11643a4848d01f2) (w 0x278c27a8538822b 0x154c08a850709fe 0x1ebc30787490c12 0x116402f840707c6)))) (q (q (q (w 0x12843bd85770f6a 0x1e7c249860f0f62 0x4562bc87b70afa 0x12541fe83e70f61) (w 0x116408a87b307ea 0x1d243dc85790f6e 0x1ed42bb87af0f56 0x16a43dd41158926)) (q (w 0xb6227ac5c50bce 0x140432c45538382 0x2424f1c5cb12a7 0x13fc24449e581ee) (w 0x1dec02f879e93cf 0x1ec43db84a10afe 0x15aa4f4c3e107c6 0x27a421189eb8b8a))) (q (q (w 0x11641fe840513ce 0x4544e587b307e6 0x15dc3d787ab0926 0x185c31741158f6a) (w 0x27a62d485e69397 0x13d6243857709e9 0xb0c2e389870f51 0x18bc2d385f10bce)) (q (w 0x15e430c879f0f6e 0x15dc27a87b90afa 0x4543da8459090e 0x238a27ac487138e) (w 0x231c297853902ea 0x1ef433287bb0f52 0x1eac3a485cd0b96 0x277c3db48e38f5e))))))) (q (q (q (q (q (q (w 0x166447187b90af2 0x238e2bb85ef0be2 0x231c2d485c50bcd 0x15f429c87b90f76) (w 0xb0c4e6879f033a 0x15dc3d787ab0e92 0x277e2e389e8930f 0xa3c21185b50bcd)) (q (w 0x14bc29c85090a02 0x1eec3de89df118e 0x238c4c387a90cca 0x1d2422c89d90c5e) (w 0x1ed42bb87af0f56 0x238e24389c7022a 0x196c32c81810121 0x11644db85cb118a))) (q (q (w 0x15fc2bc879f0f72 0x1ebc3a486090f6e 0x121c4e387b50aee 0x10042b48236930f) (w 0x2c403b802b0052 0x140c296809100ba 0x14d24ecc7af0e92 0x16d421189d911ca)) (q (w 0xb0c2f785f10b9a 0x15e43cf87b912be 0x231c2bb87490afe 0x275c22c87ab0f5e) (w 0x261c3de86650f52 0x12ac3d9861b0c5e 0x271c08a87b511c6 0x4563dd84f5090e)))) (q (q (q (w 0x185c243c6650c5d 0x231e282865889eb 0x5d4471c0ab0121 0xb0418c83c6930f) (w 0x1cfc37c49c78356 0x275e06182de8df3 0x1cd6165833f0e69 0x27662bd81f10439)) (q (w 0x27b601b803905e1 0xf041e4838f11cd 0x7c417648e786aa 0x160c2b849ef8c4a) (w 0x3ec18049f187e6 0x1cb60cd872c93e7 0x9e24fac2cd11dd 0x27d24fbc34b04a2))) (q (q (w 0x1c2434949f5867a 0x27e60bb81428d27 0x1baa4fdc07104f5 0xec2337c40f0cde) (w 0x7ec17e46eb8676 0x27fe2c985f093fb 0x17c2500c1130465 0x10ec0ad4a038586)) (q (w 0x28161ac81a10c86 0x25ea503c989114d 0x250c4e14a09892a 0x282e061846c9287) (w 0x283607d831105fd 0x22c2507c35d0c85 0x3ec17f4a118c32 0x27e605c89f89427))))) (q (q (q (q (w 0x285624f818b0219 0x43250bc0450441 0x3ec247451b8a36 0x1a9638786a49433) (w 0x103a50dc61d0c61 0x187441446e98dd2 0x287e30d8630943b 0x96a510c20305f9)) (q (w 0x15e43184a238512 0x289e2dd89fa944b 0x50a33ac6750d4d 0x14ec2af46a782f6) (w 0x1a0e341807e9453 0x24233cc6790d29 0xbba34ac2bb0556 0x234a515c0ed0c4e))) (q (q (w 0x181423548d383f6 0x28be0e4894c945b 0x28c607480e51199 0x100a519c5fd08d5) (w 0x30c0884a3580be 0x28e61a882e4946f 0xc0417f82971275 0x28ee16582f09277)) (q (w 0x28f6166833905b5 0x28fe08886b105b5 0x15ec4ec86a50a99 0x30c51f4a418a76) (w 0x1bb42074a43893e 0x1ce21c80728ddb 0xb6c21cc8f508d5 0x291615a83c091eb)))) (q (q (q (w 0x15aa49cc30d1271 0x1ccc33e4a478b96 0x292602f823a8cfb 0x1b72525c36305d9) (w 0x19ac00046dd8e66 0x67c0ad466b8e6e 0x161c2b64a4d80d6 0x17411d4a4f8b96)) (q (w 0x17342b64a51858a 0x9340df4a538402 0x295e2ce825894ab 0xf1a52cc7550121) (w 0x12ac29b4a5b8586 0x17e42fb88f494bb 0x8042ea856c94bf 0x120e230848294c3))) (q (q (w 0x17ba531c49d0c65 0x4aa532c44d088e 0xe740484a6781f6 0xb0439d4a698736) (w 0x29ae30c86308e77 0xff2536c58d0bcd 0x1e7a537c3d307aa 0x209247dc7c911f6)) (q (w 0xb2c4774a718c3a 0x73c0e287d491df 0x29d61a287a494e7 0x29de1c483870121) (w 0x29e6218842d07f9 0x284253dc05f0255 0x130c2444a118c2e 0x29fe0be809094fb)))))) (q (q (q (q (q (w 0x108a540c02d01c1 0x17bc2f884370b32 0xbf407b896e9507 0x1184235496f85fe) (w 0x2a1e07a848c950b 0x1874544c57f0c61 0x2a3618c83c89517 0x23944ba85cf0cbd)) (q (w 0x17b2547c5290362 0x17ba548c5c70b56 0xf12549c5870b96 0xd8c1e24a95870a) (w 0xfb61e983ec952f 0x542537ca6f1505 0x11744764a8380d6 0x186c30e881e91db))) (q (q (w 0x127424a88969533 0x2a7616589ee9537 0x2a7e15e83550789 0x1e52550c1c90fe1) (w 0x2872551c49d0942 0x2a963178a1d8c2e 0x2a9e15e81a511d9 0x1a1a554caa30c5d)) (q (w 0x111c29b46878e4e 0x20c1d247278896 0x7742ab4aab810a 0x1cdc34f4aad8b66) (w 0x2f4092469f8d02 0x1a7e34f807e955f 0x2732558c5cb0bd1 0xe141a28ab391e6)))) (q (q (q (w 0x2ade2d085ec956b 0x17a255cc4a10c5d 0xe1432f4abb917e 0xd1455a8a94957b) (w 0x17dc21c82dc952b 0x10e6061862f0bf2 0xd2455ac2510659 0x29664188a58957f)) (q (w 0x24401f804105f5 0x2b0e07d848a9583 0xc12562c5cf0bd9 0x10e2563c03f0082) (w 0x28b416d44398942 0x2b26261865c945b 0x1e4a565c0ff05fd 0x18ca566c4950942))) (q (q (w 0x12dc4ca4acf8aee 0x1b9c39c8722932b 0x14c2207c40f0b82 0x18744c746e788b6) (w 0x23b602d88ec8e47 0x242568c24d0659 0x19ea569c2bf055a 0x12844ce467b8e7e)) (q (w 0x1164255852e95ab 0x14d256cc50515af 0x2ac49e4adb88b2 0x1b1e39f86c6927b) (w 0x2b76193873f8d5e 0x1cfe193873f05b1 0x1b2a56fc57f0c59 0x12744e546cb8dae))))) (q (q (q (q (w 0x6336800095c3 0x28d2336c68700fd 0x3b4240468787e6 0xe2c1e34a3588c2) (w 0x158629d856095c7 0x194a481c03f1205 0xa5452b46538896 0x175e22685d694af)) (q (w 0x144a1fac3d507e9 0x112c28b45138896 0x145622585148a2f 0x83a45aca9b1169) (w 0x104105420f8082 0x836020820c8417 0x402474c29111d1 0xfc0824101807e))) (q (q (w 0x40e01f8102820b 0x261a030c03d00c1 0x113414749878896 0x19861ca8660851f) (w 0x3c2529c58914a5 0xec1f840f1806e 0x12e01a804a87e3 0xf721efc3cb07bd)) (q (w 0x110c27e43dd8796 0x170622285c089fb 0x14fa2e1c4450b85 0xe40fb43d187a2) (w 0x14fe186893683ef 0x26fa49bc2cf1361 0x15e44e049b187aa 0x27062d689f6937f)))) (q (q (q (w 0x25f24edc4b513b5 0x1f3447d497d835e 0x27de2c98a5091f7 0x281248fc619123d) (w 0x128451b4a0589de 0x28d624b8a34946f 0x2352026c0350099 0x251449848d58af6)) (q (w 0x251624a8a1e9263 0x1cd2207c445081d 0xdc51847358c46 0x28c65328a6e943f) (w 0x1fa4b7c31112dd 0x1a0403f46858d0a 0x1fe344807e8d03 0x10a20b6c69d02d9))) (q (q (w 0x1c2c1e844298dde 0x1a26398860687a3 0x1c72303c72f0c0d 0x1cac214469d8e56) (w 0x1bbe38486fc8853 0x1b82354c6d70d51 0x1cdc39046d78e6e 0x1a0639b86808dc3)) (q (w 0x236dc7390db5 0x1ccc37240018e72 0x1a8639986a08dcb 0x1fa1e8c73307a1) (w 0x1b3434d407f8e0a 0xf4e1e980148d37 0x52209c4130029 0x107400a43d587aa)))))))) (q (q (q (q (q (q (q (w 0x1b3642a8014883b 0x5237ec7e50029 0x21b400a47058f92 0x1c2e43180148e13) (w 0x5238ec7ab0029 0x217400a472190ce 0x1cbe3ff80148e57 0x52398c8410029)) (q (w 0x1e2c00a4733902e 0x1ce643580148e6f 0x108a00ac85f0029 0x2421140118022) (w 0x4e00984228013 0xfc2211c7590845 0xfd21f8c441079a 0x10447443f58892))) (q (q (w 0xf5602183d48eb3 0x108a366c75b0d99 0x11244d844238eba 0x1bf63a686fc8eb7) (w 0x1c22382c74b0e09 0x1db438547098ef2 0x1c763a4871c8e17 0x1caa390c7710e41)) (q (w 0x1d8442c472b8eca 0x1cbe3a7872e8e93 0x1cca398c7570e61 0x1d1c39b47338ea6) (w 0x1ce63ba87388e6f 0x28d200ac7690029 0xd244d6474d8c4e 0x4c00481e68ebb)))) (q (q (q (w 0x9dc13985ab0b66 0x1e2e00887488ec3 0x21c412682510012 0x107609f841c8f57) (w 0xbba3e4c2cb05d9 0x14405847e58596 0x205e1ca832c8fff 0x2c220ec41d065d)) (q (w 0xcd2420c05b08ba 0x126443a4855872a 0x229c24c889e90b3 0x217e35686bc90bb) (w 0x218e16587e505b6 0x219e00a84a30e6d 0x21ae3ce84a3114d 0x21b641084a30f05))) (q (q (w 0x23a639b849b0e55 0x4242cc85910f1 0x3dc17f49ad956a 0xd0c18783bf0d2a) (w 0x38c55749b186fe 0x29461a4868a946b 0x8d2537c45f0be1 0x9ca08dc2370236)) (q (w 0x412557c34900d6 0x1f4a082c1770172 0x15aa572c8a10afe 0x188c1764ae78ba2) (w 0xd8c27b865c95d3 0x1e2a575ca2b0e9a 0x4438e478b8026 0x444164aed8026))))) (q (q (q (q (w 0xa843754aef8026 0x2bc603182688dd7 0x3c6099868d01e1 0x1a3600880130df9) (w 0x56c0ab80cb0285 0x2bd6071893695e7 0xb6a2e0c7290b81 0x240432647298186)) (q (w 0x44004873095ef 0x243974af98026 0x1c2a57dc0130022 0x243464afd8022) (w 0x2bfe3f485b50d1b 0xb72580c047043d 0x16dc3214b0390be 0x1322583c357160b))) (q (q (w 0x2bba584c1790302 0x146c2354aef8012 0x14ec2b1451b8e9a 0x1a4c33b851a9617) (w 0x127c35786b70df2 0x2c2a28dc0ed08c2 0x2c2e31281f10af6 0x1cca347c6f90d1d)) (q (w 0x206c00980090022 0x2c3e05b8102961b 0x2bea588c1c70a99 0x15ec2a64afb9006) (w 0x1a7435a4b138a76 0x2c5e49183b2962b 0x258e51e833912c5 0x2c6601b8035021d)))) (q (q (q (w 0x2bb2550c1c51541 0x248c1d84aed8012 0x28f41b58b169637 0x2be64228af8962f) (w 0xf241e183890d29 0xb743028a0a963b 0x1c5438986b90cee 0x243c546058a9e)) (q (w 0xde61bc864e8e27 0x133623184cd08d5 0x2c723c5c3891399 0x443824b1d86ae) (w 0x193a58fc0090026 0xce458b4b2186d6 0x2c7e3e68b1e962f 0xde631c84f906f1))) (q (q (w 0x193a0c8c69f0321 0x28f20b2c16302ca 0x12844e544f98186 0x2c9614e821c9647) (w 0x2c9e3378701099d 0x1096235842508d9 0x10fe21f84430a45 0x1baa291c57f0c65)) (q (w 0x109459346eb86d6 0x2ca630e87f8964f 0x1f742dd85ad15f5 0x2cb616687289657) (w 0x202a597c5af0fe1 0xd6408a4b318b5e 0x4c0048afc9667 0x14d257ec87d0b6a)))))) (q (q (q (q (q (w 0x16d457c4b3588a6 0x2bf62d78afc966f 0x18b259cc5b50c85 0x21c43894b3b8c2e) (w 0x2400887388e27 0xbba59ec8850026 0x1844455437386e6 0x18f421286ec967f)) (q (w 0x8825a0c5fd0c76 0xf0a023c0470396 0x1e2e18383c90f16 0xc9a3a8c9ed0ea1) (w 0xd3c3d0416782ce 0xb3c4f7434f86a2 0x2d0e103856c93db 0xdca5a2c5c70cb1))) (q (q (w 0xc9a1b9c2cf01d2 0xa0c10e415f82be 0x57c1d94287850e 0x14f4588415f86d2) (w 0x1a2e15d868a8a7b 0x14e25a3c3f3112d 0x227c5a4c4590956 0x27544124b4b914e)) (q (w 0x4524eac61d1532 0x125c542435186a2 0x24b624b892c950b 0x1cca5a6c0fd12a9) (w 0x1b0a5a7c7a501b6 0x1a6c3764b518dde 0xc9419385970266 0x82a2cbc327016a)))) (q (q (q (w 0x174c32d469b8532 0x1bb628284888ba7 0x25a9c49b0c61 0x2332168c2d105a6) (w 0x1a12073c0eb01ce 0xc0227dc6e909f6 0x168c29e48cd8616 0xbfc10489e48a7b)) (q (w 0x168e1878a7705fa 0x1b024f2c5ff0c99 0x11642034b558d3a 0x18160e4860496af) (w 0x18044b6c96d05b9 0x180e0e486050c06 0x1816165836f05dd 0x9624f0c2c513c1))) (q (q (w 0x2d443a64b59837a 0x4e41974b519456 0x2d6c568873896b7 0x6c00e896c96bb) (w 0xb740108a0a92db 0x44434886ad0de6 0x2d62010c0bf12da 0x248c59640bf8522)) (q (w 0x62c52141118766 0x4a40cf80e08d23 0x61c1d940e18256 0xd140a0418786da) (w 0x234a4b6c335065a 0x1a3c08648d38612 0x19ec3574a438902 0x180e061860296b3))))) (q (q (q (q (w 0x218a5afc23103cd 0x1aec0874b618186 0xb041e446bb85e2 0xb2c37a4b63834a) (w 0x30c28d87288deb 0x7245894b658596 0x2d9e31b89049627 0x2d9a5b4c46108fd)) (q (w 0x19fc0324b678c6a 0x241c3f240658d02 0x241e2e585748cff 0x9ec139859b04b9) (w 0x2db6022823a96d7 0x11ca5b7c17105fd 0x2bdc3e44b7181a6 0x15c42b581eb0b7e))) (q (q (w 0xfbc2474af78c46 0xbc42b180e316e7 0x43a5bac8d10e2e 0x23e439442138426) (w 0x125c07682cb0186 0x2dde15c85e891f3 0x18b25bcc2cb05b1 0x196a5bdc6190afa)) (q (w 0x2df62e586590302 0xa3a5bfc581148d 0xe2c1e183c116de 0x2dbe0d08a8c851f) (w 0x198c41f89751591 0x116422e8aef106e 0x2b26418875508a2 0x20ac4ba85c70cb5)))) (q (q (q (w 0x20dc3318669107e 0x20c43aa845908ba 0x20dc27387a69703 0x16a441f86430cc6) (w 0x2e0441e833713be 0x190c56485f093bf 0x2bbc26d87a69593 0x10dc2bb883113be)) (q (w 0x2a4c5be89c895df 0x60418683a49393 0x239456d83c50792 0x272441f8663106e) (w 0x20ec3e282c314a6 0x16bc41c85790afe 0xcdc418875515de 0x15fc30488388eab))) (q (q (w 0x277c56482c30f8a 0x1d563aa8577066e 0x15fc4bc895f0f89 0x182430688390ff6) (w 0x20ac334883708b2 0x18bc41e85770eaa 0x27c434d89ce8eab 0x277e0ca80908d37)) (q (w 0x273a564c3ef16d1 0x20fc2e58adb8aee 0x186c30b883b106a 0x15b23aac7550c32) (w 0x17144e74aef8b8a 0x277e0d289de9703 0x19a441f88c1106d 0x1542460c63309ea))))))) (q (q (q (q (q (q (w 0x230441a4b838392 0x18c430c861b1076 0x1a8635086849183 0x4b4094817113c1) (w 0x2e1618882030476 0x2e1e09681710251 0x4aa5c4c3111175 0x26025c5c31101ee)) (q (w 0x7ac11b4b8d8cd2 0x1bb61f986ec971f 0x1ab416d85f90c5d 0xc444ac4b918da2) (w 0x19ac36c83dc92b3 0x27341c689c88cd7 0x190a5c9cb7d12ae 0x2e5e2d08b958996))) (q (q (w 0xc641ab82b5135d 0x3ec254848e935f 0x2e6e07989209733 0x244181c0f70605) (w 0xc6416082af14ee 0x2e7e2fc8630973b 0xbc25d0c5930bd1 0x12b408042138426)) (q (w 0x1cac28284910912 0x2e8e008801307aa 0x6fe1498297037d 0x15ce2c583f30ae5) (w 0x2bb2471c16f11c5 0xf542b847af8f5e 0x8e2576c1e303aa 0x79a5d2c235014e)))) (q (q (q (w 0x4420f3c005001e 0x941f641118672 0x2e9e1038300804b 0x40a5d4c5010cb9) (w 0x18ec193410382ee 0x19b434c89050266 0x2eb602e823c9757 0x19625d7c5990bad)) (q (w 0x196a5d8c44d0896 0x2ed61c68bb38b9e 0xbf41e381ff13bd 0x7ac5b64bb78716) (w 0x2ee6149825896db 0x1eda5ddc43307d9 0x8f25dec70b0196 0x2e40814bbf83c6))) (q (q (w 0x203c19e87f48207 0x2f0e10183009783 0xadc02881db0479 0x7fc1cd82fc978b) (w 0x2f260818854978f 0x2f2e01f80410601 0x196c32c81810a25 0x2f3e0338150979b)) (q (w 0x277a5e8c4d50991 0x2f4e1e483c1071a 0x2ef25eac3950cb5 0xbf25dec7b701b6) (w 0x5625ebc30102fa 0x277a5ecc3490272 0x2f6e1e083c3055e 0x190a522c3571489))))) (q (q (q (q (w 0xbf25eec35909de 0x29da5efc1ff0722 0x24a25f0cbdb16c6 0xbf2494c2030b16) (w 0xe0412c4be386fe 0xd1c20e8be58666 0x4fc00780050842 0x10745dc833297cf)) (q (w 0x4fc00780050842 0xccc0dd8258827f 0x5140a0441d8702 0x9bc19780b1087a) (w 0xc4011826d04d6 0x190a034c069000a 0x1c22135c35d0b5a 0x9b644480130022))) (q (q (w 0xcca5dcc0a900c1 0x5144b34be984a2 0x2fae2618516828b 0xb2c0618b0305e1) (w 0x2fb625b8b569607 0x9b6444800904d9 0x1d6a1fac04307e9 0x1fa4346475b8086)) (q (w 0x2cbe2db8b2e8d1b 0x2bfa5c0c5871701 0xd543454aff8b6e 0x2f9e0058be68d17) (w 0x1a6a5c6c61b1719 0x161457645838b06 0x2bb625789c48d37 0x287249dcbcb1275)))) (q (q (q (w 0xd245ae49d593aa 0x234e00788d296bb 0x2f82335c3cb0cd5 0x110c27d4be1861a) (w 0x39e01b80e689f7 0x2e1245bc625116d 0x11342b74b858b12 0x10c2b74bef8892)) (q (w 0x2c09f4bf18082 0x275630c89d4827f 0x2eda469c00d11a5 0x1640914bb7861a) (w 0x73c3fb4bf38632 0x2fd62d085b70a9a 0x5625fbc13d0991 0x16ac59e4bf9827a))) (q (q (w 0x2c542b14bfb8b72 0x14ec31281f1145e 0x1816311860497fb 0x285a5fec57b17f9) (w 0xf5c2f88407053a 0x1c44589854f0b42 0x15ec29d81c90cea 0x29560e88a54942f)) (q (w 0x14ca0c7c69f031d 0xbfa34fc505095a 0x169c59e4bff861e 0x128c4e54c018b62) (w 0xa340538a7e9397 0x29fe01e83c90786 0x136c13b82511619 0xaf4583806f17ba)))))) (q (q (q (q (q (w 0xe0c4794c038b6e 0x16a45864383939a 0xcba602c4db11e7 0x16a4586813d17ca) (w 0x21043c14be58b6a 0x250433180670872 0x206c54a83c51052 0x208c0e7881d0ea6)) (q (w 0x512033c7f90fbe 0xe0c0334145834a 0x132c2738821028a 0x2f94321860b0c12) (w 0x1d4c40d8c030c1a 0x5e40a14067800e 0xb44ef8151153e 0x1bc13b827b0496))) (q (q (w 0x18343fc899b057a 0x190c5ee84db161a 0x19c00287531036 0x18343fc4145866e) (w 0x19c0a285b71336 0x92e4138145866e 0xcba1c1c59b0659 0x16dc4134be5827a)) (q (w 0x534016827b1807 0x8c42f44c07857a 0xf24586831d0b3a 0x32c41384db09de) (w 0x9ec0dd8733018a 0xaf40a5814d04ee 0x30120a6cc03180e 0x28445124231886e)))) (q (q (q (w 0x17142e3849d104a 0x208458688230b3e 0x136c27786090462 0x209a601c82709ce) (w 0x300e601881d09da 0xf12602c60d104d 0x96e12d8a230526 0x1274511c6631549)) (q (w 0x207441384e71042 0x17a2238c82908e2 0x297c55d4c078aee 0x196c0c0849d139a) (w 0x13b4410881d0cb2 0x166c2ce882709ce 0x11c454a899b04b6 0x5346018c050ff2))) (q (q (w 0x1d4c40d80bd0296 0x154c13d414b8996 0x3c36482570ce6 0x54409781430646) (w 0x204c2f682cd0146 0x6041c28975139a 0x196c4ef823f06c6 0x171c5da86590b3e)) (q (w 0x20720a6c7531036 0x198c50e84ed131e 0x18343fc814d1052 0x136c11884ef161a) (w 0x209c27388210296 0x53621c87828297 0x2a9211fc6630c5d 0x12743a9881b152a))))) (q (q (q (q (w 0x13b440e84e71042 0x148c3e1425b904e 0x96c4cd82bd16de 0x182441184cb029a) (w 0x2084276881d093a 0x18343fc814b09ce 0x16745d0425b904e 0x1f0c3ef82c304ea)) (q (w 0xc8e0e081c9039e 0x239c3458b5f0bd1 0x266c1278975139a 0x2a542cf865b0302) (w 0x20a42e38bb50cb2 0x1d4c40d825b0cc6 0xc8c0a581451042 0x18343fc86091046))) (q (q (w 0x13bc11884db161a 0x20a20a2c82709ce 0x277c0a68bb50cc6 0x208c19181450342) (w 0x207458687f90c12 0x13bc118860d1042 0x209c27384ed09b6 0x51626587531036)) (q (w 0x25d20a5c45d0bd9 0x5361e483c3058e 0x8c61c082530659 0x190a127c57f0c55) (w 0x2c3441382538b52 0x96e0a28155026e 0x1fe40e782cd0e7d 0x209c304860d1046)))) (q (q (q (w 0x20a4409824b0c72 0xf141b189751282 0x206c03a825b139a 0x4bc0ad87df0ea6) (w 0x209a125c14502aa 0x56c12dc43b17ba 0x1d2125c24b028a 0x5e40ab802704b6)) (q (w 0x92c0a289cd0786 0x96e1e4881b0ea6 0x1d4c40d8ab30789 0xe0609e81568647) (w 0x1d4c40d89410645 0x314065831c8647 0x2d3c067831c88e3 0x92c12d84710e66))) (q (q (w 0x4dc0ab425b8586 0x94c2da8b0d00ea 0x96c00388270c86 0x1d4c40d83c5139a) (w 0x9c03a4137828a 0x1b1c193812f02ae 0xb340e782dd0d5e 0x208c30687f91336)) (q (w 0x209c32185af0b6a 0xd8c4ba88290c72 0x2f41918813026e 0x5143a9881b0496) (w 0x198c31641378fbe 0x1f0c410857f0497 0x47c5b780a30a72 0x2f9c09e80df02ae))))))))) (q (q (q (q (q (q (q (q (w 0x191430b8aab00ce 0x4dc16383c9078a 0x182c2d788230c1a 0x94c32185b5161a) (w 0x2e4c4124067828a 0xb7c35a8711137e 0x19c4148a951336 0x208c30687f9039e)) (q (w 0x206c32185a10b5e 0x2f43ef81450ea6 0x12743154067904e 0x2aaa16fc57f04b7) (w 0x94c1e28b0d027a 0x5541638645104e 0x514033815b00da 0x1c444df4323826e))) (q (q (w 0x172c35a882508e3 0x266c166865905b2 0x208c26387f9039e 0x18242d08b0d0c1a) (w 0x1f7c0a2864304a6 0x2a5441388131052 0x55403683231052 0x206c09b806702b6)) (q (w 0x18aa033c1450ea6 0x2c1c41341378af2 0x17a2033c14500ce 0x288a0a2c5ef085e) (w 0x6a441081a110da 0x19c4ef8bb51052 0x1fe2033c7531036 0x30c2354323980a)))) (q (q (q (w 0x18ae5cf82dc8aa7 0x1a2e1a4813d1319 0x1d2364c37515d1 0x1cfe0aa8159013e) (w 0x1d8613b85b90ec1 0x21b62dd85ad0025 0xccc0df81790121 0x341a481d1155e)) (q (w 0x9c42cf41d1849a 0x1d741d181bf0536 0x25044cc833302f2 0xd24038806b0026) (w 0x6fe126800d0d16 0x1d82138c2cb1455 0x343458ad303a2 0xcb41998179037e))) (q (q (w 0x29520e8c24d0692 0x6fc56848e783fa 0x1c3c4a541bf8692 0x9e40eb81d0931b) (w 0x6fe12681bf0692 0x1a2c0df886d17f5 0x7463878b12837f 0x4320ebc621100d)) (q (w 0x15fc44742798d62 0x17e417546218f9e 0x72440642eb85e6 0x30c3cb42f39152) (w 0x5a4086468b911e 0x202c2bf87c090db 0x2f5c5ef80909337 0x2d8c4a08bda9447))))) (q (q (q (q (w 0x139c29a4a55868a 0x26e45894aa58352 0x232c4e149b98392 0xb4c07282f09197) (w 0x21c4250878e81cb 0x21c630c88c285a7 0x1eba557c58917dd 0x198c43c8aa5954a)) (q (w 0x2aee5d888889567 0x19943164b5f8cca 0x222430f8579173f 0x206c225844d0cc2) (w 0x1c5435c833f16f2 0x14ec0e785790a9a 0x222455988d88cc3 0x15e43308845157a))) (q (q (w 0x111c2258411089a 0x200a330c4190836 0x19862d086610c1a 0x113446cc5931215) (w 0x232c2a64ab3888e 0x232e29d81cf0af2 0x200a238c4710d69 0x22042d0860d1196)) (q (w 0x20c45598845155e 0x106420d8afd0cc2 0x1fa44428aaf1102 0xb2c1b78ae88cc3) (w 0x206c14e87349063 0x22042c4820314ca 0x7ac30b86651186 0x16f455d860d1006)))) (q (q (q (w 0x1fa420d84110a82 0x21f457e8c008e6b 0x198420c841b0e6a 0x1cd62c985ee8cc3) (w 0x113433088d91089 0x21d2330c7cd088e 0x111c39a48038912 0x197a43ac2b9089a)) (q (w 0x21d43e648cb8716 0x72410f46618cc2 0x1c9e0d787268f9b 0x221242ccac310b1) (w 0x15fc59d48758b5e 0x22142db82c891b3 0x21c223844d0bde 0x21e3308211011e))) (q (q (w 0x23e224844d0ad5 0x88424980451269 0x26fc38a86a90c62 0x71c04788810c32) (w 0x17bc14e82bd0fd2 0x15fc2d08447089a 0x198443a808710fa 0x112c22688ca810f)) (q (w 0x15dc1258878811f 0x42c3c742c98c3a 0x1aa439382eb043e 0x1c54324849311a2) (w 0x230c46a86310e1a 0x161c44081f1137e 0x18745d888890592 0x21f40e385771036)))))) (q (q (q (q (q (w 0x1c9c26f82d28593 0x198c24988790a5e 0x111c22588c30c62 0xb4e04788890c2e) (w 0xb2416985871101 0x106420d888515fe 0x21c2bb86610b42 0x185c55d42c990fa)) (q (w 0x1986250863085a7 0x161c4408b5f1185 0x2fea3f4c87d05a6 0x1fa4422487d8b6e) (w 0x21e43a80870592 0x1124225849310b1 0x23c44442c9959e 0x23e43c82c90cc6))) (q (q (w 0x23c39382d311ad 0x2a94442408f8aee 0x124c24d88028593 0x18c2224c4490896) (w 0x23c3c7844905a6 0x1b22047c8450aee 0x15dc1254449859e 0x206c5d888890c3a)) (q (w 0xb2443c408f811e 0x111c2258411011e 0x23e42284190836 0x1a12164c1f105d5) (w 0x2aea208c04b0cfa 0x190a169c2d3173e 0x106e2738419869a 0x23e047857705a5)))) (q (q (q (w 0x21c223844d0bcd 0x3cc1804087811e 0xb4e2be8960811f 0x12a223c0d11471) (w 0x1a9410f404b8cfa 0xc3c0d083be8897 0x107620e832e889b 0x2d8233ec06f02b1)) (q (w 0x1b941f846c981da 0x1c9e1b283b08dcb 0x1e3e1b583390765 0x13b426b84e90f5d) (w 0x13ac26c8b3c89d3 0x1fd23f4c8930f76 0x1fa2401cb2f0b66 0xff226bc42109ae))) (q (q (w 0x18240dc58708b2 0x13545fb4845814a 0xbd617a83c490b3 0x21d605480af0475) (w 0x214243cc0c31429 0x13140a1488192d2 0x22f2442c15102b6 0x21c0484889810e)) (q (w 0x22f604389408123 0x25da3aec0870eb9 0x21c4b348cb810e 0x239604388e4926b) (w 0x2732396c0870e59 0x21c49d4941810e 0x259e0438ad29277 0x25ba4bbc0871581))))) (q (q (q (q (w 0x21c54a496f810e 0x28560438a8e939b 0x26624bac08712e9 0x21c5344999810e) (w 0x24f6043893c9473 0x26c2532c08714ed 0x21c00949b1810e 0x1a5604386948027)) (q (w 0x424d6c0871359 0x21c0044011810e 0x29a60438b1c8013 0x27823c5c0870f15) (w 0x21c2d149e1810e 0x29de0438b928b47 0x2e124efc08713bd 0x21c4e44a8f810e))) (q (q (w 0x2a560438bb69393 0x2e8a552c08717c1 0x21c5ce4aaf810e 0x238e04388e29567) (w 0x5320dfc087037d 0x21c5e9414d810e 0x1d8604387609577 0x29fa39dc0870e75)) (q (w 0x21c5114a7f810e 0x21e0438a549447 0x29565398aa10f7d 0x224a539c6250f85) (w 0xa040264aa18c12 0x172c2b64abd82d2 0x229c27387bc9583 0x223427387b095a7)))) (q (q (q (w 0xa3e147894895d3 0x14444a4c5cf0121 0x2c7651c865d0cb6 0x2d7e01f8043091d) (w 0x15fc5c2c6091159 0x21ac31988b31727 0x214c4538669020e 0xf84136486b8c2e)) (q (w 0x12ac1f98b811036 0x28441f984ab13ce 0x2e7630b861b113e 0xf5c456857f0c05) (w 0x28441f9881b0c12 0x128430d889f0956 0x2e7444a88b30c2e 0x185c3ed886b0c2e))) (q (q (w 0x21ae29188988c07 0x2e762da84510bcd 0x22aa59bc5a9166d 0x161c5234ba18a46) (w 0x2e8e29188a8948f 0x229433484a31741 0x148a5d8c60f0c16 0x2ec44284bb78946)) (q (w 0x161c4e74bb18c16 0x1f5c3e88bd38b96 0x2ec45edc6190c36 0xfcc5bf4bb18c06) (w 0x2e4410c83b696ff 0x128c06186910c66 0x255a10cc18b0cd2 0x208c41c8be1872a))))))) (q (q (q (q (q (q (w 0xce4301861d0a46 0x2e8e30c8ba297cf 0x2f9c10c86210c65 0x2ec42fc86091746) (w 0x227210cc6690946 0x186430188af16fe 0x8645d082190c36 0x13210cc6690946)) (q (w 0xda434882810132 0x1f1419c811112c6 0x1f0c061802117c2 0x8643e587cf0fae) (w 0x17dc2fc86690316 0x187430c8bb10c06 0x2f4c42741118946 0x44430d88490c32))) (q (q (w 0x7ac59241118c06 0x2fc42b7839b1392 0x172c2c389570cea 0x2d1c0e482dd0d6a) (w 0x17e430488a115ca 0x186445187d30c36 0x2234061861d1042 0x180c5d88111114a)) (q (w 0x172c2c385e68223 0x1bb625886ec8433 0x16d400880090e55 0x27a432c82190a02) (w 0x161c2e584591686 0x186444e8a991136 0x139c3dc49638c36 0x11642e5852f164b)))) (q (q (q (w 0x180c28286190cb2 0x22ba5d8c1110956 0x18644b18bb117a6 0x862088c6030222) (w 0x1174518460388b2 0x182c4594bb1858e 0x2f9e30b88950c2e 0x4400980090e41)) (q (w 0x209c4e988ae97df 0x187430c81110c16 0x4c1e94bfb97ce 0x274c54c4c038022) (w 0x22444e9881c980b 0x187430c811117f6 0x2e542a94be797ce 0x1ad433b871117ea))) (q (q (w 0x7242bf82dd0d6e 0x22cc1ac8609115a 0x185c2fb85f50bf2 0x2f9c25080c30222) (w 0x274e4e98826972b 0x18645fac609115d 0x2fec30489d297f7 0x274e5ca861d0222)) (q (w 0x1c442a98b970a99 0xb7435b86b50cee 0x4445e98c048a9b 0x18a42a64553972a) (w 0x2e8c45482f306b2 0x17dc2fa85f9115e 0x1284061861905ae 0x4445f389d30aa6))))) (q (q (q (q (w 0x2400980148223 0x44408a42f38022 0x44009872a8223 0x2f6c3ed454d8012) (w 0x2872088c6170222 0x227c0888a111252 0xc122a9c6170c36 0xd3419746298206)) (q (w 0x20d41ca86291253 0x1fa2314c3390f66 0xc12274c46709d2 0x182c41349d3872a) (w 0x2e5e30588ae972b 0x226c44e82030c51 0x18a630d86191532 0x2e5c10185891581))) (q (q (w 0x2e8e30e8619172a 0xe6c5edc9e11391 0x2fc454c895716fa 0x8da5f3c5890b96) (w 0x2a42db800903d2 0x142c2f785e9028a 0x2a658e8659058a 0x2fee2e582030ae5)) (q (w 0x3026088855317ce 0x2e8e0888ba30aa5 0x2142054cb430151 0x186c44d4b438c16) (w 0x18645cb4c0b8c32 0xccc1378642981b 0xd64552426f8272 0x186c3148848954b)))) (q (q (q (w 0x136c2778b0c8c53 0x30464ab8552981f 0x304e42383391065 0x2a260acbfb0221) (w 0x16242e5860915de 0x80c083862905ae 0x20b2054c5530222 0xc00687310672)) (q (w 0x154c1ca80a90016 0x9bc39940a99822 0x2b9c5e2823d181e 0x239c2c583f300ba) (w 0x204c3a98999056e 0xcfc19c87a50fbe 0x3044054831b102a 0x44408382d70c52))) (q (q (w 0x9be19b861d0aa6 0x76c0288acf046d 0x20f43ae8b5d056e 0x128c334833912d2) (w 0x209c3dd811110a2 0xce441e47338c3a 0x1ccc1ca882d90a2 0x9bc41382030eea)) (q (w 0x1cce30e85530222 0x76c15b8a270011 0xcbc390875d027a 0xe5455a8b5b158e) (w 0x1ee43f9883b037e 0x2094457833f0672 0x44419b8733109e 0x1cce30e86190aa6)))))) (q (q (q (q (q (w 0x10fc1d980991579 0x1a4443c83b70042 0x44410886690316 0x19cc36987070d26) (w 0x128c2fc87290d6e 0x205440e80218bee 0xede399861d1746 0x19a431985771581)) (q (w 0x80c2518ba3108e 0x10fe2a983b70222 0x186c0108c151091 0xedc2a9843f0e66) (w 0x2244010884e876f 0x18645d18733076e 0x225c5fd88208043 0x154c08880211146))) (q (q (w 0x8630e861b0c32 0x19a1dbc0670f49 0x302441387a506b2 0x10fe01080678c3a) (w 0x1a4600580030e41 0x22bc3dc8359051d 0xe2c18689fd0d22 0x1874010843f104a)) (q (w 0x8608885530c32 0x10fe3d483390f4d 0x20b4348c3951325 0x41c05488b30c52) (w 0x2a601081110c2e 0x9bc314c61d104d 0x1a4441d40a98152 0x8430c884f0672)))) (q (q (q (w 0x9be0548a111816 0x2a4137861914e1 0x15d43ad856c8153 0x843768a9884df) (w 0x2c322bacc09143a 0x279c57383fd089e 0xf5c255858b07e6 0x1ca435b86771416)) (q (w 0x187454c881d0942 0x17e46048a1d0aea 0x2a401081110bee 0x14bc2688a308aeb) (w 0x3fc2c9845913c2 0x4442528b5f091a 0x845088c0b0a0a 0x15d430c861d104a))) (q (q (w 0x297c2658ad881ff 0x3fc44880c30942 0x15d46058a110c32 0x9b2054c0210152) (w 0x19c05440ff89fe 0x209428288f680cf 0x18742a980671816 0x8601080a90c32)) (q (w 0x2f0a033ca4d0eb9 0x67c09640a98622 0x154e02d80908223 0x242088c05b0221) (w 0xbf417f820901ee 0x26ea2bacbcb1472 0x25922fac5f50bf2 0x28e44b745f783f6))))) (q (q (q (q (w 0x28e456545f99796 0x81c2b846918122 0x19e1a48066840f 0x1bb62f380af0bd1) (w 0x1c1e15f819f11d9 0x12b4399c5050919 0x13b45b8475b81f6 0x22ee4f088ba90f3)) (q (w 0x2cf2473c3e30025 0x2455748ed89aa 0x44009870a91ef 0x67c04849658012) (w 0x289e00887369377 0x196252fc581139d 0x16245bb4a718a16 0x2af607c8090955f))) (q (q (w 0x2424b8c0fb12e1 0x8ea5b8c1ab0332 0x17c2559c2031566 0x14440484b77858e) (w 0x2e8e03588848a23 0x227a549c45d1525 0x3ec30b861b12aa 0x1e7430d889f143a)) (q (w 0x1e7425786170042 0x185c30d889f0042 0x2f0a5e2cb7f1787 0x186c3c98c0997a6) (w 0x182444e4c0f8042 0x207260ac61b1823 0x187460a860f15da 0x2bb46074c17981e)))) (q (q (q (w 0x275260dcc151833 0x19a424e86330aee 0x305c30e8c1b1042 0x2754576881493ab) (w 0x2756607861d182a 0x13b41ca8ac700cd 0x1ecc3f6883501a6 0x1eca033c33f0672)) (q (w 0x19c2fa83d710f2 0x15fc54c8bc30c36 0x19e30d889d0392 0x19a403388b50a45) (w 0x303c30d88971132 0x2e5440e406793aa 0x21e606981148beb 0x298a033cc0900cd))) (q (q (w 0x21224eac57f0cd2 0x19e033861b1812 0x258e03389631785 0x1a7c26984e31619) (w 0x1ccc01f80fb0e5a 0x141432c85d10baa 0x303c5e1861d12c6 0x186c44e469f80ce)) (q (w 0x141407d848c8e67 0x19c4138bc30e66 0x19e30e8c0f0d3e 0x19c2498c1510d5) (w 0x186c42488970cd2 0x186c0108793096e 0x1cce5e2869f80ce 0x124c01085230f2d)))))))) (q (q (q (q (q (q (q (w 0x1a7c03384af00ce 0x12bc3ca45238e66 0x19a429147338042 0x148e34f80670e66) (w 0x1e1a399c6691149 0x19c0108523095e 0x19c34f84ab0d3e 0x289a033cbc3180a)) (q (w 0x19a291c0090026 0x1f42033cbc317a6 0x19c5e1861b17ce 0x142c244469f9832) (w 0x2b9c202842b161a 0xfcc02f858b0d0e 0x144432e486b895e 0x258e02c88ba8a23))) (q (q (w 0x1f0a05dc1390175 0x1a7c54c878310d6 0x19c5e1861d0042 0x1a7e30c8bf500cf) (w 0x2242435c0671819 0x22a42bf886b14c6 0x213c33487d70d3e 0x1c8234fc61900ce)) (q (w 0x248409480d7129e 0xc4407d84a900be 0xf402c8b1c90d7 0x289e18880fb0252) (w 0x33c02f80e10bf1 0xb5c51387b9018a 0x21ac50880fb0622 0x1e6430e88250d3e)))) (q (q (q (w 0x19c30c8c0b0042 0x18640108799095e 0x2ffa070c0671816 0x3ec50880e10716) (w 0x187441280210f32 0x3860338c0b0c32 0x302c30e875b1049 0x228c50880210f32)) (q (w 0x86033861901c2 0x19e01081d71021 0x8e01180310801 0xc12070c1670b2d) (w 0x1baa0b3c2090722 0x75e0e289c31246 0x165e06280cf0e91 0x1a7e06280cf0e71))) (q (q (w 0x2622375c9231385 0x20b4407475b8926 0x1fec19d87dc90d7 0x25a4407433b92f2) (w 0x25a62d48afe9247 0xdc01d84830ec5 0x1d6c24388a6806f 0x198c48944838926)) (q (w 0x120c4258853090f 0x1d6e24984f48907 0x8324bcc29b04dd 0x289e182832d0522) (w 0x9ea531c4db02a9 0x6f41964ae792ce 0x16d457d4b95860a 0x4e454180909787))))) (q (q (q (q (w 0xf42a94a838016 0x289e5ca8a268aa7 0x5425cac4ef04d9 0x1bcc5164bc58326) (w 0x16cc57346f38d5a 0x2b9e26d82f2945b 0x270a5e9c4ef05e5 0x199c4894b5996b2)) (q (w 0x2c8631c8b209227 0x26ea5f3c6670c5d 0x67c09149bb8326 0x64c0484c0580b2) (w 0x14c0678c050246 0x74c0ef872a9813 0x33c0628014981b 0x26c14f818e981f))) (q (q (w 0x8ca0c7c3b30762 0x3143904c1593c2 0x30664f0823a982f 0x306e2c989e112e5) (w 0x26fa375c6eb0f1d 0x12745f34c1d838e 0x1f1c2be824a983f 0x199c5bd424b983e)) (q (w 0x247c30787d4983f 0x92e1258c1f0f9e 0x270a60fc49909e9 0x198c5bd4c218392) (w 0x24ea125c24b0f8e 0x3ec0948127014a 0x308e24e84f4814b 0x13d2612cb8d1115)))) (q (q (q (w 0x2e343e84c27916a 0xf9c2c683fc9853 0x30b6331825a9857 0x30be3328b7b0fa5) (w 0x212a618c66516f5 0x2f12125c24b185e 0x183c4484bc5826a 0x18bc2bf849d1152)) (q (w 0x183c44c4c2f8c5a 0x3ec4aa8c2e9867 0x30be333824b0906 0x2e34316857f1865) (w 0x30be3338c2f184e 0x92c3eb84831389 0x30a66178c29185e 0x2122617c663131d))) (q (q (w 0x120c3178499138a 0x30a4331824b109e 0x35606a83d49853 0x2bb454d4c33818e) (w 0x92c451888d09ea 0x2b92125cc291096 0x1994125862d0c1e 0x1012125cc291096)) (q (w 0xb345ac4a9b88ba 0x30a6611888a96b3 0x30d607980c50251 0x28644a780cf07a9) (w 0x30de18880fb014a 0x3cc09580ad1275 0x101420183eb128e 0x17c18885910bee)))))) (q (q (q (q (q (w 0x30ee46187b89873 0x2a6a61ec973128d 0x16442014c3f8b26 0x30f21f3c05f07ce) (w 0x17c2c989e113b6 0x2940628c36987b 0x2e346144c378622 0x182c1258483186e)) (q (w 0x30a461d87b69853 0x27ca614c6090cce 0x24261dc2030622 0x2f5c17e829b12c6) (w 0x2f2c61d820304de 0x9be1258c290622 0x25624b1cc1f0f65 0x161610185850d36))) (q (q (w 0x1a6e2418c370f51 0x253c09480cf0e61 0x213260fc311186a 0x12643ab8c39026e) (w 0x1a6c1fa88490cc6 0x1a6e1258483109e 0x307c614c0f71175 0x17c3d487570622)) (q (w 0x120c137869b8d36 0x35c1ea426f8496 0x30dc3dd40d79242 0x24ea490c24b0906) (w 0x34c1888127180a 0x2e1c01f8c3c983f 0x34c02f8c350252 0xc4424184f5116a)))) (q (q (q (w 0x9bc49083f50496 0x9be137892112c6 0x60c5ef86eb1069 0x256409680910382) (w 0x201c02f858b0222 0x307c07b84f50932 0x309c333831101a6 0x9bc5e58c3b12c6)) (q (w 0x44612583110906 0x1a6a137cc2b1099 0x44612584830222 0x24fc0488391106d) (w 0x60c0cf8193162e 0x4a409580bd181e 0x212a34dc7690622 0x15dc11e492189ea))) (q (q (w 0x22d461b87b4927f 0x30d45c38c3c92c7 0x30dc06983f500be 0x258c3da87690622) (w 0x44412584831242 0x2444bc89fc9243 0xc0407980f7002a 0x1da4188805300b2)) (q (w 0x30a434d49638406 0x19943da87690622 0x248461d89631096 0x92c24181111012) (w 0x3dc49d8b8a8223 0x1a6e18889e1058a 0x31e06380f30251 0x29450c894f01a9))))) (q (q (q (q (w 0x8f206ac31101f6 0x164c34d893103be 0x3541fa8c390622 0xc4408880c71796) (w 0x22ea063c4830496 0x31c1018bcb17ae 0x44412583110c26 0x22c2063c24b00be)) (q (w 0x214c453866916f6 0x35606387db018e 0x120c4e2885d0c5d 0x31c42988a70cd2) (w 0x2e3444f40d581aa 0x120c06a88a7186e 0x31c3de80c710a6 0xdbc1b58812818f))) (q (q (w 0x4461ed854e81ab 0x298a125c43b00e9 0x5cc1d14483827a 0x31407a80ba8d37) (w 0x19f6067867c8177 0x127430486210c59 0x11a42a7485d8cc6 0x1af4356870f145e)) (q (w 0x24862bd8a9d0a76 0x224a42ec85d047d 0x217642e823f093a 0xed2088c1cb0221) (w 0xbb20c6c18d054a 0xa0e13f828313ca 0x1582152c1f10891 0x2fa400843b583e2)))) (q (q (q (w 0x136c00845618272 0x1a6c0a8815500e2 0x2d6c19982510492 0x258e1a680c50272) (w 0x193a4bcc5a90e25 0x271631c84491202 0x5024f2c5ff13dd 0xd74582414182f2)) (q (w 0x2c161a687a894c7 0x22aa58bc60b10b9 0x1f64333860f15be 0x227258bc85d162e) (w 0x5041994b87971a 0x2d0c42e4141865a 0x2b94316485d962e 0x217442586650c12))) (q (q (w 0x193242ec85d114a 0x16a41794b178bf6 0x31c61188149687 0x120a60fc0c7103a) (w 0x12fc0784483869a 0xc9c1bc864f016a 0x2344363873d0c0a 0xce431c82cb06de)) (q (w 0x3c62bc8a28816b 0x224448f8609111d 0x19f21bcc84712aa 0xf94389813d09b6) (w 0x76c03780331382 0x17c0df87490b2e 0x1b7c1ef8428897f 0xa7c327867116ce))))))) (q (q (q (q (q (q (w 0x98428e851f0a42 0xec40e681cf04c6 0x6345bc81870766 0x1d0425f87eb067e) (w 0x234435f86ad0d9e 0x38c3f286bd0d82 0x198c42e80bb06f2 0x21bc42b875f090e)) (q (w 0x22d44238c1f06de 0x61e6178805047e 0x147414e8b8f1389 0x1e3c39385770382) (w 0x1abc36789611386 0x20cc60980b5816a 0x198c08387b1030e 0x12644238c1f06de))) (q (q (w 0x201442e823f00be 0x2d44194187985e 0x1ec40c38337069a 0xdbc3318107100a) (w 0x17c24c8847183e 0x243442e8c2f047e 0x34408a40b5985e 0x2d46118850830f)) (q (w 0x182c05ac0b51126 0x294c61f8abc831b 0x247c45783f312aa 0x17c3ba860f1156) (w 0x2d40c6891310ba 0x2f9c24c889c816b 0x214205ac18d016a 0x56205ac0b5031a)))) (q (q (q (w 0xf94179813d09b6 0x76c03789c10066 0x258c0df8c0f002a 0x63a019c34d00be) (w 0x1f940c6c3b302c2 0x1abc33988d10da6 0x1fbc19f81cf16f2 0x21dc42e81070066)) (q (w 0x31c410836f0ece 0x22843da80b51096 0x2d442586650c12 0x228c5a38af68067) (w 0xdbc30488a10af2 0x13d424a89610c72 0x199401988370b26 0x212c063882110ba))) (q (q (w 0x2022019c0b5111a 0x2d401980c78c1a 0x240430240338c16 0xecc0c7816102ca) (w 0x1574418416186de 0x5961b788d10e7a 0xce05a80331149 0x229c334898f1129)) (q (w 0x2d6305803310a6 0x22ca0e6c6691339 0x1e42019c033016a 0x1e2205ac4a31546) (w 0xf3c1e588571416 0x9860e08438847f 0x199401980b50c5d 0x98c554888c84c7))))) (q (q (q (q (w 0x272a131c0330cca 0x136c1c0429f8cce 0x2704037841e86f3 0x6fc3b482f30ac2) (w 0x109425e84ce8703 0x118c2328132879f 0x1d7415f8a508267 0x211c617884a87bf)) (q (w 0x136c57c426384c6 0x136c5fb442989de 0x5e00b806488c7 0x3052032c3f3103d) (w 0x2c9c519446597ae 0x32c06d8738890f 0x12f60f28a2c8197 0x1f6225fc7551181))) (q (q (w 0x98a267c8270612 0x98e32283a708ce 0x11aa0c4c1890d05 0x2b0a235c461092a) (w 0x164c48d451d895a 0x2862290c3f50a3f 0x253c619455d895a 0x12b407d80a50aba)) (q (w 0x74e0e987388abb 0xfd425b805f0a3d 0x7fc39645978aba 0x3e409546678256) (w 0x8f414589e10e5a 0x164c02f84b70472 0x4a407d83f48473 0x19f625b805f0a3e)))) (q (q (q (w 0x164c4f08bad0121 0x1b7c0ff82348dbf 0xfd211ac59313c2 0x175a393c4010956) (w 0x88c2f785f10b52 0x6dc0fb475583fe 0x32e06587ba836f 0x283a027c04f0161)) (q (w 0xb2c39441f789ce 0x6260c281888ebf 0x18dc243c5fd090d 0x16bc60046378c6a) (w 0x111e18a84468f13 0x200a26bc46709ad 0xe9c43548038a82 0x2d628c80b490bb))) (q (q (w 0x1f923e4c0210f91 0x6ac5f947e58042 0x2306187897090d7 0x30fa2b0c3490ac1) (w 0xd341bc490180ba 0x244e0108b6086f3 0x2c0a4b1c6631395 0x72452049718042)) (q (w 0x1b2631386c89383 0x17e2343c4af0d0d 0x15ec1da45f98622 0x272e0018c08876b) (w 0x18ba25ec0030979 0x843184a0f8042 0x218e01088629453 0x288a33fc0210cfd)))))) (q (q (q (q (q (w 0xd245414a239796 0x5e04a8016945b 0x157204ac3751389 0x15ec318455d8616) (w 0x28ce1868ab2938b 0x592520c02116b1 0x2f2c23241658042 0x1d56101875488cb)) (q (w 0x190a034c08300d1 0x1a1a217c42d085e 0x18941da46878b16 0x5e01a8016876b) (w 0x271201ac6230129 0x89c3aa40958c32 0x1a620a80688eab 0x27161a6834b0f41))) (q (q (w 0x1e8a1ecc3d908dd 0x1834405443f887e 0x154c1ff4a518c12 0x2a8e18482fe9507) (w 0xc12554c3091441 0xe42b14ab38406 0x77c0e940398076 0x199446187d483a7)) (q (w 0x185c5cf41df8c2e 0x15642cb81de8ac7 0x1844618861704c6 0x199456f41df8f36) (w 0x2bb444c45978c2e 0x18bc55ec4951152 0x185c3cd86650b2e 0x303411a4ac38c22)))) (q (q (q (w 0x29407980f70fa2 0x125406881a3024e 0x2bde31781150926 0x13ae27584d90ac1) (w 0x217e37a885f1539 0x7da479c5b511e5 0x16dc20d41f78b6e 0x1541f58bec9607)) (q (w 0x28842904b278b1a 0x12dc188805f141a 0x256411c83f48a43 0x12dc02f851f0622) (w 0x2d6601883d292b3 0x23225b0c19b1715 0x16e42f84a35946a 0x2e3e06e815a96cf))) (q (q (w 0xcca5d6c5b10aad 0x7cc50f459b8b36 0x7ce17682ef03ea 0x17c24a80650a3d) (w 0x15fc41287c30c5e 0x12dc30b862d0af2 0xbb602f895c80cb 0x19942908adf0fb1)) (q (w 0x1994032861706c6 0x1484310406586de 0x1944aec81d0c5a 0xdbc1b186170cca) (w 0x77c56140658f36 0x154c20241df8616 0x3ec28383f302ce 0x246444c4167896e))))) (q (q (q (q (w 0x15dc2be88a902ce 0x1e5c30b86650ac6 0xdac41c836f1046 0x1edc0d189950faa) (w 0x223c41184590a42 0xdbc1b180650f2e 0xcc131879080cb 0x59e30b8645074e)) (q (w 0x1f5c3e88b8111f5 0x18bc2bc857f092a 0x185c29086650c5a 0x1e6c0b3806506c6) (w 0x25741b788271156 0x59c30b86650f36 0x94a032c36f06c6 0x2f942da852309ce))) (q (q (w 0x1e143bd834d0836 0x1941b5836302ce 0x2f941298bc291f7 0x1e8c273834d0836) (w 0x2bfc5f287a092bb 0x271412986430b6e 0x25fc2cb879e932b 0xd8c03288fb0a42)) (q (w 0x94c57e479f82ce 0x139c1a68be50836 0xd8c032879f0f6e 0x25fc3d3479f82ce) (w 0xdac0b388fb0f3e 0xfcc28f479f80ca 0x16d45f28b0c8f4f 0x139c1a6841b04a6)))) (q (q (q (w 0x59c3cf80d50f4a 0x196032836f06c6 0x35600580030e6d 0x81c01e805707a5) (w 0xfcc22c84051036 0x2b343cc877d169a 0x15dc2bc857f0926 0x19943cb862d0c5e)) (q (w 0x29ea103c61702ce 0xc41ea479f8622 0x10145f68c351836 0x116402f895916c2) (w 0x1f642bb83111796 0x18bc08a857f0926 0x59c33286170c5a 0x77c57b47a5840e))) (q (q (w 0x59c332880b0616 0x1e943b682070c2e 0x77c16b861483bf 0x2d843aa8c1883bf) (w 0x2f2c22c805f12b2 0x1f423aac5770622 0x12543aa87d715da 0x18bc2bc857f0926)) (q (w 0x59c33286450c5a 0x1d5610381df0c2e 0x19943178b7b1579 0xb40f447a58c2e) (w 0x11644a7867d12be 0x3ec2ae8aed0472 0x18bc2bb84951132 0x1f54188876d0c5a)))))))))) (q (q (q (q (w 0x77c10387550f4a 0x77e30b81670cca 0x2344369818d0fc9 0x73c5bc86af0ce6) (w 0x1dfc3068781067e 0x1e6c3bd84e714c6 0x19943a2878d0f06 0x22720c6c1670a32)) (q (w 0x124c24a805f0f4e 0x18b43178579115e 0x185c0b386650fb2 0x1940ef8597031a) (w 0x20341f98806840f 0x165e4bf81148abb 0x1940ef818d02ce 0x25fc4558065840e))) (q (q (w 0x1943db879702ce 0xc5c2c982ec80cb 0x77e0328892831b 0x1ec40ef897f02cd) (w 0x2eb2032c0650f22 0x18243cd41df87c6 0x1484413420780ca 0x81c0b3836f06c6)) (q (w 0x8ec079866685db 0x17dc02189e1128e 0x2c9c02f851f16c2 0x1486188858f096e) (w 0x199e103806502ce 0x78618b81e10471 0xcd419681491081 0x7e43ac83a30122)))) (q (q (q (w 0x63c14e815d046e 0x199432283a70762 0x28d43f2414980be 0x1b3c36888d10d5a) (w 0x2ec4a381d50292 0xbb428c87bb0346 0x2c9c3ba87731106 0x22741f980650b1e)) (q (w 0x199c41384f5092a 0x81c25b805f0a3e 0x784407414982ce 0x125444e814902bb) (w 0x81c032816709ea 0x1b3c0b041498eea 0x185c332862d02ca 0x22741f988af02ba))) (q (w 0x147c41384f5092a 0x146425b805f0a42 0x220c032820702ce 0x20f431c87750ee6) (w 0x1498292 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019703812),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(11,2878034374361151021065),(16,974901),(17,1044949476048150661),(18,1026937276964839561),(25,1144037463540572278),(26,4722938491703327645734),(27,12618536781614682906631),(28,13208400238713586335751),(35,89464348029139843910148101),(37,1787942247279435780),(38,23575750763100529028571140),(39,62870636594534725597626501),(48,756688309946753156),(50,1026937271796375576),(51,139652339499127),(52,4219248810406530747288944932692101),(57,995381289220677764),(63,14942214005766452543494),(67,7121285486748617646214),(71,828762947891437715),(72,95668115996806),(74,56631627546665),(82,7969961814929762885780),(84,1040432130579177622),(90,116558433886297),(93,968376734759198867),(95,128654404575399),(99,139103254085684),(101,138550613131413),(106,89070643503128),(107,527422607584229311295924641928),(112,3501383072076922303766703468608220642710798359),(114,11437512780695071825939),(115,1764762774112797123438590556241924),(120,13208400242012121243718),(127,76775423635187974798934142),(128,819742003801809042),(129,117658147291287),(130,117659959255191),(136,107598235323386772274356229),(138,156),(141,70124191552762045392953493),(153,1270061829732941851),(155,576525630402502744),(159,986391685037916307),(160,8043627195683057139858),(162,130857454641328),(164,5111692157778679682625775891488792),(165,130857722839185),(166,9408708775686396182662),(175,6491148538203333280464840870477855),(179,1008922873286893592),(182,126940679326662691903455254),(195,12147957909),(196,118477608307068424572575750),(198,99517413531801),(200,237708063957665923211175526406),(219,10847144907794861588519),(223,102815948365981),(230,53332220059703),(232,15385071002865149321257),(233,1135006623242428562),(235,38690311993429270745948201),(239,127558718431396),(243,1026919682362613907),(249,421969743184182849975524084990973204103172),(251,139103321825437),(259,954846692409614360),(261,819750800968704162),(262,1035923583082487970),(263,1035927981531652258),(265,421996660355358394052522362193109764456468),(268,140203572125904),(280,1058452027922145455),(282,6789226070776663490694),(287,12544740816812287483957),(293,1067447679351627908),(295,576525630268178473),(297,139103993299132),(301,576525630469578837),(304,6088002055659695022105),(305,1008876143438897217),(309,1139539913106366621),(310,1144042962843959422),(311,65289853509022962733056064),(312,11437373172956055117849),(316,11400484171913575448596),(321,7748648030109607269839987846553647),(323,10920972448372451778596),(327,9408708775686396371078),(335,69825498456089),(338,11437553339481406758953),(339,193133457167108237248782532614),(356,11437445230550092947478),(360,14499438109751106387972),(361,70375656841257),(367,4722897963157522391081),(373,1396149973036613654),(374,76170148816387051232944152),(377,1053965472738410592),(378,58337607605444120660992160),(385,7010591510957521100953),(401,12214255668),(413,837768498280669245),(423,106115557138476),(424,12953559221),(441,11437512782895235981337),(444,9335038892430503157900),(448,42041379166252701736802048373454774368),(449,1067482317055295675),(474,13208364209366676987945),(475,106115490037814),(487,7059120370315146527632886977486868),(488,14647192232167689969698),(489,887298196832829572),(490,109412279795844),(492,102762089264516544027852805),(494,1459212463857246212),(495,71333523263800539251712134),(499,8449581680389763965081),(502,1026937276964839556),(504,21878194247),(506,15436792007),(519,33551602663466231138893870),(520,193132549882357630730099539972),(521,923326993851793540),(524,1139540462862295197),(525,1139540463197839517),(526,70729281737447804434161818),(527,1058434982672908420),(529,128657491853447),(530,12544182333624451440660),(532,9335106465118758871104),(535,139102248345788),(540,4722780860768164544537),(543,864793395117391933),(547,869294244891959449),(548,1396185707433091110),(549,13171443665532405186568),(550,58337681405931214381228185),(561,1139532766213791901),(562,6789226070776797757576),(565,1531274456680013844),(568,1391671665398423588),(577,9335038892430503157908),(579,56494684819712479622855611722037215252),(606,8449455557607280443525),(607,837717913565110330),(614,12544222869320035377172),(615,1135008823070081064),(619,14832853205),(628,15705284821),(629,8154420250116200046739),(634,8523546689),(636,11363577191111498047513),(637,8032096675049588280127517135863814),(638,12913153249393756520478),(648,9408807855977038741638),(649,1008928926708973726),(650,1144037465621479582),(651,1144036915530088606),(653,93393098625440303915671572),(654,8302034750497363517593),(655,1013428676703101064),(656,1031448022008275097),(657,1053962173263577112),(670,13134563722822712401961),(671,8560158545546373832840),(678,1053962173935091798),(681,95668116070537),(686,896315288739037236),(688,8043699253277296402579),(689,8523677761),(697,1071983719336976550),(698,9408879910273145839760),(705,8523427204578195865762),(706,69823915515782244624121992),(715,16980385945),(717,1067482316921069722),(721,8523265057397478129798),(736,1819515279467397166),(737,1648386740300103726),(745,140203504681135),(747,1144045712696983726),(761,14093889002892771967038),(762,12214501430),(763,70126146975197199200444552),(764,1148518521636069520),(769,140203572125921),(770,11437553318590417379350),(771,15643388478538002350130),(784,1026937274548166740),(788,16912924791),(789,11363662772148399013908),(795,6896333739189557555107390858739732),(808,103367511432038939215175702),(809,139653010940059),(816,64878166056985),(821,25390246427773483714920452),(822,14794640053176776130566),(823,14794766178158820032578),(824,15089787958356128956422),(825,3449141),(826,3481897),(827,3514709),(828,3547417),(829,15237560108916392214578),(831,217896187293811511616619069460),(832,14351918195407746891782),(833,14462598659850004201478),(834,14610172612439680614406),(835,1040449724577292441),(836,15938536383717355175986),(837,8412670144302153113621),(838,1053962173263740972),(839,2810137),(840,77076953929147253422948486),(841,3514649),(842,869292046472691846),(843,3219739),(845,9371810785588483047585),(846,3481959),(847,1134996177076560021),(848,10883930309550351187974),(850,2924841),(851,1004422576154566802),(852,3547433),(853,3481901),(854,3416373),(856,2531609),(857,64878166073429),(860,3547445),(861,2393542227302386202213211216969736),(863,3449143),(866,3547447),(867,3383611),(868,26297272802366881110859801),(869,3547451),(870,89070240825423),(874,3547457),(875,3187015),(877,3219781),(878,3252549),(879,6789185538380017156230),(880,3187055),(882,26642923591),(883,8302034753247350358161),(884,14610298737421724516418),(885,38690311993429270745874464),(886,130857723297937),(887,3514711),(889,126033911292098154500366356),(890,11363649245956488470569),(892,3383639),(894,774708206148550700),(898,756693807639068712),(899,95118293147793),(900,1144003375592931454),(901,1026909785281298532),(903,3416421),(904,3481957),(905,1053962173800874068),(907,3383655),(909,3449191),(910,89070912028804),(912,1035916984536039526),(913,70375254433847),(915,70126184053351625656926344),(916,11363577188362316300313),(917,963859390498111574),(918,1013405584475758726),(919,810737003167514676),(920,864780198695960640),(921,138553498542145),(922,130855843791017),(923,729666712316706840),(924,138549337931908),(925,869292046204256390),(926,3383679),(927,544755279439118144216222564484),(932,954852191243370580),(934,12617996332616766644249),(936,1396215947962236935),(940,126456052408487),(941,14563663937),(942,6899906537417474179206),(943,11363577188362450542617),(944,539798683283568282616250826892),(964,15906676954),(965,7121289989799294533766),(967,96718788507646094385520672),(975,7969817691493806317718),(979,8523409190731656798344),(981,65894279507321682803384404),(983,128657491853468),(996,1396149973036736550),(998,89464348029142592689324040),(1010,1396149973036736534),(1012,138554170384468),(1023,62870636635070970534658181),(1025,15906676780),(1035,1148521271623344298),(1037,1040455223477846212),(1046,1135012671696379957),(1048,11437553318590417379366),(1056,792721505616273548),(1058,756693258285949060),(1066,1148520721598988442),(1068,1013431976647418013),(1070,1135009372758876221),(1071,31133566376635756515336233),(1073,2287666511357753344020),(1075,8264871011734195830873),(1077,7121204404911619604625),(1078,84628054283725385901482004),(1080,8590778469),(1082,8560230603689764896913),(1084,14295441557),(1086,15906586797),(1088,1135012670756855861),(1090,465521675725584822268471689356),(1092,1013405584475791494),(1114,123159665344601),(1115,886458763938104537795170590761),(1116,52594619603403980974112900),(1117,69822255308815611099938950),(1118,869299743993495686),(1119,15637332056),(1120,968380035307593881),(1121,70376663867493),(1122,1071984269763879057),(1123,140203706294487),(1124,1387141674270367764),(1125,77076142290422957528449158),(1126,824258248752439446),(1127,64878166155349),(1128,3383607),(1129,7896030721796641939608),(1130,33249445000048514215288873),(1131,14563590248),(1132,70377267830825),(1133,1013431976714305681),(1134,584378427639960483573290868876),(1135,8560118005452541993105),(1136,8302034752697057673373),(1137,797232802361991302),(1138,1013416030708703366),(1139,1053968221517422755),(1140,7895936130260004798553),(1141,11363649245956354228269),(1142,9298212979172309565597),(1143,11363464595622852927529),(1144,886458763938104537794700689430),(1145,1139541012483850294),(1146,227807566732857313112256561172),(1147,631420150498008126055739801686),(1148,26297272793356932942602248),(1150,8560320677881603981457),(1151,886400735498763035597200613417),(1152,118760544739473),(1153,100065961246871),(1154,2150158270771006118235229424582662),(1155,140203236311206),(1156,1004422574141300882),(1157,1071984268623225001),(1158,1482836),(1159,1071986469257093289),(1160,8301904129062719373448),(1161,25691961333322227715874838),(1162,123709823844512),(1163,954858789118541908),(1164,70376663736405),(1165,1044958823105216648),(1166,64878166155329),(1167,56631627620417),(1168,2089338279965793412653543290380324),(1169,1135006073687121981),(1170,8449401514412490408072),(1171,97318120980524),(1172,1139515171880018074),(1173,129757943177392),(1174,12544177830023884120084),(1175,1531271707766587412),(1176,70126110225840184721735812),(1177,4706083584322330994628697533776004),(1178,6936818033366131671174),(1179,1396185707433091094),(1180,869295345141883030),(1181,828762947555868816),(1182,105015240040582),(1183,6789194545579271716969),(1184,106114751643782),(1185,257522057164172485525500239908),(1186,6980034645),(1187,70125667260751747770007684),(1188,1148549307223376006),(1189,1603338098971279396),(1190,1387138925356941332),(1191,828762948092846230),(1192,869298094524989599),(1193,140203706294491),(1194,127008090284182),(1195,17114652862),(1197,1148519072331456662),(1198,9335065915679346950196),(1199,1139538263033618601),(1200,8590786615),(1201,8523620377),(1202,1053967671761666148),(1203,97318390186118),(1204,139104127500332),(1205,8560118008751278309512),(1206,65893578467996486855803026),(1207,7010586999660439797894),(1208,25691703047370651400871958),(1209,8560118009301034098824),(1210,1148524020670529670),(1211,7010591510958057963664),(1212,9335119974269716103252),(1213,8590655575),(1214,123709823656089),(1215,139103321694361),(1216,70376663818327),(1217,65289853292827638014066824),(1218,1148520721666203798),(1219,1004400035360940166),(1220,64877696319553),(1221,103366643630143),(1222,1878057676240879652),(1223,70376663818325),(1224,9371810715761507786807),(1225,140202833797310),(1226,1139531664756006956),(1227,7121298999747529744544),(1228,1148522920890466438),(1229,1026919682362122292),(1230,8590655543),(1231,828759099802173576),(1232,1135009365041324077),(1233,846779546565206189),(1234,127008492937366),(1235,1139516821281636376),(1236,70124745022643749386526856),(1237,846779546565075101),(1238,65893984296366659362726035),(1239,9335065917327674777753),(1240,58337570702943275355152518),(1241,8818588603513530818696),(1242,725165861937872960),(1243,1148545462288375977),(1244,32644797613770723155132457),(1245,783714856385847430),(1246,94905362591999278646181930),(1247,1603340847884836900),(1248,32644797613767974376046633),(1249,1387144423317872676),(1251,869299193029795985),(1252,1148544910385070214),(1253,55617007930405251917725829),(1254,9408708775135029731462),(1255,130857454854359),(1256,130857454403729),(1257,1148520721598955670),(1258,454916894383153193),(1259,11363577188362316185625),(1260,89464311135655545251635236),(1261,1044952224827121797),(1262,1044962120432017577),(1263,869290396399935622),(1264,97318121750662),(1265,140203236532443),(1266,11437535325083098603561),(1267,1013430327178879174),(1268,1139541563380924624),(1269,129208187412678),(1270,11437445230550361497641),(1271,11437445230550093021225),(1272,127008962699430),(1273,968375087236694169),(1274,1387141124380270633),(1275,101166412513425),(1276,119859250946199),(1277,71334187369106840803901597),(1278,855785096552456355),(1279,129756332163241),(1280,455615133428830169469295992983),(1281,1062977069368484009),(1282,9334975845334053494932),(1283,9371954865038135328833),(1284,8590647381),(1285,102761941677051505598177305),(1286,968378385771602073),(1287,8590655541),(1288,17047535735),(1289,968378385838825625),(1290,9408852909017017884806),(1291,1052319159060041127353035169833),(1292,972895730301067417),(1293,6980042807),(1294,17047142519),(1296,1040435979876753577),(1297,6899911046515465175184),(1298,64878099079256),(1299,69520245237368733740368022),(1300,6980042805),(1301,11437373172956055093273),(1302,463042169349179571497212215443),(1303,11363649243207575085076),(1304,8560284665580145475760),(1305,574474000815766656490729963654),(1307,10330559516384881221640),(1308,1148522920622030982),(1309,11437512780696078565398),(1310,1387144423317872660),(1311,217895582757101217208311382024),(1312,36875853429415544432795684),(1313,2393557092557860895820887300947988),(1314,9334921800491069710505),(1315,17114652870),(1316,8560118009301034123417),(1317,11437841578103627202598),(1318,66497856833785376866992273),(1319,17114652838),(1320,16979361844),(1321,15503581353),(1322,1026915284315185189),(1323,131403183644834),(1324,837765198806908986),(1325,869299194036560032),(1326,1013431976379154592),(1327,130857387729111),(1328,1148545463831879849),(1329,139102986281117),(1330,869299743725060230),(1331,65289927187904618030112904),(1332,76471679362600695548346502),(1333,6980165720),(1334,130857723273424),(1335,1062977070509195409),(1336,140203706245335),(1337,819747499144962088),(1338,869298644482179126),(1339,140203236270214),(1340,1044956624082018502),(1342,995415928669397190),(1343,7121289990347640987785),(1344,7822230225905956069522),(1345,65289668996545128644722841),(1346,12544200349122673451028),(1347,999917878961709203),(1348,64877964754985),(1349,55531243233321),(1350,7121289985950198530201),(1351,571993586896374400416123781254),(1352,1148547111555825837),(1353,140203236130961),(1354,77076142267900561949171846),(1355,869298093987987519),(1356,14362787959),(1357,1044953874094497928),(1358,11437445230550093045801),(1359,869299193298288797),(1360,15369666644),(1361,855784546662424726),(1362,9334921796641772249222),(1363,869289846375587976),(1364,1040435979809628329),(1365,1144019321196298385),(1366,1044961020786090153),(1367,1071986469189820585),(1368,1148547662922703024),(1369,1040435979809530006),(1370,1058450378654703789),(1371,130855843790957),(1372,70376663719961),(1373,77076142290422958602297478),(1375,1058450378587480221),(1376,140203303690406),(1378,1148547661311639727),(1379,12752183431),(1380,103370499912668569821438037),(1381,968378385838825631),(1382,117657945448533),(1383,15637413976),(1384,855787295844180131),(1385,1144053408405110880),(1386,70374448881689),(1387,123709958095063),(1388,140202833838295),(1389,130857387614313),(1390,93394020850040255082283034),(1391,70376663851049),(1392,70377267798101),(1393,9408708773487305949344),(1394,1026943871617933408),(1395,76473192175779617627676768),(1396,1139532215987470420),(1397,846844688030451579284428832793),(1398,127008022913177),(1399,129208187412646),(1400,90674638939347722522959908),(1401,4462669911486872444990746554245260),(1402,1396198906136059959),(1404,1053962173263904832),(1405,1053962173263806516),(1406,1139541013557887076),(1408,89464347758918368374235141),(1409,1139534413333635229),(1410,1139516271526109248),(1411,139102986444973),(1412,120960977461407),(1413,13208332683067693391913),(1414,1053962173263822902),(1415,963857191877664917),(1416,107598382910851810972770345),(1417,13134568225872584024105),(1418,2941237),(1419,115457138711701987074531390),(1420,1261056275853246471),(1421,11400664334043095466032),(1422,1148536114761564294),(1423,1053962173263708200),(1424,115457138711701986000511035),(1425,70377267699737),(1426,1139537164663234662),(1428,100067638698036),(1429,9335119974267567374380),(1430,11363577188362718978073),(1431,139104126533676),(1432,1139541009933041716),(1433,16980123837),(1434,1013431976714674336),(1435,1139541012483932224),(1436,139102986543292),(1437,8590975080),(1438,138554170360012),(1439,16912916580),(1440,8276064954694311554513083642109972),(1441,9335119977568653639776),(1442,17114685662),(1443,1040454672580345942),(1444,123709823836320),(1445,9371936869331860455510),(1447,6715430083433273114678),(1448,28412966877252667945926681),(1449,64878166073369),(1450,2941239),(1451,1044958823105200264),(1452,887299847174111366),(1453,855787295844049043),(1454,9298014799894762725508),(1455,14497276039),(1457,7121289990348245016721),(1458,29319661241962540315353113),(1459,1044949476518002861),(1460,103367511432038939215175750),(1461,465521676315952699018382164108),(1462,8560118009301033082889),(1463,7121289985950198505625),(1464,869290396399902854),(1465,118761685434439),(1466,68625776815220554741249453833494872102),(1467,1062977069368483985),(1468,1387141674270367780),(1469,8590778409),(1470,17114652831),(1471,140203236565207),(1472,15772475607),(1473,107598382910851808959569961),(1474,139654956302436),(1475,138552827191361),(1476,8523220017553987543176),(1477,65288746528717261757423752),(1478,6510272577),(1479,66498779238544706290942085),(1480,11843386204456374149140),(1481,1144053402029596713),(1482,76776124651994073097543806),(1483,15436783718),(1484,968391031162069145),(1485,7859141738347287961736),(1486,139104194724045),(1487,69826908061761),(1488,1135032459013586985),(1489,3813553571473073569255707299168401),(1490,8560118005452542083217),(1491,1040432681274597526),(1492,140202833830078),(1493,234970917046957106232311789917721866099207076770349062),(1495,1144045712898310318),(1496,8560284665580145352849),(1497,17114316975),(1498,17114341551),(1499,576516284150521881),(1500,941344691298836612),(1501,1067478470241067140),(1502,1026920231715643492),(1503,70126146975193350909526149),(1504,1135006073687089211),(1505,9335119983066211582004),(1506,56826413320329801267052684),(1507,1148519072331587753),(1508,77076917049169904617586839),(1509,12349530247),(1510,1148548761897353430),(1511,56825417187140972093513861),(1512,1013431976647172250),(1513,76473192175779618567200864),(1514,140203705983159),(1515,101167352037535),(1516,66497819940297229112336524),(1517,9408879904774648217734),(1518,1139540461855711389),(1519,842274297670394025),(1520,140203236221111),(1521,869297544769233062),(1522,986392784616775837),(1524,1058449279075852442),(1525,1144036915731415198),(1527,1053968771273293926),(1528,130857454854279),(1530,15436914790),(1531,999920078253678749),(1532,66499000599488434212601996),(1533,1148544913002389673),(1534,31133566412661804620914708),(1535,869299193969320086),(1537,8634058123378244501636),(1538,55616823408919120069165201),(1539,130857722839145),(1541,15436791927),(1542,7896021708000048857174),(1543,8264871014483444801632),(1544,15369683030),(1545,7822284280641524047925),(1547,69519212080070323577323622),(1550,13134568225872583958569),(1552,11363649248705535975465),(1554,963886875000078401),(1557,1031443076219535558),(1558,572022030842208341),(1564,69218973058190705654177926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480437,get4 s2480437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a743a08b170acd 0x20c445786c10d7e 0x7ac2df856907de 0x17ac28f8827101e) (w 0x17c290818d124a 0x185c33284b708b2 0x200c3fa82b90b1e 0x1940b382ed0292)) (q (w 0x199448c4149840e 0x239c40d415d8c2e 0x2e04576858313ce 0x12dc5bd88af07e6) (w 0x81c03281670cca 0x125444e81490fb2 0x59c103859709ea 0x5864d087f48293))) (q (q (w 0x15820b2c1f70675 0x24d20b3cbd900e2 0x63e0ac815500d6 0x2c20f0c3090469) (w 0x90c4de41f980ba 0x1994591423985aa 0xb5627b874c8487 0x2fa060c0c107b1)) (q (w 0x1d8c48242ed8b3a 0x18445de43a390b6 0x15fc0f0870487b3 0x2b1c1ec82e30c66) (w 0x242206dc0db169e 0x27840fc41e1898e 0xb8e036815283f3 0x197432d85091291)))) (q (q (q (w 0x11045b4887287b3 0x222427288da8a3f 0x159e30c862e8a43 0x7e22cbcacf0bcd) (w 0x14241ec888900da 0x114c32d85cf0cba 0x1abc37c874c88a7 0x125c07682788ccf)) (q (w 0xe8a33ec0c30ebe 0x5a452143a390e6 0x2f9400446d382c6 0x58e0b1886c8e0b) (w 0x2c620b5c16b0da5 0x125c23a80370d1e 0x147e221851e806f 0x2d9a347c4a1141d))) (q (q (w 0x201a369c457057e 0x1d5644e87458c1a 0x183445247639326 0x19a440447a58cd2) (w 0xc8c4ce87a58f4a 0x22aa40dc3630ec6 0x15f42bf88af16fe 0x14449f48318c66)) (q (w 0x1ce44f0863303a6 0x27f4565897701fa 0x1f642678bdf1546 0xd8c56382e71062) (w 0x159c40640518c1a 0xd8c3d2805112ae 0x20f430687fa80a3 0x1d8c40d875500a2))))) (q (q (q (q (w 0x118a028c4a106c6 0x264c45240fd8a16 0x22ba3b1c89d06c6 0x1f623d2caa90ace) (w 0x22741b187a51062 0xd943b18669104e 0x2292028c80f00a2 0x4523b1c7bb09ca)) (q (w 0x19a42b3435b86b6 0x20244ab880d0acf 0x14430683631326 0x14625080510e8a) (w 0x196c2e58a25115d 0xd8c3d2c61b092e 0x22aa40dc6111156 0x15fc45548319512))) (q (q (w 0x21b63c487d910b7 0x239e17f8a89099d 0x206e028881b101d 0x1d3c2e3845315f5) (w 0x18c247dc65b1752 0x186c30488fb1336 0x183424b83630f46 0x202247dc0511036)) (q (w 0x183430d88fb1312 0x14602884971036 0x15dc2bc89cf115d 0x15fc59f481b8c66) (w 0xcbc08188e691f7 0xea44bd48e7904e 0x115415b87fe920b 0xd8c4c9889c88ab)))) (q (q (q (w 0x1d7c1d682788fff 0x9e625080c3141e 0x9e41d4c3a90c5d 0x263a13cc4a10042) (w 0x843ff88a50e66 0x14413c80ed0fff 0x264c3994909904e 0x1ffe3ff80509233)) (q (w 0xbfa49fc68f00a1 0x2cf40718453063e 0x2ea427b85c71486 0xeb4399865d0cb6) (w 0x41c3ff8461127e 0x8416b8363074e 0x12843ba80510186 0x27ea229c7bb1212))) (q (q (w 0x21f44b3845700d2 0xcb4124809117ca 0x17c2034c32f026a 0xc1418f822d0452) (w 0x15e445047ff85fe 0x84484c6310c12 0x264c02889571146 0x283a4a4c36308a6)) (q (w 0x252402889598cd2 0x25de010898e9293 0x15e44d0c6091131 0x8431889571136) (w 0x2524229805106c6 0x8b418f49498942 0x283a116c2ff060a 0x289441149c5892e)))))) (q (q (q (q (q (w 0x14424b80210c12 0x114c1b18957104a 0x287e2bc8a2893f7 0x16dc1768641102d) (w 0x28d653783d8902f 0xbb642a834b05d9 0x144c179817b085e 0x197440b87ff146a)) (q (w 0x8a4116865b0b8e 0x10be4c2831f13a6 0x10bc26382ed065d 0x196c32e89d3158e) (w 0x4450f872085db 0x29bc2da8afd0012 0xf6418f81fb0452 0x2b1c17f8305045a))) (q (q (w 0x1ffa114c95705ae 0x8a417985b508a2 0x290c071865b0b8e 0x8424b865d09ee) (w 0xe9c16b80c308c2 0x24244514229820e 0x19744ab82290a02 0x27ec114c021092e)) (q (w 0xd8c33e89c50cd2 0xea44a4845300a2 0x1444a484970042 0x1441d6893e80a3) (w 0xea624f898880a3 0x15e445884ab0f4d 0x1f6c51f8631008a 0x90c5078a8b075a)))) (q (q (q (w 0xb2c06184a100a2 0x4f42dd826c885f 0x1ef43fb82510836 0xcdc19f898b065a) (w 0x20fc4598363085e 0x281c121805106ca 0x287440888ad0942 0x22cc414860d0c12)) (q (w 0x10be0288243113e 0x16d42d480ff15ad 0x3fe12180511166 0x1f6c45880e31565) (w 0xeb42bf8579021a 0x1adc5078a290d26 0xd8c20d883f09f2 0x128412180511166))) (q (q (w 0x90c40887bd0186 0x14412188a700a2 0x127e250895888a7 0x14424f80ff114d) (w 0x127c229863f0486 0x18344088609115a 0x10bc02882431166 0x3fe0288243113e)) (q (w 0x204407f80ed04f1 0x14412188b30c1a 0xc142dd80be84f3 0xcb41c1810304da) (w 0x1fda1c1cbe5065e 0x5c2a481f704d2 0x28dc50584250c62 0x19dc35583ad0756))))) (q (q (q (q (w 0x1adc35a8a0f0d26 0xe0c41f836709f2 0x221c1b181070f7a 0x19c0b58609115a) (w 0x3fc230849708ea 0x127c45388290186 0x1684306881104f2 0x90c02888b30c82)) (q (w 0x9e4414849f08a6 0x18343048811115a 0x241412180511166 0x227200bc0ff092e) (w 0x171c47b40519232 0x236c26a852100cf 0x139459a40ff9112 0x5ac5e88b3c82d7))) (q (q (w 0x171c1cf888902f2 0x14143ba86590536 0x164c462416b9326 0x231443685e682f3) (w 0x140432b86310aee 0x1b4579426988be 0xc243a5406d89ca 0x105403642799796)) (q (w 0x172c4a9878880db 0x15fc45788ab0c06 0x29b21b3c6310afa 0xe5417e43838b62) (w 0x27bc5aa8b0a8757 0x231c1cc8066875b 0x141423a88591326 0x2034364882480cf)))) (q (q (q (w 0x114e5c883b2885f 0x18bc4ce80210ff1 0x11642828a5c893f 0x205e02e84008f4f) (w 0x142423f809107de 0xf5c265853509ee 0x2274230892d08d6 0x11644db88890f4e)) (q (w 0x128431885770eea 0x11fe0b9839e88d7 0x2d4242ac5a915f9 0x19a4391486d89ee) (w 0x2bec1018aee91b7 0x172c52f8a711336 0x18644038577101a 0x19a44c48b8d0c66))) (q (q (w 0x5c22948f79012 0xb3440944538186 0x1b2444b48138596 0x15e45238720920b) (w 0x24008863107aa 0x24262d488550026 0x121e31d863d090d 0x1c0409983cf11e9)) (q (w 0xc9c120866d0d32 0xc961668487064a 0x20dc0c5866908a5 0xf3e25586e68317) (w 0x1f62229ca3907b1 0x11744ff436786ce 0x278443a85ee8c77 0x20222c4c5cb0b12))))))) (q (q (q (q (q (q (w 0x10bc44d463d920a 0x18f631e8820885f 0x1e9c5af88890229 0x19b646385cf0956) (w 0x2b5234cc7331571 0x1c0641086e78e66 0x1c0243ac8db104d 0x1c0630688750cda)) (q (w 0x69c29088ed0a69 0x2d142e7845f0f76 0x1dd428288c708a6 0x22bc2e5881a90eb) (w 0x21d43998ab90c32 0x128430888ab0e02 0x182441147018c1a 0x1284512481b904e))) (q (q (w 0x165a476c02110eb 0x16d422b880d0b96 0x1fe447b8619163a 0x203c33488db1572) (w 0x1284380874f1012 0x26645d945978cda 0x289445147018122 0x229430488a10942)) (q (w 0x165c01083a90cda 0x172c56d86308cdb 0x12842cb80210cda 0x226436488228b2f) (w 0x294459f880e8cdb 0x1c04167883c91eb 0x196427b826916a2 0x21d445785cb16fa)))) (q (q (q (w 0x5c3ba88270f4a 0x2d423d2ca990942 0x257427b87fb059e 0x266a47bc0170cba) (w 0x2664482c577118a 0x2d4416787fb0c62 0x20342e5865909ee 0x1d3c3fc88f710ea)) (q (w 0x128400b87a50c1a 0x23d42a087551532 0x18ba47bc5970f4b 0x18f449fc60d0e66) (w 0x2a641d484a1002e 0x15e4527889a8c7b 0x23443e4863103d6 0x1d7c30486af0cda))) (q (q (w 0x128400b881f113a 0x165c31e88f71532 0x2df45308bda8cdb 0x15e42bf842f0f86) (w 0xb5c25086310aee 0x19b436487531036 0x2a6431e801711ee 0x165c3aa463d8b2e)) (q (w 0x19b430d88748cdb 0x1834406481b91ea 0x9a42294875915e 0x196c30d860d0eea) (w 0x18c2134c5cb0cb2 0x9a43a78453120a 0x9a62e585410c36 0x23de52386f91591))))) (q (q (q (q (w 0x128440d826910e9 0x9a647a866d0c7a 0x1284134893f1011 0x9a6336861b0752) (w 0x226c3e885cb02f1 0x226431885790afe 0x1284229889d0c12 0x165c44b87650c7a)) (q (w 0x5e613480210752 0x1bcc3dd84cb05c5 0x120452186fb0306 0x2cf40718103161e) (w 0x1e2427b85c70ffe 0x41c5d4865d0cb6 0x842508597074e 0x18540bc84610186))) (q (q (w 0x20c13482d708ce 0x18f43ba845308be 0x19dc23583668903 0x1abc35b87bb0df2) (w 0x12041ca883d09f2 0x30c010863d0942 0x138c171436784d2 0x25943db8103161e)) (q (w 0x21542e381830ffe 0x41c5d4865b0452 0xea416b8597074e 0x20c0bc82690042) (w 0x18243b6845308be 0x1743ea42e38c7a 0xf5c2bb857d0802 0x1adc33b892f0c62)))) (q (q (q (w 0xb8c1ca883909f2 0x18243b6845308be 0x165c2ac83f506ce 0x30c010863d0942) (w 0x1e221b3c17904d2 0x117c32c85e70a02 0x22bc22985810b96 0x179a235c7750c2a)) (q (w 0x19642808855117e 0x22a451c85cb08be 0x11ac30482e30eda 0x18f4250846706ce) (w 0xb8e134802105ae 0xb8c45086091149 0xb8e13480210752 0xbb21b3c26911da))) (q (q (w 0xc94328883b01c6 0x1adc36386f90cee 0x1fcc0e789d70d5e 0x21fc0c287b903ee) (w 0x8a427b809310ca 0x2b1c32e83d912ae 0x165c00b83a7020e 0xdc1d4863d0942)) (q (w 0x185401080c302f2 0xb5c23382e30a82 0x24220c2c36704d2 0x196428086030b6a) (w 0x84250883b0b96 0xb5c23385410c2a 0xb8c1b38185072a 0x29020c2c63d04d2)))))) (q (q (q (q (q (w 0x18c42a18549090e 0x19dc28f823f125e 0x13e435786b70df2 0x165c2338107030a) (w 0x841d480c30942 0xb8c0bc846104d2 0x13e447b86ae830b 0x19641ca84f70316)) (q (w 0xd9c45185cb12ae 0xea431e84a1030a 0x5e60bc82690042 0x6160bc82431165) (w 0x2da441483ef13b9 0x14d45a584f70d92 0x22c452984591112 0x15dc2bf85790fb6))) (q (q (w 0x275c35786f90c62 0x139c0fb87f7039e 0x182445684a10ef2 0x229c30688110042) (w 0x841d480170f7a 0x5e40c2860d1022 0x142c24641798486 0x14142908066830b)) (q (w 0x19fa033c999072e 0x27c0aa418b81da 0x1b9c413409f82b2 0x8fe250849e8453) (w 0x26743d280671231 0x9a63ba84a1104e 0x22ac3aa861b11cd 0xb9c1ca865d0a0a)))) (q (q (q (w 0x5e419b810704d2 0x8a4134c6110942 0x27f406d82e48453 0xb9c250830903a6) (w 0xcdc1ca8b5b1356 0x2e843ec40db82f2 0x184439984a101b6 0x216206dc2690452)) (q (w 0x36c40742298a02 0xebc0c5805081b7 0x8425080171572 0x5e441380518186) (w 0x195c07f426981b6 0xebc2bb88c50316 0xe644cc8ab90c62 0x5c4138269072e))) (q (q (w 0x1dd406180210942 0x115207fc17901b6 0x2d74444800900d6 0x268c55f875d17ca) (w 0x220419b80ff072a 0x5e406d8775074e 0x3fe06d80210d32 0x14606d805102f1)) (q (w 0xebc033818b1139 0x5c41380510d1e 0x5e43ba80c30942 0x14141e7401781b6) (w 0x2224004810309ca 0x26145f2832f16ba 0xe544d18abf0eba 0x1dd44408337002e))))) (q (q (q (q (w 0x41c07f831f02f2 0x1a6406d82d7074e 0x1e9200bc0db0042 0x5e41d3882d02d6) (w 0x1ccc4ce4051802e 0x146250882700a2 0x234c3488acf1749 0x2f1c17280cb03f6)) (q (w 0x1dd408381d90612 0x1f6447d863280cf 0x584250833700ce 0x5c0bc885d00a2) (w 0x2cf428088e080cf 0xafc22f806d1522 0x1ccc2298083034e 0x584028877500ce))) (q (q (w 0x5e419b801710ba 0x128425f4017822a 0x19e306801680a3 0x16d44b4833f15f5) (w 0x139c20d822904a6 0x19c11f406d866e 0x1fbc19f88088197 0x171c2cf40db80da)) (q (w 0x13bc26d82f304a2 0x36c58185b714c6 0x5e403380cb0cd2 0xcfc3f840cb802e) (w 0x32c08a40ff91ea 0x1e8419f87a28197 0x3fc48f880c8207 0xcfc06d89570c12)))) (q (q (q (w 0x171c34640ff84be 0x2f944ca865b09de 0x7041ef4161866e 0x132c2778afb0872) (w 0x25a40b08ab514c6 0x19c00b8ac701fe 0xcdc065839517ca 0x171c5e940ff82f2)) (q (w 0x19a432d80db14c6 0x19c00b806d01fe 0xcdc065839517ca 0x8b4369406d82f2) (w 0x78404889ad0172 0xcbc32e84c702f6 0x1b408189a3072a 0xe5456383a7020e))) (q (q (w 0x19c0658179066e 0x20dc19c880880db 0x1b402840b98cd2 0x301c319405182f2) (w 0x2d1432d818112ce 0x13bc26d8afb0b8e 0xce43a785b714c6 0x19c19d84a100a2)) (q (w 0x2e40bc801700da 0x1b400b817902ca 0x19c21f401780ce 0x5e41d3806d002e) (w 0x14630688b2802f 0x229a033c243002e 0x1fdc3de88b303ee 0x20440108989067e)))))))) (q (q (q (q (q (q (q (w 0x90c00b84a102f2 0x73c5bc401780ce 0x1b626c8bf880cf 0x224a05cc49b0c5d) (w 0x126c4ce40cb802e 0x3fe25181cc81b7 0x882081c4a31311 0xc1c17e41618392)) (q (w 0x6b45b8803282cb 0x5e62c68a9a82d7 0xb0c57181b108a5 0x73657286308317) (w 0x1c2a0ecc619026d 0x2fc2110c7210af2 0x186c5a942298b96 0x8fe3528550845b))) (q (q (w 0x16f2121c36513d9 0x18c2134c4150842 0xbb601082e38946 0xc96194829304ad) (w 0xd9e17e89f71471 0x2e343cc8bfb0f25 0xc443ca8311123e 0x73c19e82d88753)) (q (w 0x28a43c043af859a 0x81c305879a879f 0x1abc37c8b68840f 0xf7e1ba886287b3) (w 0xc411b8299041d 0x17bc2f88bbb000e 0x19740bd832e8063 0x167a21cc9990e02)))) (q (q (q (w 0x20aa21fc65b0526 0xcdc16c82cd160a 0xda4098816c88a7 0x1a040c480e709f6) (w 0x170c2af844107e2 0x1b6c36e86d70dc2 0x7b433583dd0db2 0x109c1e5804903de)) (q (w 0x58429e8047043a 0x15ec4dc854f0072 0x73c16680210a76 0x1abc38b8673067a) (w 0xebc35a87110cea 0x201a01cc2a1002e 0x1f22023c0210c36 0xf84601404983d6))) (q (q (w 0x4f40c740e787d2 0xf040d588bc8263 0x3d4247416d8792 0xb3431c867a8313) (w 0x25c02641ed8042 0x58c14282130036 0xbc416e810f021a 0x234435c867904e2)) (q (w 0xb2c01086f10dee 0x228a00dc0ed0186 0xfb2026c49d12aa 0x1a9a015c02b086a) (w 0x142c019410d898e 0x58e010848913ce 0x2e644a780d70251 0x17c254831101f6))))) (q (q (q (q (w 0x4a6010862c81af 0x17142f441ef8afe 0x16c400442138b0e 0x1bc5c742718b4e) (w 0x6de35081b6850b 0xc440798c050bf1 0xda630688ae8543 0xf241e183890e75)) (q (w 0xf7615983c08797 0x2a221f0c9df0f71 0x6a41e443e98942 0x1e9c50a8ad8884f) (w 0x11562bf82e2886b 0x6d6042808d0369 0x1e620bdc17b0a25 0x4841fe445f92c6))) (q (q (w 0x19a44bb41218802 0x12061b4880d08d7 0x1204243cb971121 0x3ec5068a268903) (w 0x24a432e8be502f6 0x22a20bdc395069a 0x18ec53244bf97ea 0x3cc49c8b71078e)) (q (w 0x2efa26cc2c30b5e 0x29941e3405380a6 0xb0c0d0877100b2 0x13e6240884f061a) (w 0xa407b88410121 0x11341aa89331396 0x12fc2a083690ee2 0x13e429f823d0342)))) (q (q (q (w 0x120442782c3061a 0x21ac4e58c16847b 0x8ec11e8a6505f2 0x1dc427c853f12e6) (w 0x1204427830d0586 0x18ea11ec7b90b26 0x2142c985ef175e 0x8f422f444d88ba)) (q (w 0x117e2518a0e847b 0x1ee227cc3590f71 0x1dc411e88b1152a 0x8f6240884f0586) (w 0x224227dc35916dd 0x2034010898f0c16 0x1ee228fc8af06d2 0x213c16188af09f6))) (q (q (w 0x2aec3dc45218902 0x120442782c30ee2 0x14f628f86631162 0xeec3dc8bb313bd) (w 0x22c4240884f0ee2 0x14f629e851f0cc6 0x73c1338241036d 0x168403187c90fe6)) (q (w 0x7e446886ab154e 0x3a402e845d0c76 0x1ca448986af0d6a 0x21fc3b7860b1122) (w 0xda440682cb0422 0xe1441d838f06c6 0xb0c1e289750126 0x14f43dc87711162)))))) (q (q (q (q (q (w 0x2094240884f097e 0x147c33188af047a 0x1442031c5210f32 0x13e403141b792ea) (w 0x18e240884f115e 0x1dc424083e1109d 0xa540a28bee847b 0xb0c5f2832d0462)) (q (w 0x12044278063066e 0x17a42e48bee84cf 0x298c2db84db09de 0x20ec19e88af0fe6) (w 0xeec11e81b504ce 0xb0c28c8369101a 0x213c18c859300c6 0xc640b641b58902))) (q (q (w 0x9d43318260847b 0x2fbc2e3859d1162 0x136c27785e91122 0x16dc3cc84cb09da) (w 0x22bc3f98b6f14c6 0xda4406833d0f72 0x213c03183370586 0x22f2130c5930902)) (q (w 0x6d41e289cd089a 0xb0c130883b010e 0x12044278063066e 0x22f2031c7b90ee2) (w 0x4d44944087858e 0xf220dac8bd0122 0xf72043c3c3010e 0x21c0d289df117a)))) (q (q (q (w 0x233c4484087868a 0xda440680210c16 0x18c3eb84bf0afe 0x12bc5334063915e) (w 0x99e25a83e684c3 0xc6402f84af0259 0xdfc19643dd8342 0x2f7c47283c687c3)) (q (w 0x2cb4412883b06fe 0xda440687710ebe 0x5c42780631146 0x15c0f443e78f32) (w 0x23429f89fd046a 0x62c22685d714ca 0x18c45183690ee2 0x26ca02bc5930586))) (q (q (w 0x60c4728a37008a 0x2d241b1842e8317 0x134c02b818b078e 0x16a435b8bef0d26) (w 0xf9c4af890b0b6a 0xb0c22c85930be2 0x228c1b4880d0ee2 0x1e6400b884f00c6)) (q (w 0x109c3dc4057915e 0xcdc03188a30586 0x1e6400b884f00ae 0x22bc2d7892a80af) (w 0x18c45182c30b1e 0x15c3cc8017109e 0x15e457860b1122 0x845fa8a891151))))) (q (q (q (q (w 0xda440680570fae 0x1e645cb88910942 0x14d416a889a80af 0x18c45184591692) (w 0xc43938b568317 0x62c0c18a37008a 0x16a42da8bef09a6 0xb0c22c88250be2)) (q (w 0x22a42bf87d7061a 0x213c23380570c12 0x1be403188a3002e 0x15dc35b86930d5e) (w 0x1e6425080210c62 0x228a018c369101a 0x18aa0c5c063164a 0x209418687d70afe))) (q (q (w 0x2c1c3f981cf129a 0x203406180571152 0x5c42784a106d2 0x18240c580310f32) (w 0x231a018c487115e 0x1cb429a40578b9e 0x14044a985cf0bb6 0x25fc451418b89a6)) (q (w 0xc63dc803100c6 0x18e00781e1065d 0x19740318a570659 0xc445740638cb6) (w 0xf0c16088bc8063 0x78618c834702da 0x5c1b4c60900c9 0xc00583e78e92)))) (q (q (q (w 0x68c4c14427801a 0xcc21384b30e3a 0xdfc3988617007a 0x340058003060a) (w 0xfc02089d30ef2 0x5c3058916884f 0x224040842701aa 0xc141bf87310116)) (q (w 0x104006800b0006 0x5c0a44427807e 0x296421387748293 0x1d4c04580890102) (w 0x10be12e8274884f 0x1c72240c5050a39 0x2f2a243c1250346 0x28a225fc753060e))) (q (q (w 0x182c3ba44f98afa 0x1824544876c8a23 0x2c00187490942 0xb0c4cf451d801a) (w 0xf428e874b061a 0x19943ab86170082 0x14763a987750a22 0x14743a3830f0601)) (q (w 0x10401f86650eae 0xe2c563451d8ea6 0x34001800b0e12 0x125450c87648a3f) (w 0x1d2c2bf8a290926 0x1d3c30485f90eda 0x1d1c38480810086 0x147428f8731002e))))))) (q (q (q (q (q (q (w 0x14443a487530eea 0x2334006800b0006 0x147c39880170e8e 0x1d4c020803f0a3a) (w 0x2c00185110e92 0x184c18f451d801a 0x2e645c687648a3f 0x84428f87530086)) (q (w 0x34001800b0e62 0x1d3c4338a0e8a3f 0x147c3a582790622 0x2c001851d0ea6) (w 0x1d3a13cc519001a 0x12743a388cd141e 0xfc13c8749002e 0x1cc428e87530082))) (q (q (w 0x9e600680030016 0x283c24a84810ec9 0x5c3a388cd0e9e 0x9e43b485110e92) (w 0x1d4c0218041007e 0x2c38487310a3a 0xfc180800d0006 0xc1213cc7530082)) (q (w 0xfc13c86450742 0x1d4c04580890082 0x23a213cc4270642 0xc3c5078493091e) (w 0xc01f800b1796 0x14743a98043001a 0x9e613c84bf0e9e 0xf424e891b0ed1)))) (q (q (q (w 0x18b42bb84930086 0x34001800b0e92 0x246a180c2790c3a 0x10c01e81290aee) (w 0x121a182c74f0926 0x124c180830501b2 0x2c006803d007e 0x183c11043058006)) (q (w 0x18b400680030016 0x2c18288e912aa 0x18740068003007e 0xc06180849304f2) (w 0x5424c848f0ec9 0xfc00584930602 0x18bc021800d0006 0xf12180c2790c3a))) (q (q (w 0xad418e43058586 0x108a1d0c3c50786 0x1dd4241841b0b6a 0x109e2be8a1a8847) (w 0x1206161858f0be1 0xd64321824b1109 0x204001800b0eea 0x23a2125c4230112)) (q (w 0x88450d8493024a 0x1dd44c98609120e 0x1cc41cf86650e12 0xfc00584230496) (w 0x10401e800d0006 0xb9c04580890086 0x1dd201ec30104f2 0x50a01ec03d14c6))))) (q (q (q (q (w 0x1d40ad8153069a 0x105c210877504d6 0x204001800b007a 0x144448b403d8112) (w 0x6a406a8731002e 0x34001800b0346 0xfe04580890102 0x182c306897f01bd)) (q (w 0xf4001800b0eea 0x286c13c403d807e 0x1062d385e6807f 0xf601e84e70ee9) (w 0x15dc30482290441 0x543ba86630e12 0x34001800b007a 0x73c4a640438602))) (q (q (w 0x127401f40818186 0x543ba860b0e92 0x34001800b007a 0x2c006871d0086) (w 0x73c23840038006 0xc2005c2cb11d6 0x15642eb400d8b02 0xfe2ac83f4807b)) (q (w 0xc2021c5cb0061 0x15c401840898ad6 0x3562b680308117 0x83a110c56f0061) (w 0x1564106420f8ab2 0x8a62ac8758841b 0xc2125c5870061 0x80c018426b8b16)))) (q (q (q (w 0x9e62e280308407 0xc2180c5d10061 0x173401843f58baa 0xfce1f980308847) (w 0xc20fec1fd0061 0x80401844718ad2 0x82610480308403 0xc2102c2050061)) (q (w 0x27c4018448392aa 0x12fe5298030890f 0xc2288cab10061 0x168c018451d968e) (w 0x148653b80308a3f 0xc229ecb7d0061 0x2bbc018454992ae 0x15465c080308a9f))) (q (q (w 0xc22b4ca8f0061 0x273c018456b8b06 0x15be4e480308adb 0xc22b8c5730061) (w 0x2694018457395da 0x2a605480308af7 0xc22c0ca330061 0x291c01845838d0e)) (q (w 0x162e30180308b0f 0x284210cc2190061 0x22ec01845978ab2 0x16c655780308b47) (w 0x302a2deca930061 0x15d401845c58ab2 0x172e5d380308aeb 0xc22c2c5850061)))))) (q (q (q (q (q (w 0x2aa401845cd9442 0x17564f580308ba3 0xc22ebcb890061 0x2b0401845898b12) (w 0x18565f080308c07 0x5ea109c2130061 0x1564226417b8ab2 0xc64f18030889b)) (q (w 0x15662e7838d0cbd 0x1284315c60b0e91 0x13dc32a463d8e6e 0xd4c18983c88cd7) (w 0x9ac101808a8cdb 0x164c22e88168ce7 0x1ce400b862a8cff 0xf9e30583e68c57))) (q (q (w 0x2052340c4a70911 0xa2c10543b7876e 0x1a3e00188b88d0f 0x22f2048c0030121) (w 0xc46546918006 0x1a8600189348d33 0x261a352c0030e59 0xc4a046a78006)) (q (w 0x1b5e00189668da7 0x273236cc00312dd 0xc4ba46db8006 0x1b8600189988dbb) (w 0x24f2373c0031471 0xc53246f18006 0x1bde00189b08de7 0x107a209c0030825)))) (q (q (q (w 0xc4a3441f8006 0xf4e00183d28df7 0x29a234ac0030d29 0xc3c547018006) (w 0x1c7600189e08e13 0x148228fc0030a3d 0xc4ef45218006 0x15a600185688e43)) (q (w 0x238a2b7c0030add 0xc0a647278006 0x1ca6001873a829b 0x2c722c0c0030b01) (w 0xc2d1472d8006 0x1cce0018b708b47 0x30e2147c003051d 0xc11a473b8006))) (q (q (w 0x1b7e00186de846b 0x63a0fcc00303f1 0xc2c4418f8006 0x1a600180688b13) (w 0x2d620b6c00302d9 0xc1b347478006 0x1d2e00189ba86cf 0x4c2073c00301cd)) (q (w 0xc21c41318006 0x5ae001816a8873 0x136221ac0030869 0xc0db44d98006) (w 0x8f6001823c836f 0x21a0dac0030369 0xc0c540878006 0x78600181e08317))))) (q (q (q (q (w 0xf2a3a7c0031549 0x6fc0a040038006 0x10421e5c00f049a 0x27643e682810132) (w 0x841788a9d02d2 0x242140c1f10596 0xf0c14581710156 0x1d2c0418ba28823)) (q (w 0xc441508bc70bf2 0x1d4e18885cc8543 0xd8c3f280e30099 0x1824450404d8926) (w 0x20da3abc1c90eab 0xb7441082cd1182 0xf6c1404759929a 0x19d435788d11296))) (q (q (w 0x120a1edc6b50e22 0x234449b83db01c6 0xb1c379475d8d5e 0x1da61e187658792) (w 0xebc3f7476d861e 0xf2441b82bd0eba 0x20843b38877010e 0x1e541d389b50eda)) (q (w 0x1dc63ae89f48edf 0x1fbc3b881b5106d 0x21dc15e82c70566 0x20843ab88a70ece) (w 0xd641d389b50eda 0x45c54d47758f2a 0x45e12584830d22 0x2f45838a0515cd)))) (q (q (q (w 0x1d743b887590fde 0x154428e8117106e 0x1dd41e283631242 0x26d43b688210ede) (w 0x125445a87b506b2 0x228457286310926 0x1d9c43b88a70c12 0x1e541d3888d0042)) (q (w 0x263208bc7570422 0x2ff4318871908d2 0x1d662bf80211616 0x1d623aec30f15c5) (w 0x16c01583ff07de 0x1484257884108ba 0x20843ab888d0a82 0x1ccc0db82c70eba))) (q (q (w 0x7323acc755176a 0x45c3ac88b50c12 0x1e5401088a50422 0xb0c27d87b4822f) (w 0x1d6637983c6839b 0x1db41e083870e65 0x45c0e687d28ebb 0x2baa08bc8a50f2a)) (q (w 0x73635788d10df2 0x14440a28a711685 0x16bc31d41458086 0x6dc0a285791142) (w 0x225c3308577176a 0x14420a2c2c3039a 0x16dc33085770af2 0x182445081cf0fde))))))))) (q (q (q (q (q (q (q (q (w 0x30c0108145129a 0xcba0a2c2cb0586 0x76c21741cd8d22 0x73446e8073000e) (w 0xd5c58384db098a 0x2bd42bd40738586 0x2a140e68897106e 0x190c26584c3098a)) (q (w 0x225c27b857a885f 0x24dc364865501c6 0xd1c41b863906ea 0x1cf433b842f066e) (w 0x253435786b711a2 0xbcc03987ef039e 0x9e4211863b08a2 0x17c40a288a70af2))) (q (q (w 0x19842bb85e90b7e 0x1d5416180210186 0x16fc335857a80e7 0x7ac07188970ae2) (w 0x10be22489370d92 0xd1c41b863906ea 0x10ba262c021066e 0x8431c8375067a)) (q (w 0x144605f8332885f 0xf122b8c6530116 0x406080817d02e2 0x5c61f985710af5) (w 0x225c515864b0e99 0x20dc09f810102e2 0x1be439e84c5085e 0x73c4a686af11a2)))) (q (q (q (w 0x2d0c45087ef0af2 0x16bc2d485b50b6e 0x2ae4330857700e6 0xb9c1658145114e) (w 0xb0c06181070042 0x20843a787b480e7 0x45c44688a500e6 0x5163048ae480e7)) (q (w 0x2294010888d0cc2 0x512039c073022e 0x1b9c1cf41178422 0x1bb40c086e1051a) (w 0x51632d86590bd2 0x5c650b851d0809 0xa74392804b02c1 0xa1c2ca85ed0b86))) (q (q (w 0xffc1f7855f0b7e 0x252c08885a107ae 0x5c4125853b137e 0x84049845d00b6) (w 0x12e38886750f2a 0x20841ed804d0a91 0x1824450804b0e5a 0x1abc35a88d10e2e)) (q (w 0x124c00b876710ee 0x229c08b8631092a 0x12e010884b04c6 0x20dc3da817b0c29) (w 0x12c4a68a3d1042 0x1e5408b8631116a 0x212c13188a7002e 0x1cc452888d0042))))) (q (q (q (q (w 0x512025c8a50eae 0x1684026c24b0086 0x11a43888b831296 0x7246108a290d6a) (w 0x229c30488a115ca 0x844010884b04c6 0x2f3c00a4111911a 0x167c05d832b04aa)) (q (w 0x171c0cf865b179a 0x13bc17981178872 0x5c3ca864309b6 0x844258263114e) (w 0x22d45144161869a 0x16a42da82f301fa 0x98c4538ae502c2 0x84444680211096))) (q (q (w 0x1ed408888370c12 0x2294039804b017a 0x147445a8b688097 0x16a41798a7107de) (w 0x13dc2b782970442 0x152429e86590e3a 0x26fc13585b50086 0x1abc35a86f90e22)) (q (w 0x98c45381cf075e 0x3f62d0888d0042 0x44607e85b70fdd 0x16ec179863f0261) (w 0x4c6452834d0b5a 0xbcc09e809f0871 0x16d431f834d04a6 0x16bc4508111106e)))) (q (q (q (w 0x212c13188a7114a 0x12c3e9802100e6 0x44644687b5017a 0x5120b0c5770289) (w 0x20820b8c04304d6 0x270c033883702f6 0x18c20bdc1cf067e 0x1ad4388894b08d2)) (q (w 0x73c0b8857902f6 0x1e543f786091142 0x212c13188a7002e 0x5ee44687b50042) (w 0x6041508293073d 0x2d1408b865b0b3e 0x76c00a41178b8e 0x13bc08b82f2802b))) (q (q (w 0x5ec1ae864309b6 0x229405e87b50222 0x98c45380170f2a 0x223401080731096) (w 0xe02088c04b0fa6 0x136c27780bb002a 0x283200ac34b037e 0xb344108837072a)) (q (w 0xf9417941178596 0xfbc0b189310806 0x5142df85c70abe 0x18c4249805f0b26) (w 0x45c16d86af0e2e 0x14ec2bc80170f2a 0x98c45381711142 0x5ee44680211096)))))) (q (q (q (q (q (w 0x15e40bd88b50c61 0xcdc0b886091142 0x844258263114e 0x543f7417d911a) (w 0xce419f87b5106e 0x15e44a2889702f6 0x190c30481711142 0x229c00b879502fa)) (q (w 0x2234010884b04c6 0x6fc6078130802b 0xcfc3da88370fde 0x212c00b87950672) (w 0x1f4c0888015111a 0x4c645280730096 0x29c40e789bf0085 0x16bc2da8b431142))) (q (q (w 0x1ad438885b70fde 0x5c3ca811705b6 0x22340108263114e 0x1c742de41178b42) (w 0x152429e86e102e3 0x3f441b8a290af2 0x16dc2d787ef1142 0x22340108263114e)) (q (w 0x540988117116a 0x212c02587d30222 0x229430588a500e6 0x19942bc8128802b) (w 0x16a413c85e88097 0x167a039c26b0586 0x129c24140fd84f2 0x45e02186588223)))) (q (q (q (w 0x622098c4a90149 0x664369417b87e6 0x54063417d8eba 0xc645244015914a) (w 0x27dc37985cc818f 0x1b6a0c4c203061a 0xfcc2c341998e42 0x9ac02f858084ab)) (q (w 0x6ae0d5851e84c7 0x18a0b6c34102d9 0x83a031cbb50332 0x3cc4c241998532) (w 0x27c3508154850f 0xa865da81b6813f 0x1ccc0ff8a011271 0xadc154809085e7))) (q (q (w 0xce62be86608553 0x8401982070f39 0xd0600a866908be 0x214a081c0210205) (w 0x541a0878712c6 0x157a019c0210066 0x220a1a0c441088a 0xb0c063434b8c12)) (q (w 0x5421a88728703 0x21ba1edc49d092a 0x221c1ed842f8c16 0xd2c43d85790c62) (w 0x1eb21edc8830042 0x26fc41785a10836 0x1c7c35c81cf075e 0x841a087190e1e))))) (q (q (q (q (w 0xd061a5887b0af2 0xd043f381f70f59 0xf6c4418663002a 0x21bc24a887283ef) (w 0xd06443860b0f4e 0x1e3443980570d49 0xd042178017092a 0x18c44418015110e)) (q (w 0x7dc42186690cca 0x841a5887b0af2 0xd2c43d85790c5a 0xd2c43d40578042) (w 0xed202bc0570a76 0x14820fbc6f5162a 0x2eea1a0c88700ae 0x16a40c585b50012))) (q (q (w 0x12dc02f858b16ae 0xd0442180170f1a 0x21bc443805704d6 0xfcc045418b8c16) (w 0x41c30580648683 0x10ba1a5c8430316 0xf7a1edc78d0942 0x38c05e882f067a)) (q (w 0x244409681e10fce 0xc640d789af1032 0x17c1a583df8b02 0x15c135849307b6) (w 0x17c1ef434b8316 0xf6e02b826b096e 0x1eb21efc4e71229 0xf7c3d6441b8352)))) (q (q (q (w 0x15c0c443df8836 0x60c1a383048837 0xd8c1ba8a43105e 0x3b40618b5108c2) (w 0x12ac258887310de 0x106c40c83df0596 0x110c01083db0f1a 0x210a1edc34b0316)) (q (w 0x62c1a583db09ea 0x1cb41d489f68317 0x26244c084a310e6 0x8442180330cd2) (w 0x80c0c5801510f6 0xce02b818900ae 0x258c0f580c70f19 0xb0c4438663006a))) (q (q (w 0x15c13584430a42 0xcc40c818b002a 0xd1c161823c8067 0x14844b18886806b) (w 0x1e340c5801500ae 0xce019882f006a 0x210c334898f085d 0x62c00a80210066)) (q (w 0x198c29088868067 0x1b32063c6691086 0x62e00980110012 0x27a2019c6090065) (w 0xfa43c6423d84f2 0x134c304897d10f6 0x16d45ee87ac8697 0x116411e834b0316))))))) (q (q (q (q (q (q (w 0x10bc01987cb0042 0xce02b80c7002a 0xc42d485b50315 0x5433288870b16) (w 0x92c0194031818e 0xce02b80311086 0x31e36d8bb50e41 0x521a5c4b10029)) (q (w 0x137c00a41a98352 0xf6e25980148753 0x521efc5250029 0x69c00a441b89ce) (w 0x68e0d18014834f 0x5221ac4e10029 0x138c00a4441889e 0x111627280148887))) (q (q (w 0x52227c4dd0029 0x140400a445f8a0a 0x12c6281801488d3 0x52259c5090029) (w 0x149c00a44c58a0e 0x137e294801489bb 0x5222cc4590029 0x14ac00a445b88b6)) (q (w 0x12de25b801489c3 0x52255c4ab0029 0x129400a44ad895a 0x138e2968014894b) (w 0x520d7c1af0029 0x134c00a44d189a2 0x135626a801489a7 0x52272c4ff0029)))) (q (q (q (w 0x66c00a419d833a 0x65e0cb80148337 0x520d8c1b10029 0x14e400a41ad835a) (w 0x13fe297801489cf 0x52280c5330029 0x14c400a45038a6a 0x5629b80148a0b)) (q (w 0x1452283c5190a25 0x146427845098a32 0x13ce28c84f289e3 0x2ba225cc5190971) (w 0x163c55645138752 0x5ae042816a8a2b 0xe0a033c33f00cd 0xc34001438388a2))) (q (q (w 0x5ee257817a8007 0x7e21c0c5930701 0xc3c0be41f98106 0x18e1c2806282fb) (w 0x2482179c31905e5 0x20c2c445198392 0x136618c84d88a3b 0x62a0f9c62503e5)) (q (w 0x110c22c84d3047a 0x10bc0198021131e 0x6bc273418b8496 0x25ec439451f896e) (w 0x17ba292c4930956 0x24436985278846 0x139c0ba81b10a53 0x1164292852b89fe))))) (q (q (q (q (w 0x840c5898f0496 0x2002019c42f0066 0xce019818b8c1a 0x1014201842b0011) (w 0xe8c12a88868a4b 0x1ec204840b1412 0x10bc206807900fa 0xda401988430062)) (q (w 0x210c2178467002e 0x11642f840318066 0xc402b818a8067 0x15e22c84fe8063) (w 0x110c32140798752 0x1f622f8b4480f7 0x62e28080ad09fd 0x1b7212ac3f30d01))) (q (q (w 0x113c27f436988b6 0xc444143a38882 0x154407383fc8063 0x11641a584e507e6) (w 0x154c22d84048813 0x102e25784c50122 0xff2206c45907f9 0x13fa217c3f30956)) (q (w 0x116400a452d88be 0x116c0d880148a5f 0x14ce0ce80908a63 0x14d63bf80170fc5) (w 0x214229bc61d0cc1 0xe2434a45398c1a 0x14122b7c3c30792 0x166c00845718962)))) (q (q (q (w 0x9c21d80df027e 0x5f43b64147828e 0x10ee2d7864282fb 0x44009800907cd) (w 0x60c27343e795f2 0x162630b86608b03 0x139a2c5c1b10de5 0x198c4bb45958882)) (q (w 0x16f601886848b37 0x1fa2e1c0310dd1 0xc4341407f8062 0x185601886708b9b) (w 0x642325c0310cdd 0xc45a041918062 0x38601880e08ca7 0xa9a335c0311755))) (q (q (w 0xc431b42a78062 0x7ce01881f28c6f 0xa0200dc0310035 0x75c3f540318062) (w 0x52440288330f9e 0x6420ebc6650676 0x19f447c8371012e 0x23441b9851b1456)) (q (w 0x8416682db0d5e 0xa0630d8980812f 0x452020c2790081 0x8433042db89aa) (w 0x2042337cb9306e3 0x19be33786718c1a 0x225233ec57f1451 0x19be33786838c16)))))) (q (q (q (q (q (w 0x165c31846859166 0x92c20445978afa 0x9b2204c3f30d02 0x452227c44f09a2) (w 0x6742944681886a 0x29e401245298362 0x14a421784e7080a 0x116412584ab07e6)) (q (w 0x1b3622c85288d4b 0x154c53e819b0ae1 0x10141f182050026 0xfcc21784870ad6) (w 0x92c25b84590aa2 0x16c3798a12840b 0x3ec18781af0256 0x122c104840a8ae3))) (q (q (w 0x12dc07d848707e6 0x2a843104209840a 0x110c1f3440b8422 0x4f404f448789a6) (w 0x122e24d888a813f 0x8da36dc71d0bdd 0x1642fc46e980ba 0x1c9622f865c8ddb)) (q (w 0x140a019c5930065 0xf12396c1a909aa 0x116c00a47558352 0x1d7622c84048eaf) (w 0x20143998a971539 0x198c44a860d0b9e 0x5044194767816a 0x9d448682a503ce)))) (q (q (q (w 0x1c4c2e3859d112a 0x1d9c269807b0836 0x1b141088357160e 0xed4318862d0e3e) (w 0x223c2be86190b7e 0x13cc11881b48283 0x25e20dac34704a6 0x11642c042318b6a)) (q (w 0x73c08184930dd6 0xd7441987eb141e 0x1944478665069a 0x243440287b10c12) (w 0x13fa279c8930c86 0x1bae22c858189ca 0x124c24d84a31116 0x194279823109ea))) (q (q (w 0x18ba279c8930c12 0x6c40484767816a 0xa7c032476d833a 0x1dbe36b85ec853f) (w 0x14b23b8c3f314f9 0x1222296c493016a 0x6c4001477588be 0x24c0f947798de6)) (q (w 0x174e14685d283e7 0x14c42ac85330029 0x52299c45908be 0x1c4a3c5c19d098a) (w 0x122a3c6c4d30886 0x13dc27f47958d4a 0x1e8e23481168f33 0x242299c4ab0a65))))) (q (q (q (q (w 0x230c44747a5834e 0x243440280211542 0x1eb622c84e68f4f 0x28a43c884930346) (w 0x18243f5888f0072 0x20143d8851314c6 0xffa01cc57d121a 0xe43e747b588b2)) (q (w 0x199444986691066 0xae401940398f4e 0x224c2db80390cd2 0x19a422c47b78f4e) (w 0x1c742f647b98f4e 0x196423484b30462 0x225444986690f72 0x1ee601c87a70cca))) (q (q (w 0x157c1f785930819 0x250c38b849307ae 0xebc0e786af1452 0x182444785790a76) (w 0x1edc3f587b90b7e 0x1e9c33488930072 0x243440288330042 0x11a4118804c8073)) (q (w 0x13ca026c0430cb2 0xe9c02688950a26 0x103628e8574809b 0x3092026c04d1125) (w 0x224c0a2823114e2 0x20141d381290aee 0x10c0268669121a 0x7f41f587488253)))) (q (q (q (w 0x1f3c1a0817b0b06 0x102c05a888b00ca 0x18bc4c089630aee 0x19a409488950c5a) (w 0x24344028021009a 0x2a40798584809b 0x13601c804c8253 0x217c2df83630cb5)) (q (w 0x201440e889503ee 0x1eac13b440b921a 0xafc27784db00d6 0xcdc19f87eb0f62) (w 0xaf40a0865a84ef 0x9dc4238063070a 0x190c48688050872 0x1c1c18e4063866e))) (q (q (w 0x1c8454f814d0dba 0xcf45da87b10fd6 0xcdc03188331826 0x8444868805103a) (w 0x22542a088930816 0x182445940638b42 0x68c5a54141915a 0x225424a87bd15a6)) (q (w 0x22cc337879d0c16 0x22cc5c98a290cd2 0x9de0d187bc829b 0x1c74017817f0249) (w 0x110c2698a3107da 0x101c13b84e7002a 0x150422c859300be 0x225400b879d096e)))))))) (q (q (q (q (q (q (w 0x1f6c45986690c16 0x5364598b85029a 0x9de1018bd70b45 0x24ea100c20112d5) (w 0x5ae13080fb02d6 0x139a130c05f0ad1 0x25da15fc34b089e 0x136c5ca4439829a)) (q (w 0x12fc347811a889f 0x2e1451488710aee 0x33c0c080bf0e3a 0x4f404f8bf70666) (w 0x53424e813f17ca 0x1e7432185b504da 0xd343058895002e 0x204208dc44f14c6))) (q (q (w 0x10e6341860d0872 0x1c840f58a4b0789 0x12fc1f9808b11a2 0x2c44f86af0aee) (w 0x128c5b2875f1452 0x20a427d85a10f3a 0x1d3c16188950c86 0x10e4429860b06b2)) (q (w 0x22b441f82cd067a 0x183440880210c12 0x51c1bc4439889e 0xd4043809f0776) (w 0x4f432188531252 0x10e41a6860b0236 0x113c30688110fee 0x21e24e8a88806b)))) (q (q (q (w 0x1a0c08dc49d0cf9 0x18344088609115a 0xd3459c826c86f3 0xde43ed8439006a) (w 0xd62278a630fee 0x37c08f811d0465 0x69c00381bb09ce 0x1c74048825908b6)) (q (w 0xccc0c080bf0526 0x4fc04f8be517ee 0x190c2da826d027a 0xd4227834d0c16) (w 0x12dc27340bf80a2 0xb545a5411d8346 0x1d3c0d4872d1052 0x4743ce801710a6))) (q (q (w 0xebc35786f908b2 0x190c44a85b504da 0x182445680350c16 0x20fc0288811089e) (w 0x1f6c1ac825f017e 0x225400b868510a6 0x1e7453187f7057e 0x113c01a8459023a)) (q (w 0x214c00b8682817f 0x4743ce80bf0352 0xd6227803508b2 0x263c05fc4590239) (w 0x225400b814d0f3a 0x94c1ac860b10a6 0x106a08fc0350042 0x47c276889508d6))))) (q (q (q (q (w 0x94c043841a823f 0x22b4010860b112a 0xd6430688110c12 0x19843ce4087806a) (w 0xb0c03984fb0af2 0x204401080870fb6 0x2254304860d115a 0x214a01ac0350c16)) (q (w 0xd63388035023e 0x2c02043c0211475 0x1ccc096411f8396 0x28c04e84008377) (w 0xc341018be2813b 0xb0c3bc83c08147 0x6bc1e34233861a 0x198c24c899c84b3))) (q (q (w 0x17c25a812c84db 0x17c4b98198857f 0x9c0ab41998bd2 0x19142cb42d582aa) (w 0xeee157873286f3 0x179a21cc9630f35 0x342d9844f88b2 0x646151819089db)) (q (w 0x145a151c5290a05 0x105422085030302 0x13ce1a587ac89df 0x140a28ec1a9086a) (w 0x9e459e455f88b2 0x111620d844509aa 0xa9a0fec1fd0681 0x67c516427f84fe)))) (q (q (q (w 0x2d6c37083970732 0x1d5a1ccc349018a 0xa6c23f4569835a 0x197423fc6e70dc2) (w 0x116c04845758cb2 0x161612f835e8b07 0x19640c5847f0a01 0x4a223fc4ad0e4a)) (q (w 0x17c06b8267007e 0x6b40cd809084cf 0x165e02c87588337 0x16ce2fc838b138d) (w 0x1a7a179c3bb05e5 0xee422643bb86b2 0x16cc1888a5b0de6 0xbce13182f30006))) (q (q (w 0x113602f84b70255 0x89402c86f305f5 0x48a17dc2f30622 0x48e18889390e66) (w 0x25ca064c0f30192 0x276c5c586fb0e52 0x14fc3998311096a 0x98c06b803f0192)) (q (w 0x8ec17c89c68193 0xc0a131c7290122 0x25cc39483038712 0x6e617983110372) (w 0xb409180f704c5 0x164c29f82f30622 0x48c06287b084c7 0x324131874901e6)))))) (q (q (q (q (q (w 0xf1a064c5930372 0x7fc39982f30446 0x13641b041b98622 0xb411182271266) (w 0x6e41dd8a8106fe 0x32423381fb0622 0x32609182f305c2 0xeec06487010f75)) (q (w 0x7fc399812303f6 0x7fc39980030622 0x32417c83c68193 0x88c18881ff0e66) (w 0x1ca44cf40c985e6 0x32606483110606 0xc4417d81130b2d 0x32617980c9045e))) (q (q (w 0x227a089c4951451 0x48e06488490eb6 0x3244248563113d 0x6e42bc82608373) (w 0x150403280d30246 0x324424889f020e 0x304444c41238f66 0xb1402941238246)) (q (w 0x1b7c2aa85f080a7 0x17e45e38083058a 0x1cec188859107ee 0x48c02f8129007e) (w 0x6e433f85f88373 0x48c02f8129007e 0x19fc01f82028373 0x48c18885f906ce)))) (q (q (q (w 0x145cd83ec845f 0x89c11185f084c3 0x164130842b0866 0xc440dc81230bf2) (w 0x3cc4ad8235045e 0x8d2079c1230622 0x8bc07987470622 0x3ce09185f90106)) (q (w 0x23c376874708c9 0x8bc091831101e6 0x48c188840c81e7 0x201a111c0f303f6) (w 0x11940e08c0d1286 0x20d4111853b0af2 0x3c0fd86ed0756 0x226411783d701e6))) (q (q (w 0x32442483110372 0x12bc05240f38246 0x3143d441238622 0x6e607981230192) (w 0x6e439880cf0f51 0x3ec4a780c90246 0x3ca091c0f30622 0x6b409541b9941a)) (q (w 0x24ec226422380b2 0x3ec18884ad0446 0x3ec3cf422381e6 0x233c01c422781e6) (w 0x3ec30c816b130a 0xb40b982348073 0x89c18880f3014a 0x195c2f7402d8372))))) (q (q (q (q (w 0x186401c816b0aee 0x48c4a783d5150e 0x4640dc86f10446 0x3ec49d80ad014a) (w 0x27cc10180d7044e 0x286401680f30622 0xb607984af01e6 0xe602f84b70eb9)) (q (w 0x2964a583d70f69 0x2b623484d30a05 0xe2011c45d0045 0x8c49940398b26) (w 0x164c38e86df0122 0x35e25885028047 0x123a079c1770991 0x11740fc40fb894a))) (q (q (w 0x48e5e489848233 0x1fd20b5c61f0c59 0x258c3fb41778c16 0x1dfc2b887ec8373) (w 0x106c3d04223892a 0x8be3f18669044f 0x1fd211ac57f0fe1 0x8d431842618c1a)) (q (w 0x98e13087dc846b 0x15a0fec26b03f9 0xd02170c3a90696 0xb142eb42f38496) (w 0x12da17dc5790bf2 0x4a401f873b171a 0x11d43f187f100be 0x1fac3df8535005a)))) (q (q (q (w 0xbec318412982ee 0x1254131802100be 0x1fdc0948535005a 0xcec0bb87eb0292) (w 0x1efc3f1826305ae 0x2f1c04180228253 0xc4413182d70bf2 0x11d401f805f0a82)) (q (w 0x1fda011c7bf005a 0x842bc8023173e 0x288a011c7e304c6 0x8c101826b11be) (w 0x8e3df83110252 0x2e942fb81e30df9 0xc440478a2300b2 0x8c3f887bf0252))) (q (q (w 0x1efc01187f10b1e 0x8c2c787f0811f 0x182444042fb8f7e 0x1f8c13387eb0292) (w 0x8c3f887bf04c6 0x17e402986fc84cf 0xbec13387f7050e 0x8c3f8808f03f6)) (q (w 0x8e09487bf0622 0x14d4029c60b0fd5 0x98c0f787f50046 0x1fc430487f48047) (w 0x1e82011c023011f 0x1f8c0118669017e 0x8c3fa822f0a6a 0x11c7f500a6)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019703812),(1,869298094457823392),(4,128657491853445),(5,32644797613770723289374765),(6,15638241382),(8,128657491853459),(9,128657491853475),(10,999917878492004448),(11,5704785945),(13,103064173140964010541621273),(16,974901),(17,105565398597676),(18,1026937276964839561),(21,125358554259597),(22,100616656592982),(24,3457018417376734261552372058804909469046194180),(25,129754184622176),(26,139654956556414),(27,4353823461293957480455),(28,108862993801312),(30,1144045712696524903),(31,14362927207),(32,1058473471150522470),(33,17114718310),(35,14362771575),(36,1396207697866973237),(37,572013784303411253),(38,116560715481153),(39,62870636594534725597626501),(40,17047134334),(41,139099764326444),(43,122060556402784),(48,756688309946753156),(49,524941587430864157750495707177),(50,1026937271796375576),(51,11363649248705267540013),(52,61964458864777300727275653),(54,66196547783655892404306060),(57,1139539911294394470),(60,1139532766012678240),(61,1139540461855670368),(62,140203504885856),(63,1823983139865886726),(64,93091014735465544235196441),(67,1396146124611698710),(68,130857454583910),(69,127556637737062),(71,11543543852),(72,11678236816),(74,56631627546665),(75,14457078617451731602601359737585041414),(78,1044943978355630221),(79,8117553784117240504468),(81,869297544702009446),(82,881478597270973145073543020580),(84,824251650810232934),(86,9408979008708079255648),(90,116558433886297),(92,70376663736345),(93,968376734759198867),(95,120956816400480),(96,102762089264516544027893765),(99,140200686084253),(100,106115154387097),(101,138552692711449),(106,130857454321766),(107,8117553795110544859232),(109,70374583099417),(112,427414925790639929054189556803552567246871),(114,11437512780695071825939),(115,128657491927237),(120,13208400242012121243718),(121,999920078253449367),(125,968391031161798752),(126,129758144053350),(127,53330676473881),(128,58337607591929471877439634),(129,53330676457497),(130,117659959255191),(134,122608030015634),(136,118211795402854),(137,57180443811893),(138,156),(139,17114579046),(140,92919471153292),(141,454916894383054889),(142,990906277768142944),(143,89464348029135995418124293),(144,8560226107788531015833),(145,77076917049170455245963416),(152,7933059319583089041556),(153,1270061829732941851),(155,576525630402502744),(159,986391685037916307),(160,17046683748),(162,1148548762702774464),(163,39382679711486085583877700247276920973),(164,954832945695694908),(165,130857722839185),(166,1143985232308346933),(174,69824827531329),(175,6491148538203333280464840870477855),(176,1148548762702446697),(177,66196658585723574263423029),(178,869299193969549478),(179,66498963701488990584733843),(181,70377267855463),(182,7121285486749423108249),(184,1148510824316412006),(187,14295597100),(188,1031443075212386440),(189,118207768846438),(190,106115490046105),(194,1148538315999994006),(195,12147957909),(196,106115154387046),(197,999920078052008032),(198,99517413531801),(199,66497856896844568011686036),(200,1947269793086627482792637315137542),(203,88521357631584),(204,4787223126257325746341331168600167),(205,95668317397088),(206,106113677910112),(209,88521223381088),(211,88521223315552),(212,106113677893728),(213,869295344202227814),(214,88520954880096),(215,106113677860960),(216,106113677795424),(218,5132031527436616253312839441317985),(219,1148536115432898704),(220,1144008869862015001),(221,65289115531160426537713800),(223,102815948365981),(230,869298094726135952),(232,15385071002865149321257),(233,1135006623242428562),(235,64079931439113268414636097),(236,70375657218136),(239,127558718431396),(240,9334921798840795529369),(243,1026919682362613907),(246,15237582615918338859061),(249,6287906010875685696251216376569860),(251,33249260523578037876727849),(252,936841641964216460),(254,118208842719334),(256,8560118008751278063718),(257,100616656707686),(258,69218936092636716785778784),(259,83571407069208),(260,70126147114800540237480032),(261,819750800968704162),(262,783718705347706983),(263,819750800901554279),(265,129758144102502),(268,140203571937382),(272,1071984267951915110),(273,4381478374558627328083856367910936),(275,1139532213303115820),(276,100067035111527),(278,6980034585),(280,1139541012484096084),(281,869298094457823328),(282,8412489981624555241513),(284,94905362591999278646140963),(286,1139539913911959654),(287,10957852425724612870180),(289,11437445232199628939305),(293,1908838),(295,576525630268178473),(297,139103993299132),(298,122060220833894),(300,7121298997547969486944),(301,576525630469578837),(304,12148113452),(308,1135037413527871660),(309,15637749862),(310,69825498636343),(311,65289853509022962733056064),(312,130307497607301),(315,828762948092624998),(316,16040943718),(319,14810964783923121415651334),(320,8590729303),(321,7748648030109607269839987846553647),(322,66498779238551853317988485),(327,1148524020469530807),(335,1026937271796637761),(336,140202162528400),(337,70125888882923499357519968),(338,11437553339481406758953),(339,14811038588914364519153670),(340,97318390276254),(351,7859141730651176378516),(356,11437445230550092947478),(360,14499438109751106387972),(361,70375656841257),(362,8117414157133615939717),(365,14832853088),(367,4722897963157522391081),(368,139103120826464),(369,64878166155289),(373,1396149973036613654),(374,57181114638361),(377,14429765734),(378,58337607605444120660992160),(384,140203773485158),(386,869299194304995488),(401,12214255668),(402,860291444220715170),(412,531481386583138329),(416,127557778587750),(421,14564368480),(423,106115557138476),(424,12953559221),(429,16980091061),(436,1148532816898154592),(440,57180309331993),(441,11437512782895235981337),(444,69825901297705),(448,106114214838425),(449,15973785805),(460,9408681745840482754707),(464,477902286077384006811490975896),(465,999917878827917408),(468,139103053717600),(469,1148520721666203814),(470,31133566412665653045903401),(471,1387164214527172653),(474,13208364209366676987945),(475,103366307348534),(485,981888085410554019),(487,810731502790443032),(488,14647192232167689969698),(489,108312768168068),(490,109412279795844),(492,93393873420218248523849798),(493,119311307055200),(494,7932969239342459592852),(495,122610379333728),(496,869298094726373546),(499,9335106463470297022591),(500,531480287071510553),(502,1026937276964839556),(504,21878194247),(505,14430036070),(506,140203772993638),(516,118211795009632),(517,524941587430837135052078809129),(519,33551602663466231138893870),(520,58337681405931764204232855),(521,112710814679172),(524,1139540462862295197),(525,139103053258848),(526,70729281737447804434161818),(527,129203489095812),(529,16040452198),(530,12544182333624451440660),(531,56630754861097),(532,9335106465118758871104),(535,8560257638483480068192),(538,121510330343520),(540,138548666687585),(541,139103590645948),(543,1148548762702799023),(544,14027432032),(545,139103053652064),(546,1076481817513345120),(547,869294244891959449),(548,1396185707433091110),(549,13171443665532405186568),(550,6789163015433339715680),(551,130857723297888),(553,93096623027622780084854820),(554,531480287876816921),(556,1712224),(557,14026940512),(559,140202699579488),(561,1139532766213791901),(564,140202699612256),(565,53332018733109),(568,131404995551334),(575,77077212345711465336086624),(576,1062975420101042345),(577,118761685434470),(579,9335106465118758625376),(581,963886874463207449),(591,100067638771800),(597,14564384864),(598,119311441272928),(600,122610244640864),(601,140202699120736),(603,14563876960),(604,977398781111894113),(606,8449455557607280443525),(607,11745435750),(610,122609976205408),(614,12544222869320035377172),(615,1135008823070081064),(616,121510733455456),(617,139103053766752),(618,121510732996704),(619,14832853205),(622,122610379268192),(623,122610378874976),(624,122610110832736),(625,122610110439520),(626,122610245099616),(627,990910679237263456),(628,15705284821),(629,8154420250116200046739),(630,1071982617006227552),(631,76774907076804417814790240),(632,9298154428528259072097),(633,120960574554208),(634,8523546689),(636,56630754844713),(637,9334921792793481552025),(638,12913153249393756520478),(639,999920078052524128),(640,999920078052130912),(641,999920077515260000),(642,8191345279406278180960),(643,1004422578033639521),(644,1144036915529629793),(648,8633923006041897099418),(649,139103052759124),(650,125907236135081),(651,1144036915530088606),(652,255046176753636891193059483689),(653,93393098625440303915671572),(654,117110941655136),(655,990906280184062048),(656,17114341478),(657,1053962173263577112),(658,70730720718609487263498373),(659,1044949474571837542),(660,8560226105037402456160),(661,70125815077932806009831520),(662,77077138536215524167319641),(663,122060287508576),(664,999917877485248608),(665,140202162528352),(666,864785696656367660),(667,57180309348377),(668,12886384704),(670,17114062950),(676,17114316902),(678,1053962173935091798),(679,129208186880102),(680,15772344422),(681,95668116070537),(684,140202632290479),(686,896315288739037236),(687,122060555944032),(688,8043699253277296402579),(691,56631359111233),(692,999917874800894048),(693,8449577159745693040742),(694,130857454723174),(695,7121289990349184671904),(696,7969961819877565210720),(697,118209782161510),(698,1148539963656380560),(701,122060220317798),(704,8117553799512282759264),(705,114910643339360),(706,7084401006900703100973),(707,17114382438),(708,69825968381977),(709,869299743725199456),(714,990910679035936864),(717,69825498619957),(721,6789226070776260657254),(728,1071986465297473638),(734,1783450743219552262),(736,1819515279467397166),(737,1783483732595408962),(738,14362271847),(741,828762947690086502),(742,1765436344710070278),(744,855784546662424678),(745,140203504574639),(746,129208187142246),(747,6752301057431114416230),(761,14093889002892771967038),(762,12214501430),(769,140203303157862),(770,11437553318590417379350),(771,15643388478538002350130),(778,1841997538375368710),(784,1026937274548166740),(788,16912924791),(789,729663412841750553),(795,841837614647162787488695074836),(797,129754184622225),(798,9334782168009349824601),(805,1806001730732261442),(808,103367511432038939215175702),(809,1010261835289832953430967541780),(816,64878166056985),(819,11400511223751936237593),(821,28682973269609710580377168462815193327465792667654),(822,9334921795542730481824),(825,108863933456486),(826,3481897),(827,3514709),(828,3547417),(829,15237560108916392214578),(830,55531243216937),(831,108864805871761),(832,14832803936),(835,819752450236145826),(836,15938536383717355175986),(837,8412670144302153113621),(838,1053962173263740972),(840,106115691405456),(841,3514649),(842,106114751766686),(843,3219739),(844,9408708775686396182672),(845,9371810785588483047585),(846,3481959),(847,1134996177076560021),(848,846779545088639120),(850,8412683688092625584224),(851,122607426191521),(852,3547433),(853,3481901),(854,3416373),(856,2531609),(857,64878166073429),(860,3547445),(861,2393542227302386202213211216969736),(863,3449143),(866,3547447),(867,3383611),(868,26297272802366881110859801),(869,3547451),(870,1044941227227398240),(873,12953460894),(874,3547457),(875,11879686302),(876,855784545856987280),(877,1071984268623028382),(879,828758000290529438),(880,140200551866512),(882,26642923591),(883,140200551833744),(884,8560081976655523119249),(885,990912329042026592),(887,3514711),(888,12819243169),(889,106115691372688),(890,11363649245956488470569),(891,7121285486199130292377),(892,3383639),(893,8560262116790984835204),(896,9334921797192467718304),(898,70729687574825176061419653),(900,869298094457921696),(901,1026909785281298532),(903,3416421),(904,3481957),(905,1053962173800874068),(907,3383655),(909,3449191),(910,11879653534),(913,70375254433847),(914,140202162503776),(915,97318457319579),(916,106114751733918),(917,963859390498111574),(919,810737003167514676),(921,106114550341785),(922,130855843791017),(923,729666712316706840),(924,138549337931908),(926,3383679),(927,544755279439118144216222564484),(930,139102582915124),(932,954852191243370580),(933,95668317429913),(934,12617996332616766644249),(935,1139516820879122589),(936,1396215947962236935),(937,855784545856987238),(938,7121298999746992775264),(943,11363577188362450542617),(944,539798683283568282616250826892),(945,138553297838176),(946,7121303503347157229728),(947,954846692477157473),(948,869298094525046944),(950,106114550341728),(951,1071986467646316702),(952,995415928669397094),(954,1148536666665304160),(964,15906676954),(965,7969961828124573556832),(966,9335106465120100548692),(967,96718788507646094385520672),(970,564564738103475613096670298137),(972,990910679236739167),(977,140202430218336),(978,783714856452989024),(982,120960775880800),(983,128657491853468),(996,1396149973036736550),(1010,1396149973036736534),(1012,138554170384468),(1025,15906676780),(1033,102266795630643),(1046,1135012671696379957),(1048,1135032458342498345),(1056,792721505616273548),(1058,756693258285949060),(1066,139104127500388),(1069,138553766780969),(1070,1135009372758876221),(1073,2287666511357753344020),(1078,67400824559824458830200857),(1080,8590778469),(1084,14295441557),(1086,15906586797),(1088,1135012670756855861),(1115,886458763938104537795170590761),(1121,70376663867493),(1124,1387141674270367764),(1127,64878166155349),(1128,3383607),(1130,33249445000048514215288873),(1131,14563590248),(1132,70377267830825),(1133,53332018733111),(1141,11363649245956354228269),(1143,11363464595622852927529),(1144,886458763938104537794700689430),(1145,1139541012483850294),(1146,819252),(1150,8560320677881603981457),(1151,886400735498763035597200613417),(1152,118760544739473),(1153,100065961246871),(1157,1071984268623225001),(1158,1482836),(1159,1071986469257093289),(1166,64878166155329),(1167,56631627620417),(1169,1135006073687121981),(1170,8449401514412490408072),(1171,97318120980524),(1174,12544177830023884120084),(1175,1531271707766587412),(1186,6980034645),(1189,1603338098971279396),(1190,1387138925356941332),(1192,869298094524989599),(1199,1139538263033618601),(1200,8590786615),(1201,8523620377),(1202,1053967671761666148),(1204,139104127500332),(1206,65893578467996486855803026),(1208,25691703047370651400871958),(1209,8560118009301034098824),(1211,70375254433845),(1216,70376663818327),(1220,64877696319553),(1223,70376663818325),(1224,9371810715761507786807),(1227,7121298999747529744544),(1229,1026919682362122292),(1232,139102583029846),(1235,1139516821281636376),(1236,70124745022643749386526856),(1237,846779546565075101),(1243,1148545462288375977),(1246,94905362591999278646181930),(1247,1603340847884836900),(1248,32644797613767974376046633),(1256,130857454403729),(1258,454916894383153193),(1260,89464311135655545251635236),(1261,1044952224827121797),(1266,11437535325083098603561),(1270,11437445230550361497641),(1271,11437445230550093021225),(1274,1387141124380270633),(1276,119859250946199),(1281,1062977069368484009),(1282,9334975845334053494932),(1284,8590647381),(1287,8590655541),(1292,972895730301067417),(1293,6980042807),(1295,56631627546677),(1298,64878099079256),(1300,6980042805),(1302,463042169349179571497212215443),(1303,11363649243207575085076),(1304,8560284665580145475760),(1307,10330559516384881221640),(1314,9334921800491069710505),(1318,66497856833785376866992273),(1322,1026915284315185189),(1323,131403183644834),(1329,139102986281117),(1333,6980165720),(1336,140203706245335),(1337,819747499144962088),(1338,869298644482179126),(1340,1044956624082018502),(1343,7121289990347640987785),(1345,65289668996545128644722841),(1346,12544200349122673451028),(1349,55531243233321),(1350,7121289985950198530201),(1355,869298093987987519),(1358,11437445230550093045801),(1360,15369666644),(1365,1144019321196298385),(1371,130855843790957),(1375,1058450378587480221),(1378,1148547661311639727),(1382,117657945448533),(1384,855787295844180131),(1390,93394020850040255082283034),(1391,70376663851049),(1392,70377267798101),(1400,90674638939347722522959908),(1402,1396198906136059959),(1404,1053962173263904832),(1405,1053962173263806516),(1406,1139541013557887076),(1411,139102986444973),(1412,120960977461407),(1414,1053962173263822902),(1416,107598382910851810972770345),(1417,13134568225872584024105),(1421,11400664334043095466032),(1423,1053962173263708200),(1424,115457138711701986000511035),(1428,100067638698036),(1429,9335119974267567374380),(1430,11363577188362718978073),(1431,139104126533676),(1432,1139541009933041716),(1433,16980123837),(1435,1139541012483932224),(1437,8590975080),(1438,138554170360012),(1448,28412966877252667945926681),(1449,64878166073369),(1453,855787295844049043),(1457,7121289990348245016721),(1458,29319661241962540315353113),(1460,103367511432038939215175750),(1461,465521676315952699018382164108),(1462,8560118009301033082889),(1463,7121289985950198505625),(1465,118761685434439),(1466,68625776815220554741249453833494872102),(1467,1062977069368483985),(1475,138552827191361),(1486,139104194724045),(1496,8560284665580145352849),(1498,17114341551),(1499,576516284150521881),(1500,941344691298836612),(1501,1067478470241067140),(1504,1135006073687089211),(1505,9335119983066211582004),(1506,56826413320329801267052684),(1514,140203705983159),(1518,1139540461855711389),(1519,842274297670394025),(1522,986392784616775837),(1524,1058449279075852442),(1525,1144036915731415198),(1534,31133566412661804620914708),(1535,869299193969320086),(1544,15369683030),(1550,13134568225872583958569),(1557,1031443076219535558),(1558,572022030842208341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a62ac876d0a05 0x1f720f7c1770fd5 0x6a41e141fb941e 0xa3c3fb81fb0cc6) (w 0x67436941fb8046 0x7ee0fd87a0833b 0xbfc117c4110781 0x7ee13081fa84c7)) (q (w 0x1e8401183590fe9 0x1d940fdc1fb04cf 0x6943d042878046 0x7ec14380230de6) (w 0x127411141fb84ce 0x7bc01184930942 0x15a45f584e683df 0xe2c1c486f3015e))) (q (q (w 0x12dc2b883c30792 0x6741e040af835e 0x7bc0fd419d8786 0x1efc0f7823483f7) (w 0xc1c3ee8021061a 0x1fd4304802303f6 0x7be49387be8047 0x7ee30e857d11fd)) (q (w 0x87a111c6d3152d 0x190a00cc019003e 0x2d8c34c401f92d2 0x12bc3f6826d0fee) (w 0x1f7c18c805f0256 0x8d61ac81a10046 0x1fb2133c98f0fd5 0x127424a85190d4a)))) (q (q (q (w 0x1f7c3f585411516 0x1efc04782878046 0x23e06887dd01a6 0x1962068caf50fc1) (w 0x25a423480ad0bb6 0x34e20d81a30c86 0x1fac1af80bf0a69 0xe9c321860b0c1a)) (q (w 0x1acc3f642fb8642 0xe9c30e853508fe 0x45c2bc80230fbe 0xc0c17087ea8607) (w 0x1fc417d896908d2 0x5c03242e18c12 0x182430587eb05f7 0x89e11382e10fee))) (q (q (w 0x89c334861d04cd 0x89e30580230fbe 0x99e06c8317057d 0x1fc2113c2270fe9) (w 0xd3406942e18c12 0x167c194865a81a7 0x34c3d043038b8e 0x1fdc1d3853501a7)) (q (w 0x19a411387e10cca 0x1c8c3fa80530fea 0x34c01187df00a6 0xe9c29a82270fc2) (w 0x5c30480650fee 0xbba029c05308ce 0x15a437040d386da 0x14e02987f4844f))))) (q (q (q (q (w 0xc861d486cd09e5 0x160a194c5790a41 0x1db428084e70966 0x36402d81ba8677) (w 0x187419c41bb862a 0x8c29b87de86bf 0x127454582e086c3 0x8c3ef81770fd6)) (q (w 0x1e841ee877e86cf 0x14c3f180bd0186 0x9843ee81770fd6 0x15e4597863a86db) (w 0x14845da8631036e 0x12741b387bf124e 0x5dc3f5861d0a66 0x1f8c3fa80230fbe))) (q (q (w 0x13ec3bf41b780a6 0x1fda1b3c75f0f42 0x2a2c0f741b7836e 0x1fd402986090fe2) (w 0x1fb424a80230fbe 0x7be0bb87eb036e 0x1b245b283630ea9 0x1efc0f784fb0efe)) (q (w 0x18241ac87f11516 0x9843ee80230fbe 0x6dc3f684950fea 0x14c3f181770fd6) (w 0x14c19487e2836f 0x6de0db87a083df 0xb8454585930f7d 0x1faa1d4c0230fbe)))) (q (q (q (w 0x1efc493817706ce 0x8c3ef82e11516 0x14c3f182610fba 0x13dc3a6877e86cf) (w 0x134c2738503096e 0x11643f689690a52 0x15e433186a50066 0x1abc37c8631093e)) (q (w 0x1efc49383a906ce 0x187417085411516 0x5dc3f580530fc6 0x6dc01187df04c2) (w 0x784068844c85c3 0x6dc01187df0632 0x1274250877f035e 0x1f8c0bb87eb05c2))) (q (q (w 0x7dc3f840d180a6 0x17b4109858d0b7e 0x134c34689691462 0x1efc22c84e70886) (w 0x1f7435788d101a2 0x124c01187df04c2 0x1f8c250877f035e 0x1fac170849d00a6)) (q (w 0x11643c586d302ee 0x127424a87ed0926 0x1f8c0bb87eb05c2 0x182452a40d180a6) (w 0x34446482d906da 0x1fac17084950fda 0x9843ee82cb02ee 0x3463fa80230fbe)))))) (q (q (q (q (q (w 0x1ca40968363011d 0xcdc1e48a7f0786 0x14c3f181a101a2 0x182414387f0836f) (w 0x88c0f0c0530fc6 0x3e40db83190f7e 0x18343ee80d1066e 0x14c3f181a102ee)) (q (w 0x986467841a8447 0x120a170c61d0c86 0x15fc17085a11382 0xf1418c829d0f7e) (w 0x34419b83630786 0x1f7430487f10fd6 0x8c3ef81770c1a 0x88c02987e30342))) (q (q (w 0x1d4130815a85c3 0x2814092805b00aa 0x18743df808f0afe 0x18243f880d1066e) (w 0x1f8c0d080230fbe 0x8d4226405b80a6 0x88c170805b0632 0x1fac02987e30342)) (q (w 0x7bc171405b82ee 0x1fc430e89630fee 0x23e01187df0c12 0xcdc047841b003d) (w 0x7e02d877f01a2 0x14041e284c50e51 0xd8c047841b0352 0x2a2c3df80d1066e)))) (q (q (q (w 0x1fc40bb87eb0942 0x1f7c02987e30c12 0x2dc39f405b8046 0x8c4818101000a) (w 0x34419b80530fc6 0x1fdc4b184e4811f 0xb0c0478185091a 0x1f8c08382870f7e)) (q (w 0xeb2047c41500a6 0x120c24787bf07de 0x8c3ef82cb046a 0x1f74047877f017e) (w 0x136c0bb87f10c1a 0x7c02987e30c12 0x6dc18c87be830b 0x1dfc0c280f903c2))) (q (q (w 0x18343ee87f1011e 0x1f8c30484db02ee 0x196a047c01f00a6 0xdd41e287f70bba) (w 0x2f943bf87e10342 0x190c047836300b6 0x8c3ef801f09b6 0x34419b80530fc6)) (q (w 0x6e200fc7f50f42 0x18243f8836103de 0x1fd4257877f0956 0x7e00f84a70fd6) (w 0x18243f881ef0c61 0x125401187df0c3a 0x182c3f5801f0fda 0x286c3ef405b8fee))))) (q (q (q (q (w 0x182c3f584950046 0x157a047c01f0fda 0xc64269877f10da 0xf141e4896906c6) (w 0x116416185290066 0x15dc2bf85790f7e 0x1f7416580d1066e 0x1f8c30587eb0c1a)) (q (w 0x9b430487f100a6 0x1fb401187df00b6 0x1874359401f803e 0x1fd400f808e8047) (w 0x106c0d487ac803f 0x18b431886630926 0x225448688050042 0x9c06f40538a42))) (q (q (w 0xe940aa8157027e 0x140c1188181098e 0x11641828033097e 0x24341ac841b0352) (w 0x258c16184fb0a42 0x188416184fb0f22 0x225430482e700a6 0x128c3ca40278a42)) (q (w 0x1d3c3c886211452 0x2014013881d02fa 0x9e1ac8609121a 0x198c05a817d00c5) (w 0x2014010862d0c62 0x18244478579121a 0x31c419405386b2 0x198c35c8895075e)))) (q (q (q (w 0x73c4df88710e2a 0x13ec05a8a2880b7 0x16c02987cf0586 0x223c2bc890d100a) (w 0x235c27340538c12 0x14c20d81a908b2 0x201401080270af2 0x7c304890d111e)) (q (w 0x2543e04027908e 0x9e305802680a7 0x1e9202dc0211301 0x1b4c0a2408f832e) (w 0x31e29e80430bd2 0x3463ec860b0f9d 0x22aa09fc6191449 0x5de44781458c16))) (q (q (w 0x6161a183571079 0xa3c01ac0350f79 0xe3c39441b7861a 0x7a0dcc3c30792) (w 0xa4406a41e186ae 0x10ba0f7ca5704ae 0xf02111c4590496 0x6e4399838d055e)) (q (w 0x235400f41b98632 0x98637285bc846b 0x1972143c28d0cb5 0xe5c1964227844e) (w 0xabe36b8760851f 0x7a170c5a91785 0x5c3c042bd857a 0x1fea1a1c805065b))))))) (q (q (q (q (q (q (w 0x1c0400f435793da 0xd9e305880e86c3 0xe7a1b6c4a1100a 0x16b42cf829304a2) (w 0xe7e0cd80148527 0xd0e25b834b0685 0x5209bc617026d 0x106c3d743a98966)) (q (w 0x110c3b143ad967a 0x83a1d6c3ad0777 0x77400f420f92e6 0xf763128b7483bb) (w 0xfde3c980171115 0xf52206c0170f2d 0x104600980090022 0x1c0c0f6847d09f9))) (q (q (w 0x103c32583d10caa 0x147a1e8c73d0b86 0x125c087440f88b2 0xd0444e410f81da) (w 0x15dc0f881eb0c12 0x10ac1a088988857 0x7ac0f8857f0aee 0x13b4222811c8857)) (q (w 0x21440a488810f76 0xeb208ec89308b2 0x14a420780150986 0x116402084b7023a) (w 0x22cc136860f11ea 0x10ac2bf86090f36 0x7c40f585770c06 0x43c06188f4823b)))) (q (q (q (w 0x13dc3a686ff0cf2 0xeb2217c8930abe 0x10bc3dd843389aa 0x10400b88510a52) (w 0x9b430784591126 0x15fc10a86091166 0x7ac2bb86030856 0x180a08ec11d03e2)) (q (w 0x10be2bb81f103d6 0x8440a282fb0c41 0x15fc08e842f115a 0x43c34588f4888b) (w 0x13dc3a686ff0cf2 0x13cc28187970c42 0x11361368459081e 0x110c11e84d312c9))) (q (q (w 0x11f628e811488cb 0x14a422684651155 0x9b422c8445109a 0x10ac08e842f115a) (w 0x8442bb82150afe 0x1acc402411d83e2 0x11c170860b02c2 0x10c22f8469100e)) (q (w 0x29ac0b0c3a7022e 0x19943348811101e 0x26240b042158c66 0x18244054161901e) (w 0x58640781610af2 0x1e02215c4f51021 0x1fe440280170ae6 0x186430e804706ce))))) (q (q (q (q (w 0x11e10a842b02c2 0x3c20b0c459073d 0x7ac37440f18c32 0xe7e3318a0e842b) (w 0x17aa215c8fd003d 0xf9a217c2c508b6 0x15b2222c5a90b6a 0x16d4291444d8496)) (q (w 0x29c41258551018e 0x1e743c9879b0086 0x11fe30b86190c36 0x1dea247c4430a45) (w 0x134c247449f811e 0x9f613e82a6891f 0x2b34296807d091d 0x106c3bd42a78f22))) (q (q (w 0xa9c30683ce891f 0x148c22084a58c16 0x140a253c57708d2 0x19642e785df093e) (w 0xf3a24fc48f094e 0x182c3c8860d159a 0xf3e2bb849f00fa 0xf3c06385790949)) (q (w 0x31e22c86090f2e 0x19642ed82a70c61 0x45c30586190af2 0x16d42d4852308d2) (w 0x31e3048797018e 0x15fc3528acd1451 0x1e0421d87970efa 0x1e7410387870c1a)))) (q (q (q (w 0x123c3058791018e 0x107428886e8854f 0x6042638091074a 0x12fc29483c50a06) (w 0xa9c13582c30466 0x1e1c58382530a46 0x16d4063879d040e 0x1dea153c48f0c86)) (q (w 0xebc05e8785013e 0xf3e0e78783129a 0x25424985811599 0x1ae41e782330efa) (w 0x168415389bf0e2a 0x1e5c0e782530a46 0x1e04583801f0876 0x1e7410387870c1a))) (q (q (w 0x16d43058791018e 0xa9e22c848f0c86 0xf3e22c824b0a51 0x81c3c389a7054d) (w 0xf02153c0c70f3a 0x5c4373441d8de6 0x1e5c2bc85490a7a 0x5c6103879d0c12)) (q (w 0x1e5a21dc91d054d 0x5c43be857f0c12 0x1dea0b8c47f0876 0x5c60b887870e9e) (w 0xa9c05a847f0c61 0x1e5c0b8877d0afe 0x8320b8c60b0c12 0x2f540918299037a)))))) (q (q (q (q (q (w 0x81c3c341238756 0xeae311898e841b 0xa9c33181710f06 0x198c1d5443b8f22) (w 0x10ee305843a8757 0x2d223fc60d0f35 0x15f4318848f8c16 0x127e3cd861d054e)) (q (w 0xed41b1819d1099 0x1296468871713de 0x18c424d85331131 0x187429d88ad109a) (w 0x42c10f44a78afa 0x417881c30217 0xec1f886e305a2 0x452000c11f01ca))) (q (q (w 0x187417140e58352 0xb5c18e411f8afa 0x20e41a388f5094a 0xb9c42684a70892) (w 0x22dc17481fb0422 0x7c42be88d111e2 0x47c38b83b51156 0x3ec44741c3893e)) (q (w 0xfbc44c81c3002e 0xed42b280e301da 0x1874468871711e2 0x127c08f81f10afa) (w 0x70e305888e81f7 0x39c2a585c9156d 0x28bc1b640e787ae 0x39c2398613017a)))) (q (q (q (w 0x1994428876d0da6 0x117c26284e51166 0x116424984f309fe 0x39c21a87ba81cf) (w 0x39e2be853b0c16 0x39c174c60b1139 0x5dc316870d0d5e 0x47c33084270936)) (q (w 0x15f430e80fb093e 0x21c0848bfc81cf 0x243442b88050002 0xed438f86c501ce) (w 0x1984213849b02ee 0x15f430e80fb0d46 0x2a82000c49f03e2 0x109c25080e78c1e))) (q (q (w 0x224a000c49f0002 0x19a416940fb8cc2 0x6600c80308213 0xc60f88bfd0392) (w 0x1ddc01886131021 0xc208fc107115a 0xd9c17382cb0ea2 0x41c2be861d0c26)) (q (w 0x1c7c36286a9028a 0x15f430e8b730aca 0x109c249800103e2 0xd9e305883c8063) (w 0xa5440781bb0541 0x196c1b3896d0c16 0x1ff20ddc65d0a16 0xb3c1b181bb0c26))))) (q (q (q (q (w 0xbc41758087023e 0x159438f86c50d52 0x744a5411f83e2 0x1aa438781cb043e) (w 0xb4438f871911ea 0x187417888f1010e 0x51200ec1f10afa 0x74360869d076a)) (q (w 0xec1e683f10dc6 0x38c07c80f5023e 0x42be861d0062 0x109c08484990926) (w 0x1c6200ec2d30cc6 0x20141da806303a2 0xb9c00e888f121a 0xb4c3318427093a))) (q (q (w 0x109c24e80e6803b 0x2434402401d803a 0x74174888a8063 0x76213849d0932) (w 0x16bc2db82351131 0x7dc3a240e78b42 0x1eca084c9a1066e 0x424321811f8836)) (q (w 0x2c4a073c01d01ce 0x1254387803100c6 0xb9c1da84270e32 0x1874359888e80c7) (w 0x8a084c60b0afa 0x182408440238afa 0x15a031c60b00c6 0x39a084c4d308d2)))) (q (q (q (w 0x182c018406380c6 0x109c3068807092a 0x6ee20d811481cf 0x72e00e8001081e) (w 0x1a7430483b51099 0x211c29d826e83a3 0x11e432384950c0e 0x21c54e86310c5a)) (q (w 0x18740e581d10d82 0xb2c01f81f10afa 0x7422c8001096e 0x212408f840e810f) (w 0x21e00e8001010e 0x39c043866505a5 0x8c449406380c6 0x21e44e86130047))) (q (q (w 0x1b143548019145d 0xed40e4871f0d72 0x30ac011401983e2 0x12dc22c80191156) (w 0x1dcc44e8087101e 0x4083857d00c6 0x17c2011c03f003a 0x4b2031c4590b1a)) (q (w 0x1222043c12b016e 0x1b0434e856507de 0x39e22f857d016f 0x39c4f783630cb9) (w 0x12b40f8861d08be 0x400e82cb0046 0x87c04c826081cf 0x1c5c33a8565043a)))))))) (q (q (q (q (q (q (q (w 0x71447786af0d6a 0x187419b8185003e 0x8c23a81f10afa 0xacc26281608133) (w 0xdec04c83c50da6 0x27bc152816906c6 0x1874173875105e2 0xb2c01184ad03e2)) (q (w 0x47e000801d035e 0xdec1be80990789 0x131432a86d306c6 0x40d7802309ee) (w 0x7ec2fd86bf0e82 0x1b0434e85650076 0x18742be81f1023e 0x8c256852f003a))) (q (q (w 0xee000801d035e 0x13dc04cc1af0a5d 0x7ec2fd83750caa 0x1b0434e86bf0e82) (w 0x400e84ad0c3a 0x50408f803b0046 0x1824428403b81ce 0x6201dc03b109a)) (q (w 0xed438f86c50ea2 0x41c2be861d05ce 0x1c9200cc2cb0002 0x117c05b89ef06c6) (w 0x6401d8665029a 0x15f430e82cb05a6 0x7401184ad03e2 0xe141ab40198002)))) (q (q (q (w 0x23d201dc72506c6 0x89c3fd40b78032 0x117c01d87fd0486 0x400e8023095a) (w 0xed438f86c50032 0x279432a403b816e 0x13dc36983c506c6 0xd1c22c80150f16)) (q (w 0x1ff440787fb035e 0xec4088665054a 0x1c7c38d86c50e82 0x187405b83b505a6) (w 0x400e8023095a 0x27b441e40198032 0x1b4c12c816d06c6 0x400c83150c1a))) (q (q (w 0x14bc00e8023098a 0x740d78023095a 0x111c08a403b8002 0x39e14e821d0382) (w 0x39c08fc3510791 0xc5401d86c10cea 0x740f8857d035e 0x264201dc0190002)) (q (w 0x14400c40e786ca 0xb4c332853880a3 0x6600c803b00a2 0xd8c16480e30919) (w 0xed438f86c50e4a 0x12b400c845f016e 0x6000801d0046 0x1e0200cc0351165))))) (q (q (q (q (w 0xb43e3401d86da 0x276c37d4023902a 0xfcc02f826b03fa 0x9cc00f402d82f6) (w 0xee24e85f4806b 0x7a028c249003d 0xd5400f40b78692 0x50615d801e8257)) (q (w 0x7a0a6c2b9003d 0x79400f4169856e 0x6160ed801e82db 0x7a0e4c5b7003d) (w 0x16ac00f41cb8b72 0x76e13d801e83a3 0x7a20f2c275003d 0x16ec00f41e984be))) (q (q (w 0x1c6038801e83ef 0x1d20fdc25f04ad 0xad400f407584be 0x8d61ae801e844f) (w 0x7a121c24d003d 0x94400f406f80de 0x1de12f80768493 0x7a126c2ab003d)) (q (w 0x91c00f4251855a 0x1ae035801e848f 0x7a12bc925003d 0x293400f426192be) (w 0x9ce36b801e84df 0x7a13ac6f7003d 0x1a5400f427b960e 0xa965b5801e8543)))) (q (q (q (w 0x7a155ca45003d 0x21f400f42ad95a2 0x6fe0df801e856b 0x7a15bc561003d) (w 0x97c49142b9945a 0xb2625e801e8577 0x7a0c6c18d003d 0x2fa400f42cf94c6)) (q (w 0x63e0c7801e85a3 0x7a169c515003d 0x1a400f42e989d6 0xbc612f873e80d3) (w 0xc92134c25f04d1 0xa1400f432584be 0xd1e1d0801e850b 0x7a1a4c5b1003d))) (q (q (w 0x97c0a34355957e 0xd5e2b7801e828f 0x7a154c2a9003d 0x97c0eb435d8796) (w 0x59e0b3801e83af 0x7a1b2c399003d 0x97c5e043678ede 0x9e12f802686db)) (q (w 0x7a0f7c25f03dd 0xa4c00f425f855e 0x59e04f8166803f 0x1cda149c40d1099) (w 0xabe00880090c56 0x1e0a149c293111d 0xdf640a881d002e 0x1e5a157c013055d)))))) (q (q (q (q (q (w 0x25c21ccc89916ca 0x83c11d43a181da 0x32e065879a841f 0x34a1dac45709e1) (w 0x30c04b40d381de 0x204c53a83b6812f 0x1d7a077c3a70596 0x10a43d443cb8cce)) (q (w 0x6ae0d58274879b 0x1ccc1c3824d0781 0x78618781e106c2 0x17c0fe817b0df5) (w 0x164c4e8417b84d6 0x116c02185ee83fb 0x1eb213ac5770af2 0xb221b0c34b079e))) (q (q (w 0x452164c06f178a 0x68c08a412b8256 0x6de59981b687e3 0x452016c4a90059) (w 0x12bc0bd440d804e 0x103619f840c8853 0x111e2738beb0029 0xf8608a834507c1)) (q (w 0x150423382fb10a1 0x112420d80be8893 0x58c2924449822a 0x164c2a883f302f6) (w 0x11220b1c4af00be 0x11b20bdc0190b36 0x62224c6010a86 0x1b4c12c44578f46)))) (q (q (q (w 0x59e174816688db 0x2cea174c8711155 0x8459444798cc6 0x2dc028825e893f) (w 0xaa40c28034894b 0x1fe20c2c25f006b 0x1caa154c0210c46 0xf5424984950eea)) (q (w 0x117c089889c894f 0x116425b81a3002a 0x119c0a48019022a 0xa1c3534113867e) (w 0x16d422185ed0b2a 0x116c21f80908953 0x37a21fc4b30b52 0x1c0868153017e))) (q (q (w 0xc0c1928585001e 0x94c306859f0cb6 0x1a9c36983670c16 0x12cc2e980910142) (w 0x171c2d4843f0bda 0x2fe20587ce8143 0x211a050c1bb0141 0x28432c410d809a)) (q (w 0x110c57c40a18b8e 0x15d4281415389a6 0x140a0ddc0a102a6 0x6ec00b82a707e2) (w 0xc0e26983ac8377 0x4320ddc0a10376 0x6ee37081bb0c16 0x286a192c08f0229))))) (q (q (q (q (w 0x207414986f104ea 0x1e341ca86090a06 0x124c050860b021a 0x1e3428142758376) (w 0x28413a83db035a 0x2b41d642758376 0x6b425ec503087f 0x28413a8017054e)) (q (w 0xc9428141ad8376 0x6ec04281ad02a6 0x173c19241538142 0x28425e81530cbe) (w 0x8d408a415388b2 0x6ee1a68114835b 0xa4c10c85c51449 0x117c249860b096e))) (q (q (w 0x8660a9860909c2 0x16d459b84b7055d 0x2840a984690432 0x441ea858682a7) (w 0x45c23480130012 0x259208bc5b50142 0x16bc0a980a10212 0x42608b813f0b6a)) (q (w 0x153424a860b0e25 0x129a08bc45f08d2 0x1e3400980090022 0x45c03c805709a6) (w 0x1e62da81530142 0xabc58f83d50071 0x45e00980090022 0x15d203cc0790211)))) (q (q (q (w 0x134c084c5010316 0x4220c5c15308d2 0x62c1d6810982a6 0xa1c2f642198142) (w 0x116454182358b9e 0xf4c1ea82190966 0x4c0048011055e 0x1e40a980a115f2)) (q (w 0x5c3e7418b8316 0x48c20542198f8e 0x2892091c645021a 0x48c00b88490936) (w 0xa4c480831f0432 0x2442e2803f018e 0xcdc22f80430336 0x12a411a81750c1a))) (q (q (w 0x11042ca86430212 0x182c0c584430c12 0xcea03cc15300f2 0x28404281b1087e) (w 0xea2042c07908b2 0x2b12063c0910eda 0x21406341098566 0x21603c84590212)) (q (w 0x1e405083ad0251 0xf7c5998642818f 0x1db40568085018e 0x21622c80790212) (w 0x2bf2056c0a10605 0xda432e40c78652 0x42605680790252 0xa9a091c49b1451))))))) (q (q (q (q (q (q (w 0xb840638123081e 0x42422f84690a9a 0x2142da80ad0c1a 0xff203cc0a100f2) (w 0x29ac22c824b096e 0x2400883d307aa 0x112a042c5b50026 0x11458881c703e2)) (q (w 0xffc479853b163e 0x286411184590072 0x21424984950a9a 0x7242d0860b0462) (w 0x441e983d515fa 0x2162da80130012 0x2863068a2905c1 0x2b616183cf0cd9))) (q (q (w 0x44042863d0141 0x2162da80130012 0x21459983ad0c85 0x31e5ee8114810b) (w 0x8f2019c2c30065 0x94a084c4590496 0x2a32094c41b06b2 0x4a408a4153835e)) (q (w 0x21540194085810a 0x62e04281298af2 0x30c16e86b1021d 0x1cba087c1cf0596) (w 0xa9c022810f015a 0xe42a688f30802 0x724111867308b2 0x2400883d307aa)))) (q (q (q (w 0x16d457e82310026 0x15dc0c580730066 0x15dc1904073810a 0x2140948073010a) (w 0x15e42be87d480e7 0x15dc3048321015b 0xbfc1e587c28253 0x1ec2f88337077a)) (q (w 0x13dc28b817f0b6a 0x2c7c27787d1054e 0x424352840f0a06 0x18344cd8459079e) (w 0x18842bb80790afe 0x1ee03980850252 0xef41e582ff1045 0xa9c27b851702fe))) (q (q (w 0x17c44b284ef1132 0x1a94207880b0a06 0xd4c22c83cf0212 0x1ec42a8643066e) (w 0x4a4310857700f2 0x119203dc073010a 0x2c7a094c57708b2 0x110c094857f0212)) (q (w 0x1824039808500f6 0x1ec30480ac80f7 0x223a039c08500e6 0xa9a03dc84d05f6) (w 0x6430b817b0cc2 0x4542898418810b 0x106c1674129821a 0x2143fe418b822a))))) (q (q (q (q (w 0x6c600c807b05f6 0x6c4423804b1009 0x1e400c807b0af2 0x1834039860b0363) (w 0x28a43fe42238c12 0x42611181088463 0xbec3fe867d00f5 0x1cc30480790032)) (q (w 0x151c578843c846b 0x1314244425387ae 0x24b442483f30956 0x1ad433b86ab04a6) (w 0xa9c06184530d6e 0x73c0bd829d0e3a 0x9ac13085f1010a 0x1ec11182350f8e))) (q (q (w 0x190c19b83e70882 0xbec3fe8109090e 0x1cc30480790032 0x12840bd82a6810b) (w 0x1ec17d87fd010a 0x1cc03c80190c12 0x190a042c0730252 0x424243808506b6)) (q (w 0x182c03c801900e6 0x1e400c8073088a 0x2160cb811480e7 0x21343fe867d0f8d) (w 0x75c42384a10213 0x9cc0d9834d0c16 0x1322055c0ab0e3a 0xa9c055816f02ea)))) (q (q (q (w 0x134c30480790032 0x131c02b40ab80e6 0x4a603984d3066a 0x1943fe817b108d) (w 0xf6c0d9c07b032f 0x94414485850252 0x2ac083819b0346 0x1bc403c80190c12)) (q (w 0xe841be40ab8c1a 0x3543e381eb0406 0x73c09185790afe 0x41c3fe88471092) (w 0x199405c83f68253 0x41c03d86170252 0x86404a80d48173 0x124c39382b10516))) (q (q (w 0x2e427284ff0992 0x178c2f285dd0392 0x1824305807b0c86 0x2ac30680790032) (w 0xa9a055c07309a6 0x1ec30680ab032e 0x1e400c86090c16 0x6430481b28157)) (q (w 0x134c27982a700f2 0x13ca05cc0ab00e6 0x65e03984d30156 0x6417d81bb0099) (w 0x116406b871c8337 0x66c42384a10212 0x18240cb80b90156 0x35e03c807309a6)))))) (q (q (q (q (q (w 0xd0c1fb86210245 0x12c4094871d05f6 0x178c27385030956 0x35c32185dd0bca) (w 0x1ec05c81070156 0x1cc2698609032e 0x18340c580790032 0x17bc238823a8157)) (q (w 0x9ac22c803900be 0x1cc26986ea8173 0x92c2f840d78956 0x2ac304860b0362) (w 0x62084c4590c1a 0x1824153860b0366 0x1a82094c60d00f2 0x15e42934197869a))) (q (q (w 0x48c3fe419b8aee 0x43417d88490336 0x111c04781a7032e 0x35c30680ab08b2) (w 0x64304807b0252 0x1cc26384b100f2 0x134c22c84ff022a 0x452086c60b00e6)) (q (w 0xd2c0864129834e 0x66c192855e832f 0x212409180ab08b2 0x211c0bd82a701ae) (w 0x65c03d860d0ffa 0x6403984d30c12 0x37c17841a380f2 0x7a403b800f0c82)))) (q (q (q (w 0x2440fc86e90052 0x68c25884c709c6 0x15e42bf87c70406 0x116409185770336) (w 0x10540bd82a70212 0x182403d810d0156 0x1e400c807309a6 0x65c423860d0ffa)) (q (w 0x13d40c580d71092 0x1e400c810d0926 0xfdc27284628053 0x41c40e80db022a) (w 0x199403282fb009a 0x2cb40738adc80cb 0x4bc4158639067a 0x4542648463059e))) (q (q (w 0x2054165884709ca 0x182401480650ffa 0x1e400c807309a6 0x2db44b840778c1a) (w 0x164c0e481cf021e 0x1dc42480ed0212 0xc6c2508a8b0f8e 0x1ff403d80ab054e)) (q (w 0x18340328815108e 0x1e400c80730c12 0x1ff4423817b0052 0x64306807b00ca) (w 0xa4039860900f2 0x7402940298c16 0xb5403a401d9016 0xa2029c35902ae))))) (q (q (q (q (w 0x19603984d3081e 0x90412280eb07a1 0x8e44de8651084a 0x1b1c37c8677015a) (w 0x2cb435786b71452 0x20e431c833d059a 0x2184345889908c2 0xa9c25086171662)) (q (w 0xcf41ec8b2c80eb 0x12841f487c50fa2 0x1dc4cd866080ef 0x15dc535824a80ef) (w 0x1d403b83ef013a 0x51c1b18aab0466 0x5540ab83c50056 0x12c426386d300a6))) (q (q (w 0x139c28184ab09ee 0x9c32184a108b2 0x12ec20a83590352 0x182c13d83a70c12) (w 0x1cc26980290c1a 0x6430b8065054e 0x1284245402780f2 0x9e013811480a7)) (q (w 0x452032c0cb10a1 0x68408a4073868a 0x1de219811480eb 0x2ec203cc4db0229) (w 0x101427380610ee2 0xf3c1f984ab0412 0x9b42ae407b88b2 0x9b4413409d8ff2)))) (q (q (q (w 0x2b8206bc89d0157 0x9c44940db8cc6 0x39e013880e81bf 0x17aa083c02710a1) (w 0x11745bb410987f2 0x1c242c5819c821b 0x139400a410f860e 0x85c35d41238956)) (q (w 0x30c076849712e2 0x882076c2cb023a 0x45208ec423052e 0x1764090412f82b6) (w 0x6e400c41218bb6 0x5ee1618b6e828f 0x4520c5c2c302a5 0x117c00c417b82f6))) (q (q (w 0x224c304829e832f 0x37a0cdc893004e 0x14414741a18cd2 0x1b8438e81fc8347) (w 0x10c2a4804d0a7a 0x37a0d3c19b0032 0x223c0d381a9923e 0x6a60d4888e834f)) (q (w 0x1344b083951039 0x6840cd80190a92 0x1360d386210352 0x452021c0430031) (w 0x2a84026419b816e 0x4f41da804e809b 0x2f140a8809104e6 0x11a027c74b00de))))))))) (q (q (q (q (q (q (q (q (w 0x2c820d0c04d093a 0x11ac02641a78c2e 0x13c0ad41a18342 0x68c39c874b00de) (w 0x1a7c05b801906ca 0x2dc164404f837e 0xe4c3a582b882b7 0x2ac05b8b5b0722)) (q (w 0x56c39c80bb1822 0x6fc027869f05f6 0x13400b879b022a 0x2ae11f821c809f) (w 0x2de183826302c9 0x1a603483550e09 0x2ee06e80cd0e71 0x5640b7806d04bd))) (q (q (w 0x1ce414282d700de 0xcdc06580bb02ce 0xcfc1d3882d037e 0xcac03440cd822a) (w 0x6fc05d81670e72 0x1a401a80cc80d3 0x1bc142815902de 0x32c05d81670e72)) (q (w 0xe9c41681bf066e 0x612034c33f022a 0x1ce4037806d05ae 0xcdc0df80bb02ce) (w 0x1a43f48249022a 0xe9c41680cb08ce 0x1b8434d406d867e 0x4d44d5833102a2)))) (q (q (q (w 0x924036808d0106 0x1ce403780690fd2 0x32c23380bb02ce 0xe9c41681bf066e) (w 0x612034c115067e 0xadc09a873900de 0x105c210824905a2 0xcfc0df833705ae)) (q (w 0x1b61d3882d022a 0x4d403884a50121 0x27c137818f167a 0x10ca038c1bf0d3e) (w 0xb5c03884e9009e 0x20b408a833f066e 0x13e0368069074e 0x2c409e842d1679))) (q (q (w 0x9bc0cf816902a2 0x6fc34f806b00b2 0x1bc028803480b3 0x4e409a87390122) (w 0x6842194035837e 0x16401a818f09d2 0x1a434f806d009e 0xb5c1d3882d037e)) (q (w 0xd608a833f066e 0xb5c30581a1004d 0x134459e4035806a 0x117c03e80570746) (w 0x5c0bb404f913a 0x13cc4db808e80a3 0x1f642bb801908b2 0x8433e863109ea))))) (q (q (q (q (w 0x45400b804d086a 0xe9c02881030052 0x1024025801880b3 0x124c24d889d009e) (w 0x144081802900b2 0xa600b804d074e 0xa2025c4690031 0xa600b804d0c1e)) (q (w 0x132027c04d108d 0xbec02640518292 0x1a62d480fc80b3 0x802036c58d03bd) (w 0x34020407184d6 0x10625b8568801b 0x7f203ec4b70ae1 0x19943c74083858a))) (q (q (w 0x27e1848276811f 0x582057c30f015d 0x189c06940bb896e 0x16e334805a8197) (w 0x1a92066c62701d9 0x125c00d40d38812 0x3762b982048037 0x25a076c37b0505)) (q (w 0x6d40134097802e 0x40e2e3801881fb 0x620a4c5cf0031 0xe1400c415b8716) (w 0x5961fa801882c3 0x620b3c50b0031 0xe6c00c4169873a 0x6161c6801882df)))) (q (q (q (w 0x620c7c38f0031 0x143c00c41a3872e 0x6c618080188353 0x620d9c4b30031) (w 0x196c00c41b58cbe 0x6ee32e80188373 0xf200cc6590031 0x1914284403d8c8a)) (q (w 0x75e32283a4837f 0x45209cc1390229 0x4d408a413b8276 0x4f609e8114826b) (w 0x452062c0c50229 0x69408a419f833e 0x53e0a78114834b 0x452067c0cf0229))) (q (q (w 0x1ac08a406f80de 0x6560ca811480d7 0x4520c9c1930229 0x56408a415582aa) (w 0x55e0ab811482b3 0x6e208ac1510229 0x1c7439a41518292 0x2c603580b083bf)) (q (w 0x15602a80cf0259 0x6fa067c13905a1 0x4f4199412d82fe 0x6fe0cd824306ba) (w 0x7a643c868108e5 0x1274304867d1099 0x182c02741f9804e 0x7e642881f903fb)))))) (q (q (q (q (q (w 0x113a100c68109e5 0x1ac0ab42038496 0x81612589d082af 0x2592104c5b5018d) (w 0x9ac5014217818e 0x76c0f38142843b 0x1d41e44221822a 0x1e432142238632)) (q (w 0x4b412a42359666 0x2ee420141118222 0x5f433984b907fa 0x9c2a6826d161a) (w 0xf12096c60b0496 0x24420081950bc2 0x28408686f300c2 0x5f43398b1f0afe))) (q (q (w 0xf12050c4230496 0x404248818102ea 0x19fc16184290122 0xd0421180a10416) (w 0x1d2424e812d089a 0xf541e984130e16 0x18241258027083e 0x82400440a18c16)) (q (w 0xff211cc551025b 0x1a1c238817d0972 0xf9410e85f10bce 0x9c11e80090b6a) (w 0x7ec15e423b8496 0x1a407e85e90522 0x114400482790b52 0x26125823b08ba)))) (q (q (q (w 0x8e4004854f0259 0x26305824b0142 0x9e4050c2090025 0x4a096c24b0112) (w 0x6f42388069173a 0x153c05041bd8496 0x286125812d037a 0x92c2a782090021)) (q (w 0xaf2096c0a10012 0x43410980fd03de 0x2e7420885a900d2 0x182c125812d08e2) (w 0x82c04540698142 0x10c4200806102fa 0x434321821d0846 0x4422885b5173a))) (q (q (w 0x2400280690baa 0x1e4004c24b0142 0xff4012840480d3 0xbe417b822e804b) (w 0x3f617a87688143 0x5d4096c1a50121 0x28407e849102eb 0x17742ed80250972)) (q (w 0x9c0be80690c86 0x2420a86090c16 0x92c04484230116 0xf24422840080d3) (w 0x15ea050c5dd0bb6 0x100425c85e10202 0x190c03084c30806 0x1c1f680a1021a))))) (q (q (q (q (w 0x9c105831d001e 0x108c20a86090496 0x18611a8008801f 0x40424884c702b1) (w 0x2eec015802f000a 0x1a400782c30802 0x12e4045863f0c1a 0x22403085db004a)) (q (w 0x92c3048009082a 0x1b7a002c60b004e 0x14115822512a2 0x24305800f0586) (w 0x224211808b0c1a 0x8d2002c0690496 0x1ccc00483c90bba 0x92c0448423000a))) (q (q (w 0xfb40908234801f 0x3c18c820b000e 0x2242118069000a 0x182c304824b0116) (w 0x4b2002c009082a 0x17741e483c102e6 0x6541e1400f8846 0x1863698b09005f)) (q (w 0xa5c379869103ad 0xf241e0820502e6 0x92c00780d500c2 0x2411a863f0012) (w 0x5f44b181708013 0x46c3e8400f804e 0x27413688991116 0x9c1d3860d076e)))) (q (q (q (w 0x141f9860b0c12 0x198c3b34005801e 0x1418c83130552 0x3c004860b004e) (w 0x5fc07940059666 0x61410280908013 0x10c0dc818f0da6 0x6e2030c005001f)) (q (w 0x1a602186d3031e 0x2cf204ec4110111 0xfa43ec40a185b6 0x169c31188ab0f36) (w 0x9c16d83b7167a 0xe9c1a880f3886e 0x243418a8313060e 0x4060c080ba81fb))) (q (q (w 0xb0c15986d301e6 0x24341d380e50792 0x3ce07e819d021e 0x3f622c824b080d) (w 0x6ea086c351021d 0xf42f7410f82b6 0x1bcc1c383b908b6 0xacc08086d28237)) (q (w 0x6bc1a8819d0792 0x4861578af88203 0x2720acc1490369 0x60436d409d88ae) (w 0x9ac00c81b909ba 0x164c22c890a82e7 0x63c0c2809082fb 0x47e072811e833b))))))) (q (q (q (q (q (q (w 0x6f63ec8001104d 0x166421b80270141 0x7be1a883c48143 0x7ee18982c3023d) (w 0x17bc1a880f300d1 0x1a605084590496 0xbaa104c3150201 0x1c5446886a90216)) (q (w 0x71c60e81f10e1a 0x22ac15a8827012a 0xb6c085c5a10f36 0xc541838069004e) (w 0x29cc330877c8417 0x1a418383150416 0xd8c48680a102fa 0x84e01387d88417))) (q (q (w 0x9c13481010215 0xaf408f410180d2 0x82c10983630202 0x43405680a102fa) (w 0x1a6050817d00d2 0xb1c1dc80f30339 0x284034858d0bde 0x5643b6406988b2)) (q (w 0x65c00c40a189be 0x116c0ce81b481e7 0x4060d780150bb6 0x29c0da819d0241) (w 0xff420083df096e 0x4c00885ef07a6 0x169c2c682710822 0x2cf2008c459086e)))) (q (q (q (w 0x7ba009c027086e 0x1e42034c0690142 0x28a43408053092a 0x1db40c280a080a7) (w 0x76029801c8143 0x210454186810055 0x28422c819d030a 0x2fc447402b896e)) (q (w 0xcdc340894500a7 0xac1e383c5061e 0x7425b81010366 0x15dc00880690142) (w 0x92c01f85930bc6 0xae0b781b8803b 0x1a63408945009d 0xa4a00ec01d0aee))) (q (q (w 0x54249834b144a 0x77c0d981b50de2 0x186c01384590fb2 0x12dc34080248143) (w 0x17bc21b803f0142 0x5cc3ec40a188b2 0x2aa050c0270142 0x168401388ab038e)) (q (w 0x3f41eb885b03a2 0xf7c0d98091014e 0x35400c81eb0516 0x11642f7829d004e) (w 0x29c2be8068814f 0x6cc0da40698142 0x1a416386d3033a 0x1164009801d0bde))))) (q (q (q (q (w 0xb6c013889d0022 0x1664009401181e6 0x132008c2db0022 0x1f1a009c207002e) (w 0x1624008401d83f2 0x16640be87d90afe 0x1e244558437167a 0x9c340889305b6)) (q (w 0x1a60138830809b 0x6f443886490a31 0x227403e80d3104e 0x8244078069092a) (w 0x1a04449804d0f36 0x4430b817d0fb2 0x2cf42cc87891156 0x136013843705b6))) (q (q (w 0x134428868100b1 0x9c00882db0f12 0x1da034c203009b 0x6d2034c06904f2) (w 0x2ec0a485ed051a 0x12543cd889d032e 0x28622c80270942 0x20f2012ca790049)) (q (w 0x43440789f507c2 0x40c0de805910a2 0x1f642a085bf0b3a 0x28431840a7804e) (w 0x286233854100b2 0x1e2c31884951139 0x186405385ed0da6 0x29e01384670af2)))) (q (q (q (w 0x22740f8807d104d 0x11424a879b043e 0x1c4405286310cc2 0x214405386b50cea) (w 0x11642bc86190142 0x9c2c987d9038e 0x17b42df80f080fb 0x1e2c35786d30e2e)) (q (w 0x65c00a40a1814e 0x2144032805907e2 0xfbc01f80a1014b 0x1504013859300fa) (w 0x29203ec46708b2 0xcc05040a5804e 0x941f7803f014a 0x1a42a0804d00fa))) (q (q (w 0x235c233807708b2 0x9603485790c32 0x9c01286811125 0x2860a7812680fb) (w 0x162052c61300b1 0x124c3cc40a78c16 0x26c13e40ab809a 0xec40af88eb137a)) (q (w 0x1b5435c86cb011e 0x18e41b580350cca 0x2c6c16c408f859a 0x1a242f58545053a) (w 0x193423b80ab0b7e 0x11640478743034e 0x1f640b1889d0932 0x18b456f85770af2)))))) (q (q (q (q (q (w 0xdac31c82cd09ea 0x1dcc30b8665074e 0x203c014879b006a 0x209c1c986d8811f) (w 0x17ac302842f0e3a 0x193c2df847b0156 0x1e6c30b86650c9a 0x12441340bf8052)) (q (w 0x5340e085d7046e 0x2fc2ff88eb05b2 0x1b3c36888d10d5a 0x126014879b006a) (w 0x11ec03f85c10be5 0x199406582ef01da 0x13dc242407f8c2e 0x1a04092850501c6))) (q (q (w 0x1ab437788c9017a 0x18d403f86bd0d86 0xb2c01a86170bfa 0x16fc05585ea80ff) (w 0x209c03f864d0c9e 0x60c14e809b0bae 0xfbc02483b30762 0x18bc02d84590072)) (q (w 0xd43b986170cca 0x17c2bb808f107a 0x1e6c0b1889d096a 0x1f642bc83a70052) (w 0x209a024c80f0afe 0x1fe1b1836f0ea6 0x32c3e4806704fd 0x26c2eb88270596)))) (q (q (q (w 0x1b141d983b1053a 0x1243a186d50d72 0x17c0b1889d00fe 0xe9c2bf85790fb2) (w 0x1e6c01a87730cca 0x22ac316880f0052 0x16430b80a5014e 0x28c41340498cca)) (q (w 0x19e16682cb107a 0xab439c81390399 0x4ac035806f0d22 0x1fe02181b880df) (w 0x2432047c60f05d1 0x1fa04dc567093a 0x6bc00a40a3833a 0x29e30688aa814b))) (q (q (w 0x1db2055c16f05f9 0x2f61e083c3049a 0x6540d282a10839 0x56c05b40bf86ae) (w 0x17bc22d80a2816f 0x402140cb8086 0x6cc23640018b7e 0x63c36940d5836a)) (q (w 0x38e03a83c30792 0x85a076c31506a2 0x40c2f440f1846a 0x2b4081890e81e7) (w 0x3c41b889630aee 0x18401380a71016 0xe02078c88f0f2e 0xb0c06483190332))))) (q (q (q (q (w 0x1843188577015a 0x3c4053880b0042 0x182c013888f093a 0x2b6056806081e3) (w 0xf1207ec01b1509 0x131c1508157033a 0x2cbc07841018352 0x22640b380188217)) (q (w 0x198c24c88550002 0x18b451480f1004e 0x2b4053880b0042 0x59c44c410d8faa) (w 0x198c24c8855021e 0x18b40868823004e 0x3c401080ad1452 0x3f2056c0a71016))) (q (q (w 0x2ccc0a340fd8186 0xcba08fc0ad021b 0x20e442a8161027a 0x29c405810b067a) (w 0xc9a085c33701e2 0x194c34b867b0266 0x156c0fa86150b9a 0x1f2441c809301d2)) (q (w 0xd8c0b0819d10c6 0x1840b382e30376 0x215446886c70cee 0x1d7c1cc86af0d6e) (w 0x84430876b0596 0x42c01384a301e2 0x1e5c053880b0186 0x6dc41140e9823e)))) (q (q (q (w 0x2b60e180ad01d2 0x202c331897702ed 0x2b60568027014e 0x29c01381450341) (w 0xf12053c0ad109a 0x29c45540ad857a 0x3a60c782a0814f 0x3c6161826b0195)) (q (w 0xc64085c879057d 0x6cc05d411f80ea 0x28e10280a28177 0x412099c1a302a1) (w 0x4162808125032e 0x242092c201009d 0xd9c0a485530162 0x5402681b304e6))) (q (q (w 0xfc425b845909ce 0x45c08183668163 0x6cc02583bb009a 0x12dc22c801509ce) (w 0x116401284e6802b 0xfc40538125096e 0x5bc0da41178162 0x18744248815032e)) (q (w 0xa9c3cd41258c36 0x186c2b68848827b 0x254021824b0cc2 0x2562bf804f0942) (w 0x5240928b531091 0x4a427f8091032e 0x1164279834b010a 0x29c2bf80950d02)))))))) (q (q (q (q (q (q (w 0x2272042c1170f0e 0x24344074095845a 0x4f40148017004e 0x1f02042c117010a) (w 0x1df401482190c26 0x21608b80850f8e 0x19f2092c4b70f59 0x23405d41298942)) (q (w 0x2ee0b48090811b 0x8a0a2c0430691 0x2aa0a3c61b0c3a 0x2340ef40ab83fe) (w 0x520a4c4590086 0x5c09e821107e2 0x560838085009e 0x209c50d85790291))) (q (q (w 0x168a0a6c89d092a 0x17c01c808d007e 0x29c042814d0622 0x12b40128056810b) (w 0x13c0538085032e 0x5c09e4015802a 0x9c0838015009e 0x9608b879a802b)) (q (w 0x940148613101d 0x560138015020e 0x25a012c30f017d 0xde01080c3006e) (w 0x139c0aa83f90209 0x3941ed887903d2 0xf2202bc681002a 0x15c18e834701d2)))) (q (q (q (w 0x54072812b0c26 0x2161a780b680af 0x1040cb89451139 0x6cc0dd4041833a) (w 0x224c02083c50542 0x15fc17380570256 0x29c3ec8015035e 0x15e0d881b88083)) (q (w 0x103a020c0410279 0x5404bc0a700fa 0xeda020c041027a 0xeda05bc3a702b6) (w 0x4ac05b80bd061e 0xf1205bc015074e 0xaf405ec0e50256 0x5405b878302b6))) (q (q (w 0x3dc5ff40b78082 0x6cc2f08502817f 0x1eb206ac46d01aa 0x1f406a40e98926) (w 0x6bc0ad830f078e 0x10405b813d104e 0x14c2020c015014e 0x15e406540b78926)) (q (w 0x2dc31840cb8aee 0x2de30e857f033a 0x2de05b80010369 0x29c2bf81970129) (w 0x209a020c0410fb2 0x10408787d9016e 0xca020c015014e 0x32c31880e9009a))))) (q (q (q (q (w 0x39407886190586 0x5605380150082 0x52020c1650371 0x6844284015804e) (w 0x544ea80a6812b 0x2de3ec8851009e 0x203c010866915bd 0x209a065c015014e)) (q (w 0x19a4053857f12c2 0x4c45c340d5802a 0x32c06c80d50616 0x214405b80150f36) (w 0x19a45db40b78fb2 0x2dc4288015014e 0x127411840b78fb2 0x29c30681fd0afe))) (q (q (w 0x141a065c0b7002a 0x40c0dc801902d2 0x640c0801e81ab 0x10c226401f8372) (w 0x10c1258b9c81b3 0x3c630581a081d3 0x32c05b8105802a 0x482065c0b70c1a)) (q (w 0x18343fe411782ce 0x1f1c30681a08243 0x4c423380d08263 0x2de06580b7002a) (w 0x682065c1631091 0x1e6c4288015031a 0xa0444e40d1816e 0x247c3cd8669005a)))) (q (q (q (w 0x2dc00a80a701a2 0x184c023402d90a2 0x13c00a80290946 0xb6428802d002e) (w 0x11e0cf81930121 0x190c1e68103003d 0x7e17381c9035a 0x190c1e6807901a9)) (q (w 0x8c23a81c9035a 0x7e108801f102a 0x7c3c3857905d9 0x18340e487fd028a) (w 0xb405b8015014e 0x7c30680f0803f 0x227200fc015005a 0x203c48f816300b6))) (q (q (w 0x17c04d809e8047 0x8c02788db104e 0x2dc053801510a2 0x99c0388046805b) (w 0xb418b805f011e 0x19a405b80a70046 0x2ea011c01510a2 0x21c404f85d100ba)) (q (w 0x3fc41384cf0156 0x8c3cd8029101e 0x5405388510cd2 0x414011c0b70422) (w 0xeba016c0230c1a 0x47441583ef07b2 0x13dc0c080910346 0x58c04180191092)))))) (q (q (q (q (q (w 0x164c09f804300fe 0x5424e8211028e 0x7c01687fd016e 0x8c305804f014e) (w 0x45a023c0230c1a 0x3a442480190aa2 0x20409f851b0086 0x663c380c30946)) (q (w 0x1fc041802b0175 0x6440a813f0086 0x29c0fe87870946 0xb4011801f016e) (w 0xb40908015008e 0x26a410740198046 0xb0c2c983c7003f 0xc64064802380ea))) (q (q (w 0x1b4a015c01900be 0x14a016c3c7017e 0x4fc24e840d0c16 0x4fa023c015014e) (w 0x11c3058031093a 0x2c42018c0a7002a 0x1c344ec86f504ca 0x7c41ee86a30d5e)) (q (w 0x126401d87d9113a 0x73c077813f0926 0xc440785790a76 0xc600c8015014e) (w 0xc40ad830f0059 0xae00c802b00ea 0x52a016cb330785 0xc60c7819d0da6)))) (q (q (q (w 0x2cf201dc0ed0031 0xec015404788a2 0xf140ba81ba8057 0xee0b080730266) (w 0xedc2bc848f1435 0xb8c59983a702e2 0xac00a86190af2 0x1e6a029c019014e)) (q (w 0x16e30c857905c6 0x16a01dc2c30075 0xac00a80a700a6 0xf240d2819c8057) (w 0x16e1a880538782 0xb04394819d005d 0x1f641a8831300b6 0x654016402f8032))) (q (q (w 0x5ec3ec402d833a 0xb0c3ec405b866e 0x1e6a02ec0430146 0x3c00c407185da) (w 0x654096402b8056 0x20e314845480ff 0x4b2047c1030061 0x2c7a04dc1010352)) (q (w 0x31c11a83c5011e 0xac09581c9057a 0x23e00c810d00ea 0x27e05a813f014d) (w 0x640308015011e 0xf140008030811f 0xe9c0e482bd076e 0xac0f080750256))))) (q (q (q (w 0x1ac11040018032 0x5840c7819d0542 0xc601580190256 0x27c000c001011d) (w 0xb4150409f802a 0xb609580530282 0x28e59580c715f5 0x1e609580790135)) (q (w 0x4a438981f7018d 0x10403c81710146 0xc740ad810f00ae 0x844000809f005a) (w 0xac00c80a7011e 0x4ac11382228003 0x1060958024805b 0x1274016867d0fb1))) (q (q (w 0xd8c0f9819c80af 0x17450f880e80f3 0x1e6c0948893093a 0x4449880f00ae) (w 0xac00c8015014e 0x135c15a80308003 0xf140ce806b025e 0xb403a812b057a)) (q (w 0x64015800110f2 0x203c2bc8070805b 0xb400a80a700ba 0x115400c80010c16) (w 0x8400a802d0f36 0x29c000860b101e 0x3 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15302295678),(1,869298094457823392),(2,139101173964902),(4,120960977199255),(5,32644797613770723289374765),(6,129207985897574),(7,12953043046),(8,130306959982688),(9,116558434132033),(10,15301853280),(11,5704785945),(12,15302393982),(13,12581071318170431037465),(14,105564391079989),(15,574461911225524617121948041319),(17,58337460017973033977315431),(18,869298094457692204),(19,2072672),(20,4362510361),(21,15301853229),(23,1135032462570668072),(25,129755325472864),(26,4362575925),(27,26297272793359132100304921),(28,108862993801312),(29,106115422822526),(30,1076488965479981159),(31,14362927207),(32,106115154255916),(33,16040050790),(35,138554170360017),(36,15301861441),(37,122610244370528),(38,15906611296),(39,14228652116),(40,116556755902524),(41,869298094524989566),(42,972878685320454277),(44,125358553686081),(45,1135013219237601320),(48,16980123750),(49,129757741449312),(50,138552693751960),(51,9298028300793274605619),(52,14831894624),(53,9731940396),(54,15369609380),(55,1135013221519958060),(57,12953559227),(58,12953329817),(59,15705284704),(60,51511499814650174818074018235329748996),(61,574473397164558623864471208032),(62,121502813650989),(63,12953436321),(64,93091014735465544235196441),(65,9297978723813642543129),(66,869295345544183852),(67,7969822190145161552008),(68,130857454583910),(69,127556637737062),(70,87421443096672),(72,11678236816),(74,1135023667216285793),(75,1026926828180996141),(76,999917877485314144),(78,71939720388244204157714528),(80,66801121378429599810265238),(82,8191327260608715497568),(83,1867876),(84,824251650810232934),(85,828762948495548542),(86,869299194304921644),(87,869298094457692256),(88,84121096028204),(92,6789194545578533240928),(94,869299193499090988),(96,102762089264516544027893765),(98,10268876947),(100,106115154387097),(101,58034675030105938066931765),(102,31737512881189049751379993),(103,1058449279075639340),(105,1026938925493305440),(107,1135024766056390753),(108,14429438054),(109,8523620437),(110,8449577152048104521824),(111,14227865684),(112,427414925790639929054189556803552567246871),(113,869298094524801150),(114,12953329760),(115,12080382004),(119,106115086327859),(121,1062978720246399102),(125,1135023662249607193),(126,3394592769463074332697),(129,16040943742),(131,12885688384),(132,8781713156154376716425),(133,959367887042379929),(136,8043748807163761180769),(137,623968025049787077744512114733),(138,846764701211852940),(140,92919471153292),(141,4746658309770437599574168133492832),(143,117110941753497),(145,986406529854079072),(146,120957017727072),(149,12953559084),(151,990895282853150860),(154,12550660251),(155,576530578204827736),(156,12550627475),(157,14698111123),(158,10201333784),(164,761192458121691232),(169,7121289985950198472800),(170,990895282853200020),(173,106115691372670),(174,69824827531329),(179,122610245099646),(181,70377267855463),(182,125905155432492),(188,1031443075212386440),(189,106115489931417),(190,130854837100640),(195,12147957909),(196,106115154387046),(197,869298093518168160),(200,1947269793086627482792637315137542),(203,122609975935072),(205,12685107244),(206,106115691053182),(208,116560312934465),(213,7121285486197787639852),(221,14899724414),(222,1135007172930682983),(223,12550692908),(229,15906480172),(232,15906725932),(233,1135006623242428562),(235,7047494005754975993983),(236,70375657218136),(237,8707709976288884260908),(238,125905424130092),(242,8707709976289287110700),(243,1026919682362613907),(246,15237582615918338859061),(253,106115020169312),(254,16980115540),(256,14295498848),(257,130857722232928),(260,106115020038240),(262,105563317854232),(266,8560081976655388745767),(275,106114751733804),(276,100067035111527),(281,869298094457823328),(291,96218744381484),(293,1908838),(295,576525630268178473),(298,122060220833894),(299,8449401512213265580076),(300,7121298997547969486944),(301,576525630469578837),(309,15637749862),(310,69825498636343),(337,70125888882923499357519968),(338,465521676315952694070445441068),(341,9334921800491069677612),(346,15906586668),(349,1135006066506440749),(350,12953460780),(361,125907236102188),(365,14832853088),(367,4722897963157522391081),(377,14429765734),(386,869299194304995488),(401,12214255668),(406,810731501515186228),(412,531481386583138329),(423,106115557138476),(424,12953559221),(431,463917494554664985),(432,990909028962713696),(435,1071986467646193708),(438,1135006066237988909),(441,11437512782895235981337),(444,69825901297705),(449,15973785805),(463,69825498644533),(469,69825498619959),(475,103366307348534),(477,14832738400),(485,28412966877251568434323481),(504,10805780576),(505,14430036070),(519,120959232319584),(531,56630754861097),(533,8560320677880999845932),(540,138548666687585),(541,139098422501400),(548,102762568938416952952135700),(556,1712224),(572,8523677793),(574,14295769184),(575,12147949592),(576,1062975420101042345),(577,118761685434470),(591,12215287927),(597,14564384864),(600,122610244640864),(603,14563876960),(614,12544222869320035377172),(619,14832853205),(622,122610379268192),(626,122610245099616),(627,990910679237263456),(633,120960574554208),(636,56630754844713),(639,999920078052524128),(641,999920077515260000),(661,70125815077932806009831520),(668,12886384704),(681,95668116070537),(693,8449577159745693040742),(694,130857454723174),(708,69825968381977),(721,6789226070776260657254),(741,828762947690086502),(747,6752301057431114416230),(795,841837614647162787488695074836),(808,103367511432038939215175702),(816,64878166056985),(821,28682973269609710580377168462815193327465792667654),(826,3481897),(827,3514709),(829,15237560108916392214578),(840,106115691405456),(841,3514649),(867,3383611),(873,12953460894),(889,106115691372688),(892,3383639),(893,8560262116790984835204),(910,11879653534),(924,138549337931908),(926,3383679),(947,954846692477157473),(948,869298094525046944),(964,15906676954),(996,1396149973036736550),(1010,1396149973036736534),(1025,15906676780),(1033,102266795630643),(1056,792721505616273548),(1070,1135009372758876221),(1084,14295441557),(1121,70376663867493),(1128,3383607),(1132,70377267830825),(1133,53332018733111),(1141,11363649245956354228269),(1158,1482836),(1171,97318120980524),(1174,12544177830023884120084),(1175,1531271707766587412),(1201,8523620377),(1209,8560118009301034098824),(1223,70376663818325),(1227,7121298999747529744544),(1274,1387141124380270633),(1276,119859250946199),(1284,8590647381),(1304,8560284665580145475760),(1307,10330559516384881221640),(1405,1053962173263806516),(1430,11363577188362718978073),(1433,16980123837),(1438,138554170360012),(1448,28412966877252667945926681),(1460,103367511432038939215175750),(1519,842274297670394025),(1558,572022030842208341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x86000860d005d 0x1e6c18a834f01c5 0x6401580010c1a 0xbe1738082805b) (w 0xb40178085104d 0x29c000860d0042 0x60158019002a 0x5609582bd00a5)) (q (w 0x55200cc1670375 0x1b4a010c4d7098e 0xae1e2832f026a 0x198c053849d03b1) (w 0x21440fe8001004e 0x30b2016c0010092 0xeda017c6170af2 0x1da2018c8271666))) (q (q (w 0x32418787d91666 0x11e4000405380ea 0x38202bc0a70af2 0x1b1c3f283270982) (w 0xd8c31c81ed11a2 0x96441e86af0b4a 0xc6403988eb0016 0x1f640bd805b0586)) (q (w 0xc402b802710d2 0x14ec016805301de 0x2e0008049014e 0xb6000826d0195) (w 0x17c2d180f70151 0xb440a805b8622 0xb600080490f8e 0x224a02ec3ab0001)))) (q (q (q (w 0x1f6418c805d0216 0x1d402980050062 0x2c0008049005a 0xb0c18c80b8805b) (w 0x9c42887d90063 0x4024800b005a 0x2f7c03f89968017 0x19841008892805b)) (q (w 0x214407280270af2 0x29c02b8027027a 0x2c00080490c2e 0x44b1820c80af) (w 0x1c4002843880e3 0x1c602b800b0002 0x34c33d84611139 0x1adc33b86370892))) (q (q (w 0x30c04086610d5e 0x214405386170942 0x9c43480010092 0x2041b088928103) (w 0x4024885100ce 0x209a033c069004e 0x21443ec80670312 0x15c0388027027a)) (q (w 0x2e00080490016 0x15e000866311b1 0x8412a4067814e 0x25c08340218222) (w 0x4024800b00ce 0x206330813c80e3 0x1f404084f31125 0x1c4072857f004e))))) (q (q (q (q (w 0x1240058067020e 0x2e0008617014e 0x182c2bc825b1009 0x1ff401380610cc6) (w 0x185c0538049101e 0xb2005c00b0002 0x14e4005402d861a 0x49a033c0010092)) (q (w 0x22740e980f5095e 0x14c191826d0fb2 0xc54172807505ae 0x2432029c351030e) (w 0x29c306805305be 0x19c00086630c2e 0x258c005847f0016 0x82409e40538002))) (q (q (w 0x14c02481070016 0x7ec08340678002 0x14c00580010092 0x19c2c4800080e3) (w 0x9c03887d90afe 0x2c48680a700a6 0x421d879a8017 0x17c09b85d680a7)) (q (w 0x433180a7102a 0x17c2c9801e80cf 0x32441380050556 0x2c00080670632) (w 0x7c4b18052803f 0x402c8927093a 0x1200fc05d0016 0x29c00087c7005e)))) (q (q (q (w 0x402c801f0fb2 0x13c4618004803f 0x185c053801f1126 0x41a002c0010cc6) (w 0x7e000804908fa 0x13740eb829b06cd 0xbe00580010302 0x14e09586910159)) (q (w 0x402ec049020d 0x18340fd87d880cf 0x75a02ec00100ba 0x140c14d82b50962) (w 0x132c22c817d0066 0x39400183c50002 0x1c6005812b057a 0x164c27381231461))) (q (q (w 0x3f444e84ab08b2 0x1ac08c407d804e 0xedc03e807100a6 0x1f640a98003027a) (w 0x1640738027057a 0x4ac02e8001003e 0x16408380e50016 0x202001c001003e)) (q (w 0xc2bf80010c2e 0x1662078003814e 0x13401784b70131 0xaf405e804100b2) (w 0x14a017c0030016 0xbc15e806f1082 0x3940058003004e 0xe00f80df00ce)))))) (q (q (q (q (q (w 0x198c233824f0009 0x185c0538003093a 0x15c001401f8002 0x14001402f814e) (w 0xc0108000800b 0x2c03a812b10f2 0x8408f87d08043 0x4001826d000a)) (q (w 0xbc09583a7076e 0x16030879b0016 0x4ac00f80250f21 0xa92010c0050016) (w 0x27e40a185cb03ce 0x1ac097811509ae 0xefc1c386f30712 0x21e40d58613057a))) (q (q (w 0x4ac03a830f0192 0x14010879b0016 0x198c0b5400580c2 0x405385790006) (w 0x258c0014005800a 0x2142001c001000a 0x182c00180010092 0x600f8003009e)) (q (w 0x184400040038c1e 0x2e2c88000800b 0x200fc3e30001 0x10ac00040218c12) (w 0xbe4018000804b 0x2020c5570001 0x1634000404987d6 0x15e0f1800080a7)))) (q (q (q (w 0x202cc1d50001 0x95c000405d8b4e 0x1be3c4800080cf 0x2038c2d30001) (w 0x5e400040758706 0x2062b5800080fb 0x2041c0dd0001 0x18c000400d801a)) (q (w 0x2160ee800080c7 0x2047c16d0001 0x1ec00040978902 0x6036800080f7) (w 0x2cf2014c02910a1 0x1232036c1cb03a2 0x1d9a004c50d0012 0x26600186630c2e))) (q (q (w 0x3e42a9807d0121 0xfcc17984830532 0x35c257824b0ada 0x263c027407d8132) (w 0x26c030807c8137 0x18633186170006 0x10203eca09103d 0x184007401f803e)) (q (w 0x27e00180948137 0x13a032c00300c9 0x26c428800311b6 0x28c06c807c8147) (w 0x13c03088510cd2 0x18601080030136 0xca03ec0031125 0x2d4444e409b80c2))))) (q (q (q (q (w 0x14ac27b84ab027a 0x13422c83630546 0x62c165826b060a 0x1cc03e809b101e) (w 0x2d4204dc06101ca 0x227409e883d06ea 0xa8c29584f70956 0x1f422c8033009a)) (q (w 0x209a051c2cb04d6 0x28c413409b8136 0x184018809b101e 0xd601a80508063) (w 0xc018880f10a2 0x19204dc00f0063 0x184018809b0292 0x19642e80508063))) (q (q (w 0x17c204dc32d0ff9 0x28e22c82bd005e 0x1ea053c3bb15f5 0x33444e8081000e) (w 0x4f441387d90cc2 0x127c03080031126 0x1e407824b0062 0x1c034c069081d)) (q (w 0xb6c053400780c2 0x20c0ae880680f7 0xc02787fd0136 0x20e01a801c8103) (w 0xc03080070102 0x4410140818062 0x5c3cd8043024a 0xfc4001804f003a)))) (q (q (q (w 0x13c00e80170f36 0xc4040880f000e 0x272003c00300c2 0x92c22c8075001a) (w 0x1400340118086 0x102003c061004e 0xaa00bc049011e 0x76072837f00e6)) (q (w 0x86c51b83770321 0x16fc0f580450caa 0x3ac044808b0802 0x2da432883d707de) (w 0x13dc255889d125e 0x19dc33a82a30a56 0x1dc37c873d0d26 0x3435786b70d6a))) (q (q (w 0x28c22c89f5038a 0x1f6425080c30c72 0x203c3b9813d107a 0x92c0c4801d00fa) (w 0xc0098617000e 0xc00988510132 0xc04a800f001b 0x224a006c00d0022)) (q (w 0x34034800301b6 0x20c407400f801e 0x3402d800f0006 0x2540084007800e) (w 0x140038003001e 0x72c00f40078042 0xea006c0850016 0x1f62007c79b12c6))))))) (q (q (q (q (q (w 0x463cd882706be 0x3e03e8007001e 0x4e1bf80730059 0x4c3cd83390fb1) (w 0x1c03e8619001e 0x19c14a8108801f 0xbc0f2822904ba 0x1c042800b00e2)) (q (w 0xfec00440138842 0x227426580670122 0x11bc114824700d6 0xf5c0f281db125a) (w 0x1c0428071005e 0x89c24e812b0026 0x67400c40098186 0x6c44e8963004a))) (q (q (w 0x214005812b0012 0x4240334009904e 0x794020859d0452 0x203c004806d167a) (w 0x89c042800d0f36 0x26003812b0016 0xc743ec83790029 0x3c03e849d0012)) (q (w 0x8543e44009800e 0x360058363033a 0x132c0fa80c10cd5 0x1e426487c90126) (w 0x6409d8363033a 0x1abc36388d102ce 0x2cc59686b70cee 0x3cc59e4013800e)))) (q (q (q (w 0x4006801900de 0x11a000c2c30016 0x1bc2f480970206 0x16402b87390026) (w 0xb0c1b984cd0002 0x1adc44e88d10cee 0x2cb401b839f0d5e 0x20f4061881306da)) (q (w 0x21a43cd880f104e 0x127430c800b0ee6 0x240038011000e 0x1fa000c00f00fa) (w 0xc3416183c70156 0x56c330857d0fb2 0x12743cd880f073e 0x1c000807d0c32))) (q (q (w 0xc640114001800a 0x26000800700be 0x209c00484270fb1 0x26003807d093a) (w 0x2406484f90fb1 0x403e849d101e 0xf1a000c005000e 0x8cc161805d0236)) (q (w 0x1c186800b0066 0xf2c19b83048013 0xf444e88270536 0x12c27284f70012) (w 0x134037805d0a06 0x1164019817d1126 0x1e6c07280070006 0x186400180fa8013))))) (q (q (q (q (w 0x243ec857d0f36 0x140008007101e 0x1bec16189728013 0xc6402f8055010e) (w 0x2425b80e50016 0x284057400b8002 0x1b4c0de817f061e 0x1342f380630b7e)) (q (w 0x103c22c8053014a 0x400484b701ca 0x6010800b000e 0x1e6c0008029101d) (w 0x13a004c0050042 0x27a005c0030002 0x14c00b400d8002 0x41a007c739005e))) (q (q (w 0x192008c001001a 0x22009c003037e 0x3c00980158162 0x36010800d0022) (w 0xe427f8197007d 0x240038459096e 0x60008850801f 0x3c38e804d00c5)) (q (w 0xd4007c009011a 0x15f408940118006 0x68400880138fb2 0x2c006880f0002) (w 0x3600180070012 0x68415d8051001d 0x4c407400f8006 0x84006400f801e)))) (q (q (w 0x31403d8154801b 0x66c09c80cf07e2 0xc004803500ca 0x40d0800d002a) (w 0x40d0800f0006 0xc003800b0012 0x50042 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h14 h28 h56 h58 h60 h62 h100 h120 h122 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2480437 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4023,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z950,(R u100 Z1867 100),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z319 71),Z4123,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1137 7),Z2193,Z3382⟩,⟨Z540,(R (R Z1391 u89 89) u123 123),Z2411,Z3746⟩,⟨(R u71 Z751 71),Z1581,(R u120 Z2674 120),Z3942⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4043,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z996 u28 28),(R u101 Z1901 101),(R u57 Z3011 57)⟩,⟨⟨(R u71 Z363 71),Z4147,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1193,(R u60 Z2239 60),Z3501⟩,⟨Z592,Z1447,Z2453,Z3818⟩,⟨Z796,Z1603,Z2753,(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4066,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1025,(R u37 (R u7 Z1971 7) 37),(R u122 Z3202 122)⟩,⟨Z455,Z1225,(R u37 Z2294 37),Z3577⟩,⟨(R Z647 u69 69),Z1527,Z2541,Z3883⟩,⟨Z864,(R Z1654 u128 128),(R Z2829 u56 56),Z3981⟩⟩,⟨⟨⟨Z188,Z4091,Z188,Z188⟩,Z1088,(R u57 Z2067 57),(R (R Z3263 u123 123) u125 125)⟩,⟨Z491,Z1331,Z2368,Z3642⟩,⟨(R u7 Z710 7),Z1551,Z2616,Z3922⟩,⟨Z905,(R u100 Z1749 100),(R u120 Z2895 120),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4027,(R u65 Z23 65),(R u65 Z23 65)⟩,Z961,(R u37 Z1873 37),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u71 Z327 71),Z4131,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1158 71),(R (R Z2217 u105 105) u123 123),Z3388⟩,⟨Z550,Z1422,Z2418,Z3763⟩,⟨Z775,Z1585,(R u120 Z2680 120),Z3946⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4049,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1001,Z1931,(R u60 Z3057 60)⟩,⟨⟨(R u71 Z367 71),Z4153,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1209,Z2253,Z3515⟩,⟨Z596,Z1475,Z2465,Z3824⟩,⟨Z800,Z1610,(R u120 Z2781 120),(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z158,Z4071,Z158,Z158⟩,Z1051,(R u101 (R u71 Z1997 71) 101),Z3220⟩,⟨Z470,Z1229,(R (R Z2325 u105 105) u125 125),Z3593⟩,⟨Z686,Z1534,Z2557,(R Z3898 u14 14)⟩,⟨Z879,(R Z1658 u128 128),(R u120 Z2836 120),Z3986⟩⟩,⟨⟨⟨Z285,(R Z4099 u62 62),Z285,Z285⟩,Z1102,Z2132,(R u60 Z3283 60)⟩,⟨Z499,Z1353,Z2372,Z3665⟩,⟨(R u7 Z722 7),Z1556,Z2639,Z3926⟩,⟨Z915,(R u100 Z1753 100),(R (R u120 Z2907 120) u128 128),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4033,(R u65 Z32 65),(R u65 Z32 65)⟩,Z970,(R u101 Z1889 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4135,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1167 71),(R (R Z2222 u105 105) u123 123),Z3433⟩,⟨(R Z572 u28 28),Z1428,Z2427,Z3780⟩,⟨(R Z782 u14 14),Z1590,(R u100 Z2689 100),Z3951⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4055,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1011,(R u101 Z1936 101),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z386,Z4161,Z386,Z386⟩,(R u120 Z1215 120),(R u100 Z2260 100),Z3564⟩,⟨Z611,(R Z1497 u125 125),Z2483,Z3841⟩,⟨Z804,(R Z1628 u28 28),(R u120 Z2791 120),(R Z3971 u14 14)⟩⟩,⟨⟨⟨Z179,(R Z4077 u62 62),Z179,Z179⟩,Z1058,(R u120 (R u100 Z2049 100) 120),Z3235⟩,⟨Z478,(R u57 Z1250 57),Z2356,Z3615⟩,⟨Z699,Z1538,(R Z2567 u58 58),Z3905⟩,⟨Z891,(R u37 (R u1 Z1678 1) 37),Z2843,Z3991⟩⟩,⟨⟨⟨Z293,Z4115,Z293,Z293⟩,Z1121,(R u122 Z2162 122),Z3328⟩,⟨Z515,(R Z1365 u28 28),Z2376,Z3707⟩,⟨(R u71 Z736 71),Z1564,(R (R Z2644 u113 113) u123 123),Z3930⟩,⟨Z926,(R Z1787 u36 36),(R (R u120 Z2911 120) u128 128),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4039,(R u1 Z37 1),(R u1 Z37 1)⟩,Z989,(R u101 Z1895 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u7 Z340 7),Z4141,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1174 71),(R u60 Z2229 60),Z3446⟩,⟨Z583,Z1437,Z2435,Z3786⟩,⟨Z790,Z1595,(R u101 Z2729 101),Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4059,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1020,(R u101 Z1940 101),(R u57 Z3118 57)⟩,⟨(R u65 Z424 65),(R u120 Z1221 120),(R Z2272 u124 124),Z3570⟩,⟨Z631,Z1501,(R Z2487 u128 128),Z3868⟩,⟨(R u65 Z840 65),Z1634,(R u120 Z2795 120),(R Z3975 u14 14)⟩⟩,⟨⟨⟨Z184,Z4086,Z184,Z184⟩,(R Z1072 u69 69),(R u120 (R u100 Z2054 100) 120),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨Z482,(R (R Z1310 u28 28) u58 58),Z2362,Z3632⟩,⟨Z703,Z1542,Z2594,Z3914⟩,⟨Z901,Z1730,(R u120 Z2886 120),(R Z3997 u62 62)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4119,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1127,Z2174,Z3339⟩,⟨Z526,Z1384,Z2392,Z3716⟩,⟨(R u71 Z745 71),Z1569,(R u60 Z2649 60),Z3938⟩,⟨Z944,(R u100 Z1857 100),(R u57 Z2922 57),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4024,(R u65 Z19 65),(R u65 Z19 65)⟩,Z952,(R u100 Z1868 100),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z320 71),(R Z4128 u62 62),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1139 7),Z2194,Z3384⟩,⟨Z541,(R Z1392 u123 123),Z2412,Z3754⟩,⟨Z758,Z1582,(R u100 Z2676 100),Z3943⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4044,(R u65 Z64 65),(R u65 Z64 65)⟩,Z997,(R u101 (R Z1904 u69 69) 101),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z364 71),Z4148,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1194,(R u60 Z2242 60),Z3508⟩,⟨Z593,Z1468,Z2460,Z3820⟩,⟨Z797,Z1604,Z2760,(R Z3962 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4068,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1028,(R u37 (R u7 Z1973 7) 37),(R (R Z3208 u125 125) u128 128)⟩,⟨Z456,(R u120 Z1226 120),(R u101 Z2304 101),Z3578⟩,⟨(R Z651 u69 69),Z1528,Z2544,Z3886⟩,⟨Z868,(R Z1655 u128 128),(R Z2830 u56 56),Z3982⟩⟩,⟨⟨⟨Z247,Z4092,Z247,Z247⟩,Z1089,(R u57 Z2070 57),(R u60 Z3270 60)⟩,⟨Z493,(R u122 Z1334 122),Z2369,Z3644⟩,⟨(R u7 Z713 7),Z1553,Z2618,Z3923⟩,⟨Z906,(R u100 Z1750 100),(R u120 Z2898 120),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,Z964,(R u37 Z1879 37),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u71 Z328 71),Z4132,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1161 71),(R Z2218 u105 105),Z3390⟩,⟨Z555,Z1423,Z2420,Z3769⟩,⟨Z777,Z1586,(R u100 Z2683 100),Z3947⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4050,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1004,(R u101 Z1932 101),(R (R u60 (R Z3073 u58 58) 60) u188 188)⟩,⟨⟨(R u71 Z368 71),(R Z4156 u62 62),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1210,(R u100 Z2254 100),Z3531⟩,⟨Z597,Z1487,Z2466,Z3830⟩,⟨Z801,Z1615,(R u120 Z2783 120),(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4072,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1053,(R u101 (R u71 Z1999 71) 101),Z3221⟩,⟨Z472,(R u57 Z1239 57),Z2329,Z3596⟩,⟨Z691,Z1535,(R Z2562 u58 58),Z3900⟩,⟨Z880,(R u37 (R u1 Z1666 1) 37),(R u120 Z2837 120),Z3988⟩⟩,⟨⟨⟨Z287,(R Z4100 u62 62),Z287,Z287⟩,Z1103,(R Z2140 u58 58),Z3317⟩,⟨Z500,(R Z1362 u28 28),Z2373,Z3666⟩,⟨(R u7 Z725 7),Z1557,(R (R Z2641 u113 113) u123 123),Z3927⟩,⟨Z917,(R u100 Z1754 100),(R u120 Z2908 120),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4034,(R u65 Z33 65),(R u65 Z33 65)⟩,Z973,(R u101 Z1890 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z334,(R Z4138 u62 62),Z334,Z334⟩,(R u71 Z1169 71),Z2223,Z3437⟩,⟨Z577,Z1431,Z2430,Z3782⟩,⟨Z785,Z1591,(R u120 (R u100 Z2692 100) 120),Z3952⟩⟩,⟨⟨⟨Z87,Z4056,Z87,Z87⟩,Z1017,(R u101 Z1937 101),(R (R u60 (R (R Z3078 u28 28) u58 58) 60) u188 188)⟩,⟨⟨Z387,(R Z4167 u62 62),Z387,Z387⟩,(R u120 Z1217 120),Z2262,Z3566⟩,⟨(R (R Z621 u5 5) u14 14),(R (R Z1498 u89 89) u125 125),(R Z2484 u128 128),Z3854⟩,⟨Z805,(R Z1629 u28 28),(R u120 Z2792 120),(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z181,Z4078,Z181,Z181⟩,Z1064,(R u120 Z2051 120),Z3236⟩,⟨Z479,(R u57 Z1251 57),Z2358,Z3616⟩,⟨Z700,Z1539,(R u122 Z2584 122),Z3906⟩,⟨Z892,(R u101 (R u65 Z1692 65) 101),Z2847,Z3992⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4116,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1123,(R Z2165 u105 105),Z3333⟩,⟨Z522,(R Z1366 u28 28),Z2377,Z3708⟩,⟨(R u71 Z739 71),Z1565,(R Z2645 u123 123),(R Z3935 u62 62)⟩,⟨Z932,(R u100 Z1799 100),(R u57 Z2919 57),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4040,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z991 u28 28),(R u101 Z1896 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u7 Z342 7),Z4142,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1175 71),(R u60 Z2233 60),Z3449⟩,⟨Z586,(R Z1443 u124 124),Z2439,Z3787⟩,⟨Z791,Z1597,(R u101 Z2736 101),(R Z3958 u62 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4060,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1021,(R u101 Z1941 101),(R u57 Z3123 57)⟩,⟨(R (R Z436 u89 89) u105 105),Z1222,Z2276,Z3572⟩,⟨Z632,Z1502,(R u57 Z2490 57),Z3875⟩,⟨(R u65 Z843 65),Z1638,Z2799,(R (R Z3978 u14 14) u62 62)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4087,(R u100 Z185 100),(R u100 Z185 100)⟩,(R Z1073 u69 69),(R u100 Z2055 100),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z483,(R (R Z1311 u28 28) u58 58),Z2365,Z3633⟩,⟨Z704,Z1545,Z2598,Z3919⟩,⟨Z902,Z1732,(R u120 Z2888 120),Z3998⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4120,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1128,Z2177,Z3351⟩,⟨Z529,(R Z1388 u89 89),Z2395,Z3718⟩,⟨(R u71 Z746 71),Z1571,Z2651,(R Z3939 u14 14)⟩,⟨Z945,(R u100 Z1859 100),(R u57 Z2923 57),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4025,(R u65 Z21 65),(R u65 Z21 65)⟩,Z956,(R u100 Z1869 100),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z321 71),(R Z4129 u62 62),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1146 7),Z2196,Z3385⟩,⟨Z545,(R (R Z1393 u89 89) u123 123),Z2414,Z3756⟩,⟨Z764,Z1583,Z2677,Z3944⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4045,(R u65 Z65 65),(R u65 Z65 65)⟩,Z999,(R u37 Z1910 37),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z365 71),(R Z4151 u62 62),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1196,Z2250,Z3509⟩,⟨Z594,Z1469,Z2462,Z3821⟩,⟨Z798,Z1605,Z2772,(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z141,Z4069,Z141,Z141⟩,Z1032,(R u37 (R u7 Z1974 7) 37),Z3211⟩,⟨Z467,(R u120 Z1227 120),(R u101 Z2311 101),Z3579⟩,⟨Z682,Z1529,Z2545,Z3895⟩,⟨Z875,(R Z1656 u128 128),(R u120 Z2833 120),Z3983⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4093,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1091,(R u57 Z2074 57),(R u60 Z3271 60)⟩,⟨Z496,(R Z1335 u89 89),Z2370,Z3645⟩,⟨(R u7 Z714 7),Z1554,Z2619,Z3924⟩,⟨Z909,(R u100 Z1751 100),(R u120 Z2901 120),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4029,(R u65 Z26 65),(R u65 Z26 65)⟩,Z966,(R u37 Z1880 37),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u71 Z330 71),Z4133,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1163 71),(R (R Z2219 u105 105) u123 123),Z3424⟩,⟨(R Z569 u28 28),Z1425,Z2421,Z3775⟩,⟨Z778,Z1588,(R u120 (R u100 Z2685 100) 120),Z3949⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4052,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1005,(R u101 Z1933 101),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u188 188)⟩,⟨⟨(R u71 Z369 71),Z4157,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u120 Z1212 120),Z2256,Z3545⟩,⟨Z598,(R (R Z1495 u89 89) u125 125),Z2468,Z3833⟩,⟨Z802,Z1616,Z2788,(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4073,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1054,(R u101 (R u71 Z2000 71) 101),Z3233⟩,⟨Z473,(R u57 Z1242 57),Z2330,Z3613⟩,⟨Z696,Z1536,(R Z2563 u58 58),Z3902⟩,⟨Z881,(R u37 (R u1 Z1672 1) 37),(R u120 Z2839 120),Z3989⟩⟩,⟨⟨⟨Z288,Z4102,Z288,Z288⟩,Z1107,(R Z2141 u58 58),Z3319⟩,⟨Z503,(R Z1363 u28 28),Z2374,Z3670⟩,⟨Z728,Z1559,(R (R Z2642 u113 113) u123 123),Z3928⟩,⟨Z921,Z1763,(R (R u120 Z2909 120) u128 128),Z4009⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4035,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z980,(R u101 Z1891 101),(R (R u122 Z2998 122) u124 124)⟩,⟨⟨(R u7 Z335 7),Z4139,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1171 71),(R u60 Z2226 60),Z3439⟩,⟨Z578,Z1432,Z2432,Z3783⟩,⟨Z787,Z1592,(R u37 Z2703 37),Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4057,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1018,(R u101 Z1938 101),(R u57 Z3116 57)⟩,⟨(R u1 Z398 1),Z1219,(R u100 Z2264 100),Z3568⟩,⟨Z628,(R (R Z1499 u89 89) u125 125),(R Z2485 u128 128),Z3861⟩,⟨Z806,(R Z1631 u28 28),(R u120 Z2793 120),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4083,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1067,Z2052,Z3237⟩,⟨Z480,(R u57 Z1253 57),Z2359,Z3619⟩,⟨Z701,Z1540,Z2586,Z3908⟩,⟨Z894,(R u101 (R u65 Z1698 65) 101),Z2850,Z3993⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4117,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1124,Z2170,Z3335⟩,⟨Z523,Z1372,Z2380,Z3713⟩,⟨(R u71 Z740 71),Z1566,(R (R Z2646 u113 113) u123 123),(R Z3936 u62 62)⟩,⟨Z935,Z1817,(R u57 Z2920 57),(R Z4015 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4041,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z992 u28 28),(R u101 Z1898 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u71 Z361 71),(R Z4145 u62 62),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1182,(R u60 Z2235 60),Z3463⟩,⟨Z587,(R Z1444 u124 124),Z2442,Z3789⟩,⟨Z794,Z1598,(R u101 Z2742 101),Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4063 u62 62),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1022,Z1957,(R u57 Z3124 57)⟩,⟨Z440,(R u120 Z1223 120),(R u37 Z2285 37),Z3574⟩,⟨Z635,Z1505,(R u57 Z2493 57),Z3880⟩,⟨(R u65 Z849 65),Z1643,Z2804,(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4088,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1075 u69 69),(R u120 (R u100 Z2056 100) 120),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z484,(R (R Z1312 u28 28) u58 58),Z2366,Z3635⟩,⟨Z705,Z1546,Z2601,Z3920⟩,⟨Z903,(R Z1734 u36 36),(R u120 Z2889 120),Z3999⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4121,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1132 7),Z2183,Z3353⟩,⟨Z535,(R (R Z1389 u89 89) u123 123),Z2404,Z3722⟩,⟨(R u71 Z748 71),Z1572,(R u60 Z2656 60),Z3940⟩,⟨Z947,(R u100 Z1865 100),(R u57 Z2924 57),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4026,(R u65 Z22 65),(R u65 Z22 65)⟩,Z958,(R u100 Z1870 100),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z322 71),Z4130,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1148 7),Z2214,Z3386⟩,⟨Z546,Z1421,Z2415,Z3762⟩,⟨Z768,Z1584,(R u120 (R u100 Z2679 100) 120),Z3945⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4048 u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1000,(R u37 Z1911 37),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z366 71),Z4152,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1205 u56 56),(R u100 Z2251 100),Z3512⟩,⟨Z595,Z1470,Z2463,Z3823⟩,⟨Z799,Z1606,(R u120 Z2780 120),(R Z3964 u14 14)⟩⟩,⟨⟨⟨Z155,Z4070,Z155,Z155⟩,Z1050,(R u101 (R u71 Z1988 71) 101),Z3215⟩,⟨Z469,(R u120 Z1228 120),(R u101 Z2317 101),Z3589⟩,⟨Z683,Z1530,Z2553,Z3896⟩,⟨Z877,(R Z1657 u128 128),(R u120 Z2834 120),Z3984⟩⟩,⟨⟨⟨Z284,Z4094,Z284,Z284⟩,Z1101,Z2117,Z3274⟩,⟨Z497,Z1341,Z2371,Z3663⟩,⟨(R u7 Z716 7),Z1555,Z2620,Z3925⟩,⟨Z914,(R u100 Z1752 100),(R (R u120 Z2906 120) u128 128),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4032 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,Z969,(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u71 Z332 71),Z4134,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1165 71),(R (R Z2220 u105 105) u123 123),Z3432⟩,⟨(R Z570 u28 28),Z1426,Z2424,Z3776⟩,⟨(R Z780 u14 14),Z1589,(R u120 Z2686 120),Z3950⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4054,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1008,(R u101 Z1934 101),(R (R u60 (R (R Z3075 u28 28) u58 58) 60) u188 188)⟩,⟨⟨(R u71 Z370 71),(R Z4160 u62 62),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1213,(R u100 Z2258 100),Z3563⟩,⟨Z599,(R (R Z1496 u89 89) u125 125),(R Z2482 u128 128),Z3839⟩,⟨Z803,Z1622,(R u120 Z2790 120),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z178,Z4074,Z178,Z178⟩,Z1056,(R u100 Z2048 100),Z3234⟩,⟨Z477,(R u57 Z1248 57),(R (R Z2353 u14 14) u62 62),Z3614⟩,⟨Z697,Z1537,(R Z2565 u58 58),Z3904⟩,⟨Z882,(R u37 (R u1 Z1677 1) 37),(R u120 Z2841 120),Z3990⟩⟩,⟨⟨⟨Z290,Z4114,Z290,Z290⟩,Z1109,(R Z2143 u58 58),Z3324⟩,⟨Z512,(R Z1364 u28 28),Z2375,Z3675⟩,⟨(R u71 Z733 71),Z1560,(R Z2643 u113 113),Z3929⟩,⟨Z924,Z1765,(R (R u120 Z2910 120) u128 128),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4037,(R u1 Z36 1),(R u1 Z36 1)⟩,Z986,(R u101 Z1892 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u7 Z339 7),Z4140,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1172 71),Z2227,Z3443⟩,⟨Z580,Z1434,Z2434,Z3784⟩,⟨Z788,Z1594,(R u37 Z2710 37),Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4058,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1019,(R u101 Z1939 101),(R u57 Z3117 57)⟩,⟨(R u65 Z415 65),Z1220,(R u100 Z2267 100),Z3569⟩,⟨Z629,Z1500,(R Z2486 u128 128),Z3866⟩,⟨(R u1 Z823 1),(R Z1632 u28 28),(R u120 Z2794 120),(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4085,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1070 u69 69),(R u120 Z2053 120),Z3257⟩,⟨Z481,Z1288,Z2361,Z3620⟩,⟨Z702,Z1541,(R Z2590 u113 113),Z3910⟩,⟨Z895,Z1712,Z2858,Z3994⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4118,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1126,Z2171,Z3337⟩,⟨Z525,Z1375,Z2382,Z3715⟩,⟨(R u71 Z742 71),Z1568,Z2647,Z3937⟩,⟨Z940,(R u100 Z1855 100),(R u57 Z2921 57),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4042,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z994 u28 28),(R u101 Z1899 101),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z362 71),Z4146,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1184,Z2236,Z3469⟩,⟨Z588,(R Z1446 u124 124),Z2448,Z3792⟩,⟨Z795,Z1600,(R (R Z2748 u113 113) u125 125),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4064,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1023,(R u37 (R u7 Z1962 7) 37),(R u122 Z3201 122)⟩,⟨Z454,(R u120 Z1224 120),(R u37 Z2291 37),Z3575⟩,⟨Z644,Z1511,Z2511,Z3881⟩,⟨(R (R Z859 u89 89) u113 113),Z1653,Z2806,Z3980⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4090,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1076,(R u120 Z2057 120),(R (R Z3262 u123 123) u128 128)⟩,⟨Z490,(R (R Z1314 u28 28) u58 58),Z2367,Z3641⟩,⟨(R u7 Z707 7),Z1547,Z2615,Z3921⟩,⟨Z904,(R Z1736 u36 36),(R u120 Z2891 120),Z4000⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4122,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1135 7),Z2191,Z3372⟩,⟨Z538,(R (R Z1390 u89 89) u123 123),Z2409,Z3724⟩,⟨(R u71 Z749 71),Z1580,(R u60 Z2662 60),Z3941⟩,⟨Z948,(R u100 Z1866 100),(R u57 Z2925 57),Z4021⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
