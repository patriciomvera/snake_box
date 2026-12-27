import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2267079 : Store4 := (node (node (node (node (node (lf 286725) (lf 89464347826477860678582280) (lf 103367511432038939215151126) (lf 3326223)) (node (lf 5436088337) (lf 62125695672337) (lf 53332555735073) (lf 3244369)) (node (lf 972865490711134356) (lf 103366643761306) (lf 7584194667) (lf 92369177608216)) (node (lf 106113677893777) (lf 630853) (lf 8523800663) (lf 106113677893777))) (node (node (lf 78582687194285503361908741) (lf 10994736881380318601250) (lf 15101272279) (lf 3359011)) (node (lf 1946329107) (lf 106114751733905) (lf 7181492323) (lf 3211615)) (node (lf 6936696433977169445004) (lf 69823350956087) (lf 62129856897071) (lf 1409068)) (node (lf 1351717) (lf 1044953874094915720) (lf 14093884496544902529118) (lf 1351717))) (node (node (lf 92919001325701) (lf 6936768500368374268044) (lf 6510321755) (lf 3391797)) (node (lf 1237015) (lf 169328146415636) (lf 108203214755541699262988326) (lf 3408231)) (node (lf 10671579287) (lf 106115691372719) (lf 62129856946225) (lf 139653010145376)) (node (lf 94569074278532) (lf 14832771277) (lf 17249067233) (lf 94569074278532))) (node (node (lf 112711552868493) (lf 12819226795) (lf 69825498701855) (lf 3277119)) (node (lf 118209782145171) (lf 3825655833) (lf 15638257833) (lf 3359091)) (node (lf 53330676293661) (lf 11806208975238511067168) (lf 9445818464107210014928) (lf 53330676293661)) (node (lf 127005875364007) (lf 1080987069898653840) (lf 3350935) (lf 127005875364007)))) (node (node (node (lf 1335429) (lf 1044931881915957412) (lf 119311441649815) (lf 3375385)) (node (lf 11879587985) (lf 62126769446929) (lf 12986944728738332016672) (lf 3424597)) (node (lf 10404368998033204142098) (lf 103916399599773) (lf 7584194605) (lf 126454038577176)) (node (lf 123705863905425) (lf 1630279) (lf 7986667575) (lf 123705863905425))) (node (node (lf 11074183301) (lf 1053937981860438178) (lf 14564384921) (lf 3375401)) (node (lf 1946361877) (lf 8855234388183685070992) (lf 7315431461) (lf 3375457)) (node (lf 1302559) (lf 34638576148511) (lf 140203907735787) (lf 1490998)) (node (lf 303139) (lf 181426532859980) (lf 14093884494345342271550) (lf 303139))) (node (node (lf 11342585993) (lf 3288719403) (lf 53332555702301) (lf 3522869)) (node (lf 47830836387863) (lf 93694038668630720082395158) (lf 127558852591782) (lf 3539303)) (node (lf 14966579351) (lf 140200686117023) (lf 62129722499121) (lf 1966192)) (node (lf 30239724216359) (lf 15906611405) (lf 141304358772929) (lf 30239724216359))) (node (node (lf 385055) (lf 16040583343) (lf 12913288357382577635358) (lf 3440961)) (node (lf 963870386419851410) (lf 4362543145) (lf 16175145129) (lf 3449251)) (node (lf 53330676293649) (lf 1441187618644951072) (lf 1007735) (lf 53330676293649)) (node (lf 1384489) (lf 5839151123) (lf 3514795) (lf 1384489)))) (node (node (node (lf 872488965) (lf 1044931881915941000) (lf 999917878962077846) (lf 3490073)) (node (lf 3422724115) (lf 106114751783081) (lf 9445746397716005191888) (lf 3359063)) (node (lf 981871590655615122) (lf 105565801250972) (lf 132507057627309) (lf 1277980)) (node (lf 1335331) (lf 15436792007) (lf 8523833451) (lf 1335331))) (node (node (lf 1122313) (lf 11068532859376786292748) (lf 1777817) (lf 3522857)) (node (lf 1946329093) (lf 417827) (lf 1603340847549022244) (lf 3514795)) (node (lf 2080595991) (lf 69823216672815) (lf 140203773485287) (lf 123158187999296)) (node (lf 2751766533) (lf 15705260236) (lf 141304358756543) (lf 2751766533))) (node (node (lf 24740957888517) (lf 4228243499) (lf 123709890863261) (lf 3473719)) (node (lf 10256777031044749778962) (lf 105015642742935) (lf 7584161895) (lf 3342703)) (node (lf 35736342749213) (lf 140200551866543) (lf 111225344864161882050265136) (lf 35736342749213)) (node (lf 56628540203047) (lf 62128917192781) (lf 1157564758318907584) (lf 56628540203047))) (node (node (lf 1433759) (lf 35737416622121) (lf 140202833862815) (lf 3227975)) (node (lf 84626873552489231146975240) (lf 1531963) (lf 7449960547) (lf 3416479)) (node (lf 106113677910173) (lf 141300197630113) (lf 1007715) (lf 106113677910173)) (node (lf 57727649128487) (lf 5973254165) (lf 3178765) (lf 57727649128487)))) (node (node (node (lf 2483134469) (lf 58826892337187) (lf 5973401625) (lf 3277083)) (node (lf 10403111059) (lf 97318390276241) (lf 9445746396616225063072) (lf 3490135)) (node (lf 88521223397525) (lf 35738356244511) (lf 1957999) (lf 126455112319016)) (node (lf 87650737709102135901454371) (lf 15637995657) (lf 2089087) (lf 87650737709102135901454371))) (node (node (lf 1188972292932182020) (lf 130303739125925) (lf 6376087579) (lf 3440941)) (node (lf 86321931657363) (lf 3959840803) (lf 65428391780391) (lf 3457381)) (node (lf 6375858207) (lf 106115691405495) (lf 1144046262788341934) (lf 126458199326806)) (node (lf 368677) (lf 6241755205) (lf 140754602934462) (lf 368677))) (node (node (lf 9887797121270329483268) (lf 11879702695) (lf 53332690034775) (lf 3391803)) (node (lf 100615985504407) (lf 104465886920854) (lf 16175145191) (lf 3457393)) (node (lf 18143888220177) (lf 9371810785588751483038) (lf 141303419363565) (lf 18143888220177)) (node (lf 100617059377319) (lf 15101206733) (lf 3252619) (lf 100617059377319))) (node (node (lf 2214731785) (lf 26941055115281) (lf 1144036915530088606) (lf 3244363)) (node (lf 84628054252200188107194376) (lf 855787295844155546) (lf 16040960235) (lf 3441023)) (node (lf 123708011454623) (lf 9445602264933595480224) (lf 811059) (lf 123708011454623)) (node (lf 57727649128457) (lf 1531274456344330260) (lf 3211535) (lf 57727649128457))))) (node (node (node (node (lf 286739) (lf 89464347826477860678565896) (lf 103367511405016791359471638) (lf 3211543)) (node (lf 10805715081) (lf 35737416572945) (lf 53332287299617) (lf 3342673)) (node (lf 972861642219094152) (lf 104466155389082) (lf 62129722712109) (lf 100065759117336)) (node (lf 123705863938193) (lf 565253) (lf 8523800631) (lf 123705863938193))) (node (node (lf 10000343173) (lf 102816082665643) (lf 123709622509721) (lf 3457315)) (node (lf 1946329107) (lf 132504104607913) (lf 6913024035) (lf 3277151)) (node (lf 8117414157133615939732) (lf 69823350956079) (lf 69826572574767) (lf 105565330604086)) (node (lf 2751766563) (lf 1044953874766020744) (lf 14093884496544902529086) (lf 2751766563))) (node (node (lf 11342520453) (lf 8707709976289488486540) (lf 6241869853) (lf 3424565)) (node (lf 30238247673875) (lf 169328549068820) (lf 131407277777063) (lf 3424615)) (node (lf 12819095707) (lf 106115691372703) (lf 62129856913489) (lf 131956831289446)) (node (lf 1368103) (lf 15906513101) (lf 17249067201) (lf 1368103))) (node (node (lf 95118293049477) (lf 16040452267) (lf 69825364451415) (lf 3350935)) (node (lf 118209782210711) (lf 35737953558569) (lf 15638257833) (lf 3391859)) (node (lf 35736342700049) (lf 1441187619047669808) (lf 8892402629997261095088) (lf 35736342700049)) (node (lf 819750800968704162) (lf 712787) (lf 3449251) (lf 819750800968704162)))) (node (node (node (lf 1335443) (lf 8560081976655523119240) (lf 122060287959238) (lf 3408153)) (node (lf 14027071633) (lf 97318524526761) (lf 12986944727638820388896) (lf 3473749)) (node (lf 102815008792731) (lf 106115557073053) (lf 62129722466349) (lf 131951596797976)) (node (lf 123708011454617) (lf 21878194247) (lf 2105577) (lf 123708011454617))) (node (node (lf 13221666949) (lf 1417261) (lf 1843417) (lf 3408169)) (node (lf 1677893637) (lf 8855301943827497287824) (lf 1603340847951921220) (lf 3408225)) (node (lf 2214846491) (lf 69823216705591) (lf 140203907735783) (lf 139650191573046)) (node (lf 3020234789) (lf 1794253) (lf 115457101795695841518534718) (lf 3020234789))) (node (node (lf 11342651529) (lf 3288719399) (lf 6241755165) (lf 3359031)) (node (lf 47832447000599) (lf 93696104730989123407855654) (lf 1071984270166769830) (lf 3359083)) (node (lf 14966841503) (lf 105015911309487) (lf 62129454063665) (lf 139654083887216)) (node (lf 56628003282983) (lf 14832738445) (lf 17248952545) (lf 56628003282983))) (node (node (lf 148437157003280) (lf 1450033) (lf 140202833862875) (lf 3522881)) (node (lf 1253401) (lf 4362543129) (lf 1908905) (lf 3187075)) (node (lf 87046200935750735069642768) (lf 141300197744817) (lf 974947) (lf 87046200935750735069642768)) (node (lf 22542605918217) (lf 6241804357) (lf 3547567) (lf 22542605918217)))) (node (node (node (lf 1409359877) (lf 1400875) (lf 122060220711062) (lf 3522841)) (node (lf 1812127763) (lf 132503030849705) (lf 8302034753247350751392) (lf 3408215)) (node (lf 1286173) (lf 1564735) (lf 131957302050988) (lf 100066832859176)) (node (lf 2885984291) (lf 14564335815) (lf 8523833435) (lf 2885984291))) (node (node (lf 22541666164741) (lf 11068532859376786243596) (lf 1794139) (lf 3195179)) (node (lf 1946329093) (lf 417811) (lf 1603340847951675428) (lf 3375461)) (node (lf 4228112411) (lf 69823216672799) (lf 140203773452463) (lf 126456722931776)) (node (lf 335909) (lf 1679437) (lf 140203773386943) (lf 335909))) (node (node (lf 42334217674757) (lf 4228243495) (lf 123160135155916) (lf 3506487)) (node (lf 10256777044239291965458) (lf 12752183462) (lf 7047274537) (lf 3375473)) (node (lf 35736342749209) (lf 140200551866527) (lf 13577312605488510795824) (lf 35736342749209)) (node (lf 10847144912193109418018) (lf 62128917192721) (lf 3187075) (lf 10847144912193109418018))) (node (node (lf 11678236816) (lf 62125695688745) (lf 140202699579551) (lf 3342663)) (node (lf 84628054252200188107210772) (lf 11585104751532957909034) (lf 8255299691) (lf 3359103)) (node (lf 123705863954589) (lf 869299194305052832) (lf 1007699) (lf 123705863954589)) (node (lf 57728185999399) (lf 1531274456747098180) (lf 3195149) (lf 57728185999399)))) (node (node (node (lf 4630618117) (lf 58827831861283) (lf 53332287348761) (lf 3326235)) (node (lf 1220629) (lf 132503030833321) (lf 843875) (lf 3539287)) (node (lf 121506840682651) (lf 69823350956091) (lf 62129856929895) (lf 131952670539816)) (node (lf 11208532131) (lf 1044953874766020804) (lf 69827243663455) (lf 11208532131))) (node (node (lf 84122371432581) (lf 130303739125901) (lf 14967087323) (lf 3457325)) (node (lf 86321931657349) (lf 169328549183524) (lf 61029808136231) (lf 3506533)) (node (lf 10805829783) (lf 106115691405487) (lf 1144045712696983726) (lf 1753174)) (node (lf 303109) (lf 5167947789) (lf 1153061708313116862) (lf 303109))) (node (node (lf 9887797121271134814221) (lf 12819243183) (lf 69825498701915) (lf 3440955)) (node (lf 118208171548823) (lf 104465886920854) (lf 16175145191) (lf 3482023)) (node (lf 35736342732825) (lf 9371810785588483047582) (lf 132507192074417) (lf 35736342732825)) (node (lf 127005338443943) (lf 16175079633) (lf 3260675) (lf 127005338443943))) (node (node (lf 3288473609) (lf 62125695672361) (lf 1843297) (lf 3260747)) (node (lf 84122774184073) (lf 104466222637226) (lf 16040943787) (lf 3473791)) (node (lf 88521223381137) (lf 1153027620231053472) (lf 679987) (lf 88521223381137)) (node (lf 89464347826477860678582308) (lf 1531274456746983444) (lf 3244303) (lf 89464347826477860678582308))))) (node (node (node (node (lf 141839281831940) (lf 128104984289447) (lf 103367511432038389123694614) (lf 3227927)) (node (lf 11879456905) (lf 62126769446953) (lf 12986944728738600517712) (lf 3375445)) (node (lf 972865490711134344) (lf 106115557187757) (lf 7315742765) (lf 105563317338136)) (node (lf 123708011454621) (lf 13758931077) (lf 7986798679) (lf 123708011454621))) (node (node (lf 11074084997) (lf 102815948431523) (lf 1777879) (lf 3211559)) (node (lf 172051) (lf 132503030800529) (lf 7047241797) (lf 3318163)) (node (lf 8117414157133615939724) (lf 69823350956063) (lf 69826438291503) (lf 117659958689846)) (node (lf 2751766563) (lf 1044953874766004360) (lf 14093884496544902398014) (lf 2751766563))) (node (node (lf 92919001391241) (lf 8707709974640019669132) (lf 6510321741) (lf 3473717)) (node (lf 47830433718291) (lf 1499191) (lf 130857454854342) (lf 3457383)) (node (lf 14966579355) (lf 140200686117047) (lf 62129856913457) (lf 1884262)) (node (lf 30239321546787) (lf 14832738501) (lf 141304358904033) (lf 30239321546787))) (node (node (lf 112711552966797) (lf 12819226791) (lf 69825364418591) (lf 3375425)) (node (lf 819742003801809042) (lf 35737953558553) (lf 1974505) (lf 3539315)) (node (lf 53328528744465) (lf 1441187619047669792) (lf 9445818464106941382832) (lf 53328528744465)) (node (lf 1035923583082487970) (lf 745555) (lf 3457285) (lf 1035923583082487970)))) (node (node (node (lf 10872832132) (lf 1044928033423917192) (lf 122060287959190) (lf 3424537)) (node (lf 14027202705) (lf 106114751783085) (lf 141302345490641) (lf 3490133)) (node (lf 102814874558611) (lf 105565801365676) (lf 7315497005) (lf 1245208)) (node (lf 123708011454609) (lf 21878325319) (lf 1908953) (lf 123708011454609))) (node (node (lf 13221798021) (lf 11068262641749675245580) (lf 15101272217) (lf 3424553)) (node (lf 1677893637) (lf 450611) (lf 1603340847951921188) (lf 3440993)) (node (lf 2214846487) (lf 69823216705583) (lf 132507192058031) (lf 1523770)) (node (lf 24741763391493) (lf 1925325) (lf 141304358887647) (lf 24741763391493))) (node (node (lf 756688309946753156) (lf 4228259887) (lf 12839366271999406604316) (lf 3408183)) (node (lf 47832446984211) (lf 93696104730989123407855638) (lf 130857387475110) (lf 3539307)) (node (lf 1318945) (lf 105015911309471) (lf 13577312605488510992464) (lf 2080894)) (node (lf 56628540153895) (lf 8707854109071898083468) (lf 17248952513) (lf 56628540153895))) (node (node (lf 1302673) (lf 35737416622125) (lf 140202833862871) (lf 3547567)) (node (lf 18143619768329) (lf 3825541145) (lf 7449976939) (lf 3219847)) (node (lf 87046201075363972919820304) (lf 141300197744801) (lf 974931) (lf 87046201075363972919820304)) (node (lf 57727112241189) (lf 6241804309) (lf 3178761) (lf 57727112241189)))) (node (node (node (lf 2483101701) (lf 32438747504683) (lf 1777753) (lf 3195163)) (node (lf 10134659219) (lf 132504104607919) (lf 9445746397716005191840) (lf 3424599)) (node (lf 10478164982626875818004) (lf 35738356244535) (lf 130307833036972) (lf 105564391079976)) (node (lf 2886000675) (lf 15638077639) (lf 8523833403) (lf 2886000675))) (node (node (lf 22541666230281) (lf 97318390292645) (lf 6376104027) (lf 3309867)) (node (lf 237589) (lf 3959873587) (lf 1892455) (lf 3391845)) (node (lf 4228112407) (lf 96111964126363120197550110) (lf 1080995317913796782) (lf 1572928)) (node (lf 2751766533) (lf 5436448837) (lf 140754603065566) (lf 2751766533))) (node (node (lf 42334217805837) (lf 7449468967) (lf 121510666272924) (lf 3522871)) (node (lf 100615582834835) (lf 12752183446) (lf 62129454243881) (lf 3408241)) (node (lf 53328528793625) (lf 140200551833775) (lf 13577312605488242360368) (lf 53328528793625)) (node (lf 100616656707747) (lf 1513262256791060496) (lf 3195139) (lf 100616656707747))) (node (node (lf 1187857) (lf 62126769446959) (lf 1008928926708973726) (lf 3162443)) (node (lf 84628054252196339615170568) (lf 11585104751532957909018) (lf 7449960491) (lf 3383707)) (node (lf 106113677910169) (lf 1153027620231151792) (lf 1007667) (lf 106113677910169)) (node (lf 57727112241161) (lf 1531274456747098132) (lf 3244301) (lf 57727112241161)))) (node (node (node (lf 2483200005) (lf 10994520702001000833058) (lf 6510288921) (lf 3490077)) (node (lf 1677893651) (lf 106114751766673) (lf 876643) (lf 3178845)) (node (lf 103914654638229) (lf 35738356211759) (lf 69826572574827) (lf 1376296)) (node (lf 11476983971) (lf 972891882010476680) (lf 69827243663423) (lf 11476983971))) (node (node (lf 92918464454789) (lf 130304007577765) (lf 14967070875) (lf 3522861)) (node (lf 83572884127876) (lf 169328549183508) (lf 108203214782563847118798918) (lf 3539301)) (node (lf 12819112095) (lf 106115691405471) (lf 1974385) (lf 139652339056726)) (node (lf 95119098552483) (lf 7315628109) (lf 140203706269886) (lf 95119098552483))) (node (node (lf 95117487743109) (lf 16040468655) (lf 69825498701911) (lf 3522875)) (node (lf 118209782161559) (lf 4362543159) (lf 132506789404841) (lf 3506545)) (node (lf 53328528777241) (lf 1581121) (lf 141303419314353) (lf 53328528777241)) (node (lf 127005875314855) (lf 15101206673) (lf 3285391) (lf 127005875314855))) (node (node (lf 5435957257) (lf 35737416605713) (lf 53332690051105) (lf 3342667)) (node (lf 720660063086346376) (lf 104466222637210) (lf 130857723322538) (lf 3506559)) (node (lf 106113677893785) (lf 1153027620096835744) (lf 13651140118577370775602) (lf 106113677893785)) (node (lf 89464347790445215167578120) (lf 1761367) (lf 3260687) (lf 89464347790445215167578120))))) (node (node (node (node (lf 1204357) (lf 792726454291169416) (lf 122610110881943) (lf 3277079)) (node (lf 14026940553) (lf 62125695639569) (lf 12986944728738600517664) (lf 3391829)) (node (lf 972865490711117960) (lf 106115557187741) (lf 7584194637) (lf 117657945423896)) (node (lf 106113677861009) (lf 13691822212) (lf 7986798647) (lf 106113677861009))) (node (node (lf 13221568645) (lf 129205167038635) (lf 14564384921) (lf 3227943)) (node (lf 1946361877) (lf 132504104607889) (lf 7046996005) (lf 3342687)) (node (lf 8117414157133615890572) (lf 34638576148527) (lf 13503584176538450182190) (lf 126456051843126)) (node (lf 3020202019) (lf 876621) (lf 14093884496544365527102) (lf 3020202019))) (node (node (lf 10268844169) (lf 8707709976289488437388) (lf 6510321693) (lf 3506485)) (node (lf 30238650343447) (lf 34638307581975) (lf 130857454854310) (lf 3506535)) (node (lf 12819095703) (lf 140200686117039) (lf 62129856716849) (lf 139653412798566)) (node (lf 56627600613411) (lf 15906480325) (lf 141304358904001) (lf 56627600613411))) (node (node (lf 253969) (lf 16040452263) (lf 12913288357932669026334) (lf 3408193)) (node (lf 963857191877664914) (lf 31339772715033) (lf 16175145129) (lf 3252619)) (node (lf 53330676293657) (lf 11806208975238511067168) (lf 9445818463007429755056) (lf 53330676293657)) (node (lf 1035927981531652258) (lf 679955) (lf 3482023) (lf 1035927981531652258)))) (node (node (node (lf 1089541) (lf 1044931881915957384) (lf 118761685827734) (lf 3473689)) (node (lf 7674638256168252833928) (lf 132503030849709) (lf 141302345375905) (lf 3539285)) (node (lf 120409073885339) (lf 103916332482716) (lf 132507057873069) (lf 139648178307096)) (node (lf 8265006124671624773776) (lf 15503909063) (lf 17181769944) (lf 8265006124671624773776))) (node (node (lf 7231862348606289805445) (lf 11068532859376786292772) (lf 15101272217) (lf 3457321)) (node (lf 204821) (lf 483379) (lf 1603338648525766692) (lf 3490145)) (node (lf 4228128799) (lf 69823216705567) (lf 140203907735727) (lf 117660629778496)) (node (lf 3020234789) (lf 1925339) (lf 141304358887615) (lf 3020234789))) (node (node (lf 24740957921293) (lf 7449485359) (lf 123709890977949) (lf 3424567)) (node (lf 47832447049751) (lf 93696104703966975552176150) (lf 1908841) (lf 3285391)) (node (lf 18144022470681) (lf 140200551866551) (lf 13577312605488510992432) (lf 18144022470681)) (node (lf 30239724199971) (lf 1712209) (lf 17248821441) (lf 30239724199971))) (node (node (lf 1433745) (lf 62125695688749) (lf 123710025162911) (lf 3211591)) (node (lf 48930482233353) (lf 35737953443865) (lf 7315742763) (lf 3277179)) (node (lf 88521357631641) (lf 141300197728433) (lf 974899) (lf 88521357631641)) (node (lf 26940786663433) (lf 5570600981) (lf 3227913) (lf 26940786663433)))) (node (node (node (lf 4630585349) (lf 32438613270563) (lf 6510288983) (lf 3244315)) (node (lf 10403094675) (lf 106114751766697) (lf 9445746397715736690848) (lf 3473751)) (node (lf 10478164982626875768844) (lf 35738356244527) (lf 131957301805228) (lf 117659019165736)) (node (lf 6644129827) (lf 14564253833) (lf 13946306040904549089338) (lf 6644129827))) (node (node (lf 1188963496839159812) (lf 103915460059301) (lf 8255168603) (lf 3375405)) (node (lf 172037) (lf 3691405331) (lf 61029808365639) (lf 3424613)) (node (lf 6375596055) (lf 96114251522628260181950494) (lf 1144046262788374702) (lf 139650862661696)) (node (lf 3020201989) (lf 6241787981) (lf 140754603065534) (lf 3020201989))) (node (node (lf 9887797112474236461060) (lf 7449600047) (lf 1826911) (lf 3359035)) (node (lf 118207768879251) (lf 12282282134) (lf 7584161833) (lf 3441009)) (node (lf 53330676293663) (lf 140200551833759) (lf 13577312604388730732592) (lf 53330676293663)) (node (lf 127004935774371) (lf 1513271052884082704) (lf 3227907) (lf 127004935774371))) (node (node (lf 1140957193) (lf 35737416605737) (lf 1144037465621479582) (lf 3195211)) (node (lf 84628054252200188107210760) (lf 94905178124557991190806554) (lf 109412288176133265261609002) (lf 3408255)) (node (lf 123705863954585) (lf 1153027620231151776) (lf 811091) (lf 123705863954585)) (node (lf 26940786647049) (lf 1531272257321074708) (lf 3162383) (lf 26940786647049)))) (node (node (node (lf 4630814725) (lf 10994736874783114616866) (lf 15101272279) (lf 3178785)) (node (lf 1677893651) (lf 132503030833297) (lf 811043) (lf 3277149)) (node (lf 121508719730837) (lf 35738356211743) (lf 69826572574823) (lf 139649252048936)) (node (lf 93469629776035) (lf 1044949476048404616) (lf 69826975096895) (lf 93469629776035))) (node (node (lf 9731907717) (lf 130303739076749) (lf 1810525) (lf 3375413)) (node (lf 85771907383428) (lf 1387139474911428628) (lf 108203214782563847118798886) (lf 3359079)) (node (lf 14966595743) (lf 140200686117051) (lf 62129856946257) (lf 1835104)) (node (lf 95119098552453) (lf 14027432133) (lf 17249067249) (lf 95119098552453))) (node (node (lf 95118293082253) (lf 11745452199) (lf 53332690001951) (lf 3244351)) (node (lf 100615985488019) (lf 3825655849) (lf 1908967) (lf 3539313)) (node (lf 35736342732817) (lf 35738356162593) (lf 141303419117745) (lf 35736342732817)) (node (lf 127005875298467) (lf 16174948497) (lf 3326211) (lf 127005875298467))) (node (node (lf 3288604689) (lf 62126769446957) (lf 53332689952801) (lf 3178833)) (node (lf 7969714099905612644488) (lf 855787295844155546) (lf 1941613) (lf 3539327)) (node (lf 123705863938201) (lf 1613893) (lf 8523800679) (lf 123705863938201)) (node (lf 89464347826474012186542088) (lf 103367511432038939215151174) (lf 3293455) (lf 89464347826474012186542088))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122a3a7c27f06c5 0x12fa224c3d10892 0xb2a0e8c1d10a42 0x73417184bf0af2) (w 0x60c0b980728a43 0x1d46378864082e7 0x11522f1c5e30c85 0x1b9c33c4455875e)) (q (w 0x190e00283a90bae 0x19aa3a9c6f10d0d 0xab415e466b8bd6 0x1ae636d86b88eab) (w 0x1d6625687578c8a 0x142ebc5d90bad 0x175437685f88bb3 0x19a23adc00500d6))) (q (q (w 0x1bd4325475d8dd2 0x1afa3afc6650c97 0xc404746bf8dea 0x1d8e15782bc8ec3) (w 0x1d960c4842f092d 0xaea346c5e90d19 0x63403947678366 0x6740f3476982f2)) (q (w 0x1db60dc82ba8ed7 0xaea3b7c05f011d 0x178430047718356 0x42c17e45e180d6) (w 0x17dc37585ec8c03 0x15f22f6c06b0072 0x62403946e18dc2 0x1dd634686468ee7)))) (q (q (q (w 0x19043bbc6f10c15 0x19262f586488c83 0x1a523bcc6f50cc9 0x1dee37c86958dd2) (w 0x1ba4327477d8802 0x121a3bfc6f90c9f 0x1ba437c478188ba 0x1bd437947838d86)) (q (w 0x19523c3c6b30f0b 0x1ba436146558bd6 0x1bce3bc86f28d87 0x1aba3bcc6f10d55) (w 0x51c07346af8d62 0x16e23c4c2d305ae 0x1bb433b478b8292 0x1e3603583a90bf2))) (q (q (w 0x18a23c7c32b0b49 0x1e4e16787918c96 0x126235bc6e90d6d 0x1bb4319479587b6) (w 0x1e5e3a886668c67 0x18523bcc7790d0d 0x132230ac6030dda 0xefc1c34799871e)) (q (w 0x7021dfc3a30742 0x1e6e108820f0336 0x1b5435ac6f10d69 0x1e7e14880728f3b) (w 0x191231dc6db0c75 0x4f403947a18bce 0xb623d1c25b027b 0x1ca3d2c1d90682))))) (q (q (q (q (w 0x1d5c25747a7867a 0x1eae1a285b68f53 0xb5a3d6c649057d 0x123c0c747af83aa) (w 0x123e1c7840e831f 0x8423d8c1dd0419 0x1e5c161429b8536 0x1e5c1b447b386d2)) (q (w 0x1ede3ba82c08f6b 0xfda3dcc4310b1d 0x76403947bb8eea 0x1efe19c82d48f7b) (w 0x1f06107819b0421 0x1f0e1a3834900e5 0x8b411984ef0441 0x1f1e27587b88f8b))) (q (q (w 0x1ca3e4c34f05a9 0x11742d2428b8516 0x1e9e19d87a68f97 0x16e23e6c2250601) (w 0x192416047cf88da 0xd441a980728fa3 0x17a62f4861c8fa7 0xea230ec34b05f5)) (q (w 0xe3c20946778cee 0x1f5628f854c8827 0x18723ebc265041d 0xd3417e461d8446) (w 0x187403987d98216 0x160c19582cc8fb7 0x1f7e16e87b28fbb 0x1a220c7c13b031d)))) (q (q (q (w 0x97410746898dd2 0x1d5c15d47e184ce 0x15bc2ba85a48fc7 0x1f9e2ca82f28fcb) (w 0x15a62d485690b4d 0x14822d3c3e30801 0x160c190851f09aa 0x9a413182fa8a43)) (q (w 0xe422d4c4f90a6e 0xf4c2ab47e989c6 0x1fb637685d48fd7 0x15a23f7c2af0575) (w 0x123a3f8c51f08ba 0x19d41d447f381ba 0x97403945d38ba6 0xf7c03946758112))) (q (q (w 0xa9c14a80728feb 0x1fe60ee84c88fef 0xd8a149c29300e5 0x36403947fb8642) (w 0x4fc04480728ffb 0x17f436786608fff 0x200603583370cc3 0x1a42401c33905f9)) (q (w 0x2bc16146918dea 0x134c0e681fa900b 0x161c0e682ca900f 0x202e06e82d69013) (w 0x1dc20bbc1770ee5 0x1d743064773855e 0x184635886108ebb 0x20360e483270595)))))) (q (q (q (q (q (w 0x17761d485dd0cf5 0xb4a0d6c1ad0405 0x13a42b3467b83aa 0x204605783f6901f) (w 0xb4a409c0dd05a9 0x15dc1fb48158626 0x59c0794817895e 0x11f40794819883a)) (q (w 0x207606e840e9037 0x1a1a40fc6b50c55 0x19e41d446878eee 0x1dde18982d48cf3) (w 0xb4a316c6e90c59 0x179c317482183ba 0x1d5e3ab82c08bcf 0x1aa411c49b0979))) (q (q (w 0x17ac30945f98bf2 0x1836374860c8bd7 0x1ca309c15d0915 0xbe2374c29d051a) (w 0xcf619e82f98216 0x209606585890599 0x802413c1d50f11 0x1e8431748298386)) (q (w 0x1e862bd83f48c5f 0xbac161482b857e 0x20be15682be905b 0x30c3ad48318366) (w 0x10ac2c74833818e 0x128c321483589ca 0x146c32144a18942 0x20e602583a0906f)))) (q (q (q (w 0x4f241dc43109d6 0x4f616b82d504ca 0xaf241ec2ad059d 0x12b2320c0f90c82) (w 0x126c2698807103e 0x6cc26b8202903f 0x10740578640907f 0x1d7e3af83648c83)) (q (w 0x163a1d4c67d0751 0x1dd41fa467d8ba2 0x1afc3144841857a 0x2116210840c9087) (w 0x211e3a385870e55 0xffa424c52b0989 0x12c1d2484b8712 0x17ba426c43109d6))) (q (q (w 0x12c10745ef8dce 0x83c1cb84c8909f 0x16bc169485183ba 0x49a429c1dd098e) (w 0x131a42ac05f02f6 0xb0242bc52b09b6 0x1241074859855e 0x131a42ec2a510b7)) (q (w 0x902296c1db0a5a 0x103242fc1bd044a 0x2102430c0c108ae 0x131a431c56f0ada) (w 0x100a432c1db0a66 0x15b41fa486787c6 0x21ae18382fc90d3 0x41222ac3ad08a9))))) (q (q (q (q (w 0xd5c039486d81ba 0x36416a486f86aa 0x21ce150879e90e3 0x16ee3e184710b75) (w 0x1ca43ac2ad0ee1 0xe6a43bc3430682 0x41243cc3c50782 0x10ec205487b8096)) (q (w 0xcf6183833c90fb 0xec243fc029017d 0x15942b383c909f2 0x220e0ec82d29103) (w 0x1ef2442c87705a5 0x1ef616a82d301b2 0x12ba443c3e307e9 0x7ea1f7c57707de))) (q (q (w 0x102a444c2bf0c5e 0x14ac2b2488b871e 0x17c09044db89b6 0x1dbe1ef876e911b) (w 0x17f2447c2ad1011 0x198403545fd8d9e 0x22461c784108cc3 0x1ac2fb86eb0c3d)) (q (w 0x224e0e1820e8c3f 0x118e23284630f19 0x90a232c22705f5 0xaf21e5c3c90796) (w 0x38c16a47a18f42 0x142eb8616912b 0x11c3b745d78212 0x1dbe11282fa8c2f)))) (q (q (q (w 0xa3e14f828f00e5 0xb52370c6f50dc1 0x15e4256489781c2 0x1e8e04487a29133) (w 0x197232bc6f50cad 0x1754002465d8cda 0xcd633083348bab 0x16842a78139050e)) (q (w 0x19862d1854f04e6 0x180e00287ed0c05 0x181c2fec5fd00d5 0x20e61c788388fdb) (w 0x226e1f180cb0801 0x125244ec38f0989 0xdea44fc5c908da 0x12fa2e4c3450b92))) (q (q (w 0x228e28f88a18936 0x22961a285c706f5 0x1daa453c3dd00e5 0x172c41a476b84be) (w 0x137626e852c906b 0x63a296c2b50fb9 0x1094247418f8116 0x2176274885c8fbb)) (q (w 0x742435c33910d5 0x106444d41d18b0e 0x13e42ac85369137 0x177c00245598b5e) (w 0x162ed80048bbf 0x1aa010c5e50041 0x17dc03545db8bf6 0x1ae2ff806a8bcb))))))) (q (q (q (q (q (q (w 0x6622fbc6230331 0x1b3427b41998c42 0x13de36584f68bf7 0x15f22ffc6e30af9) (w 0x1bbc2cb457d8dca 0x66637a81988b2f 0x1b1227bc6f509ed 0x1b6c36c46218db6)) (q (w 0x8636d80208c47 0x1a622fbc6db0bed 0x1bc432c46998d62 0x17fe37885fe8cb3) (w 0x18c231ec66d0c79 0x1bac2f246318cda 0x17ce37685f28bcb 0x19da2eac6ed0ba9))) (q (q (w 0x1b9c338466d8dda 0x181637386048ce3 0x12313c6e70c4d 0x1a9403540058d9e) (w 0x186e331861a80d7 0x15622efc6630bbd 0x162444d455984d2 0x19de18487da8cc7)) (q (w 0x143e121850f0761 0xb32352c2ad0595 0xbe403946b1855a 0x127c37042f98f4e) (w 0x1b2e24e86e08d8b 0xc14146829d05f1 0xbe601e808e851b 0x1762366c34f05f5)))) (q (q (q (w 0x21aa367c2b10566 0x8e401746d9821e 0x1d44326423b8476 0xab435882bd0db7) (w 0x1b961ee808e8dc7 0x1ba2373c29706e5 0xce4182837310e2 0xa2e14c828a8dd7)) (q (w 0x1bb60a0809901d1 0x1f72377c5830595 0x1b415446f18182 0x1bd63ae80f88553) (w 0xb9617182e50e01 0x20ca3aec27b0aad 0x115c2dc47db838a 0x21c641286630626))) (q (q (w 0x1bbc3edc1c90fb5 0x21a4165489b8e82 0xd444d84470fb6 0x2a407c80f30066) (w 0x226e1c7839c90d3 0xb2a454c4250e75 0xad4173852d0fb6 0x342455c32b0b06)) (q (w 0x1e3230ac1090c2a 0x137c26348ad87a2 0x22c605782bc915f 0x22ce33387510ee1) (w 0x13642e584210b1d 0xa140b387490e7e 0xd8c1b2873b0e8a 0x192c33388251012))))) (q (q (q (q (w 0xc543b1863f0ea2 0xab4386872d015e 0x1dfc2d142e585ca 0x72429182cb0eff) (w 0x137c26248b58b06 0xf9c1fa48b7871e 0xb9c0ae88689173 0x227a434c41d08f6)) (q (w 0x13c119489f8842 0xd4419404f84f2 0x22ee17380f901e6 0x147423083d30f19) (w 0x193c22d86f90b46 0x21a422484870916 0x160c30486850d52 0x57417388b5083a))) (q (q (w 0x59407c4449888e 0x11843c64869806a 0x42417b48bd88b6 0x17f431a8619043e) (w 0x1b6c15f421f80d6 0x1cec378874485ef 0x186641288090a5a 0x22ec10f847d1171)) (q (w 0x6c4230845b0a3a 0x21a42d285a30346 0x184422486f9057e 0x193c3a886590ea6) (w 0x160c32686530c96 0xcac2ca88b5083a 0x87e05782b505ce 0xcac15a82e70c31)))) (q (q (q (w 0x87c3a887728893 0x1d3417384490c9a 0x173c2e6873f0e92 0xafa10fc7350b86) (w 0x19343a884498366 0xb9c195861908fb 0xfd230cc0af056a 0x11f240dc6631036)) (q (w 0xb2223ec0af05ce 0x132420781c30182 0x1d1426f838f084a 0x2094404873b0593) (w 0x7fa23ec47d05ce 0xe8401884c90386 0x22d621284df071e 0x73445fc49b0981))) (q (q (w 0xdfc45a87450b0e 0x19c41c584d7102e 0x179c35c88690bb6 0x191435f86110d1a) (w 0xb9c15f863f0c8e 0x6cc1fe841d015e 0x1844346881a9183 0x107431f86470d22)) (q (w 0x112440dc0cb07c6 0xca419388c10e76 0x2bc15a82e708fa 0x2024164447d8e1a) (w 0x134c45f42c985ce 0x14ac3a28587039a 0x176c338838b0b6e 0xb241898329064e)))))) (q (q (q (q (q (w 0x192c35f861110d2 0xb9c15f863f0c8e 0xff420e80af056a 0xb2440d873a8593) (w 0x11f43a481b3057e 0x2bc39682b505ce 0x19c41c642c98e1a 0x73401a847d8bb6)) (q (w 0x100c07a8329064e 0x1a443088825059e 0xb9c31f86470c96 0xc9e0658589056a) (w 0x1cec20c83e30892 0x1d34164873f113e 0xad410f80af0c32 0x1cd4386872d05ce))) (q (q (w 0x147c2d1421f85ca 0x16043e542c98afe 0x186628e866c85cb 0xc6c1b186f30591) (w 0x11141d446f38b2a 0x1dec1ff47cb8882 0x99c29b489f8b42 0xb2245fc4c50992)) (q (w 0x165417248c18b2a 0x2a422383f49187 0x11dc20548c5883a 0x1e742a740e381c6) (w 0x23263488608918f 0x1094465c4df0b1d 0x233e0d784ac919b 0xb92468c42b0931)))) (q (q (q (w 0x19fa469c5950636 0x12b246ac3d70ba6 0x176a46bc49b09a6 0x1eca46cc323064a) (w 0x188432248db8356 0xe2c15f84bd11bb 0x15fc46fc6710d9e 0x103a470c49b0a3e)) (q (w 0x1e5c1b240e381c6 0x23963da876291c7 0x238a473c79706c5 0xb6a471c7630636) (w 0x1ba2474c1c30182 0x23ae1be83770686 0x2042476c15501e5 0x192434682bf0af6))) (q (q (w 0x23be25786bd0d76 0x1692478c7970575 0x14042a748f3865e 0x11fc2b448f58a3a) (w 0x178412985230aaa 0x11041fa447f82aa 0x30407948f787ca 0x70c1d482d708fe)) (q (w 0x1e1426b888911ea 0x21a432286230c7e 0xbb415f86470c22 0x140424e84ac88ff) (w 0x23ee04b80bc91f3 0x168247ec16711c5 0x74a47fc51f0afe 0x127c29189018c4e))))) (q (q (q (q (w 0x153c1c086790936 0x23dc40b88f9095a 0x191434686b90c46 0x135c15f88890c8e) (w 0x13c43c649038366 0x1684197832d088a 0x230c22e83f50afa 0x23dc2ca83e30b02)) (q (w 0x1a3447b847e865f 0x240c15f85070c8e 0xabc05782ed0366 0x173c39f841d0e52) (w 0x103a23fc72d0e1a 0x5541c780f30182 0x109447085e10e8a 0xe041c186790752))) (q (q (w 0x23dc40b88f90e76 0x184434686b9065e 0x191c32286490f0a 0x6cc26b82bf0c7e) (w 0x107415780af05da 0x9cc14388e18e7e 0x1cb438685cf08fe 0x1d8c18d88e688ff)) (q (w 0x1cb423f8735050a 0x11fe38680af05da 0x1cfc142816711c9 0x1d342e185c10e6a) (w 0x2bc176872d08fe 0x22d43a2447f8e1a 0x222439d837f0396 0x135c470832f102e)))) (q (q (q (w 0x179c35c88690366 0x19243c286110d1a 0xbb431f86470c8a 0x107423d82af015e) (w 0xabc17688b0916b 0x12641ee888491cf 0x135c44481c30856 0x22d439f82ed0366)) (q (w 0x22d647382af015e 0x1d14470842b1195 0xa1c1bd83131182 0x1e1445a826b04e6) (w 0xb4a45ac8e70c7e 0x6cc26b88890386 0xdec135870d05da 0x2bc45a874d068a))) (q (q (w 0x169a45ac2af0e1a 0x155439d85270972 0x12541ea845708da 0x3bc40b842b0702) (w 0x20fc47c888901da 0x2bc17681b309ae 0x1a0c368874d0e7e 0xd8c18d83170bc2)) (q (w 0x179c35c86230cce 0x54c0b186910d1a 0x191c322875102ce 0xa143b188e50c7e) (w 0xabc23f88b50e6a 0x1cb438682ed015e 0x2c07340ef8e52 0x12e626f874488ff)))))))) (q (q (q (q (q (q (q (w 0xb542dc81490fed 0xcbc3a68345114a 0x105421288690e76 0x139441a858f0e7e) (w 0x19243c286110d1a 0x1734473863f0c8e 0xcbe15780af05da 0x172c3a688fd0e7d)) (q (w 0x86c2fb45278b7e 0x17e42ea866d093e 0x9c401981ef03ee 0x3e406480c5088a) (w 0x206443483f511ca 0x1cfc1f1816711ee 0x1054212842b0e76 0x1a343088645055e))) (q (q (w 0xbb405787630c8e 0xe041eb84888193 0x16e440b868308ae 0xc4c18c81f90bc2) (w 0xd9407c82710e9a 0x107443488e511c6 0x1abc346861102ce 0x199c32286b90c8e)) (q (w 0xbb405787630ea2 0x1e5439f41ef8366 0x2bc29380c903de 0xcbc39a874905da) (w 0x1c3439680ef0e92 0x2302064c21f0e52 0x141c33c40ef8636 0x86e05788e283df)))) (q (q (q (w 0x19b2064c0c90e39 0x87e47c84b30702 0x165419685230b45 0x153c1e88618865b) (w 0x1184479432f8aae 0x187c0b645278b2a 0x17de30180d282db 0xfd2301c0af0ec5)) (q (w 0xd8a30cc3e5086a 0x113218bc271062e 0xfda341c5dd0d3e 0x12121dcc3f50772) (w 0x1b1234fc3d1088a 0x1b461d485df0572 0x155c12a84a903f5 0x1a0a2aac2730aaa))) (q (q (w 0x186630c83f50772 0x155c19783d30bf1 0x1a0e2ec88d8865f 0x1e5615882b30362) (w 0x17e245ac1a50959 0xb52470c3330662 0x70c25f48e38182 0x9e613c820291cb)) (q (w 0x239e18d828506c5 0x1132479c16706c9 0x27c1fb444d8d3a 0x12a41d485df07ce) (w 0x19b234ec5070a02 0x87e47c821f0a0e 0x802194c3290599 0x6d4101420191d2))))) (q (q (q (q (w 0x58c2ed48e98066 0xb2c3ed82cc91fb 0x6b601981ac8fb7 0x22d228dc51b0979) (w 0x19fc1ea48b5893e 0x4c609882f49207 0x3da482c34505a9 0xda207bc155018e)) (q (w 0x168a483c28302c6 0x6d440b49098656 0x242e35a87530706 0xd8a486c1df098d) (w 0xca2487c2710646 0x2032194c2b5018e 0x4ac17a480d856a 0x121a095c31906ca))) (q (q (w 0x233a096c12d026e 0xf9c1fb4137893a 0x244e43b83769223 0x24561a285c306ed) (w 0x38c13383af0a6d 0x245e1c784c50992 0xfd248cc419110d 0x1a64329491b815e)) (q (w 0x42430d83a8923b 0x24c17982f509de 0xf6c468410985ea 0x99c0f144ef8b96) (w 0x16820f1c4c9098a 0x207a30dc58108ba 0x23460d7827b0a12 0x1ff209bc505026d)))) (q (q (q (w 0x21dc16982d503c2 0x126423888a68ffb 0x13ac38e48a7892a 0x2486206873a923f) (w 0x1abc0798861090d 0x71c41b48618c22 0x87a41bc4c1097a 0xe2c33785d5034a)) (q (w 0x126c1c18381106e 0x141c2808642906f 0x12bc25581b5034a 0x218436386bb106e) (w 0xf941f383e30e76 0x69624d841d0ada 0x12ac0f5853f097d 0xe4229fc49b095e))) (q (q (w 0x14fc1bf839d081a 0x248229fc3cf0062 0x1a1435f853f0b0a 0x122c07c868b0d72) (w 0x1a3c2f580f30182 0x1a24356848708ae 0x111c05481a5118a 0x137c3a2815d083a)) (q (w 0x1cfc2c684e50e92 0x1c720d2c91f099e 0x694275853f85da 0x16360d988ee834b) (w 0xe2c338c6710cf1 0x23ac30e8768906f 0x1eac3a6461d860a 0x1da42bf826711df)))))) (q (q (q (q (q (w 0x9ac2a0837b097e 0x248616981c31112 0x16542d58457092d 0x1da41ee851f0afe) (w 0xd141a088770e9a 0x1cb415789210626 0x12b428487210c3a 0x191435f87850d72)) (q (w 0x6cc24d82c30c7e 0x70c40a43418856 0x19a40fd83610c3b 0x201432285e30bce) (w 0xd0439a815b050a 0xd0617680a90366 0x4cc02c85f30bf1 0x222202cc115022e))) (q (q (w 0x20c208ac1b3055a 0x45e17686c90c92 0x45441885410eb1 0x73408b84bf0366) (w 0xbb41a087290b0e 0x69405484cf0936 0xafa08ac4e50e92 0x15e42bb81178f76)) (q (w 0x4ce17681b30b1a 0x4562c581150971 0x696210846d0815 0xd0615683210599) (w 0x247a2a0c3210dc5 0xa941494115822a 0x8a60ce82288527 0x160c16e80b50a81)))) (q (q (q (w 0x209448e86628a83 0x1d6608682fc8b1b 0x1da63ac876f0019 0x45e00a8017022d) (w 0x204248ec1bb057d 0x1d443a982bf003e 0x2ac08b80f90c16 0x8a612f8228923f)) (q (w 0x1ecc1b480150de9 0x99c2db40ab8156 0x1e5c30146f584ca 0x1902490c2eb06ca) (w 0x2fa320c16705d6 0x2fe082810302f6 0xc7c491c15706c9 0xbec1838110924b))) (q (q (w 0x57407949278606 0x100446480f29253 0x24ae370863e9193 0x1b8a099c0af0265) (w 0x1d44458492d815e 0x2bc40d8830925f 0xffc3a986929263 0x24ce22383e307ea)) (q (w 0x24d60c082a106f9 0x21dc0b8879f06e9 0x186a3cfc9351226 0x1d4c1fa49138ae6) (w 0x1d9e1568766926f 0xaf249cc5090a9d 0x2d41b4893b8f2e 0x206c458493d82c2))))) (q (q (q (q (w 0x1ee249fc2ad015e 0x15cc172494189ca 0x6cc46b49438802 0x20942bd840091af) (w 0x22b24a2c0cb0836 0x164c2d048ad87a6 0x10460608410928f 0x22f24a4c5930f19)) (q (w 0x147c16485690b22 0x7be28081ee9297 0x25224a6c3e307fd 0x17c402b49498b22) (w 0x1df42b445f18bca 0xb4c16b83130182 0x1de63bc84868efb 0x250a4a7c1ab0405))) (q (q (w 0x194c32786990df2 0x22b41de84849287 0x14742c9878d065e 0xb940ab81690a46) (w 0x1b5c37c83670ad2 0x12f2197c6690d5a 0x23ca1dec2c90ae2 0x1ba41ba44bd9276)) (q (w 0xd142e181711277 0x61c0824915922a 0x11c08243998732 0x24c6173893092a3) (w 0x254e16a85b10819 0x1344451495581ba 0x15fc28f88229147 0x24dc355482389a2)))) (q (q (q (w 0x16bc1348358926f 0x132e27084ca92af 0x8e01180290419 0x2566291851d0f19) (w 0x256e26b81b303f5 0x163a472c51911c9 0x101c16a495d89ca 0x25861a2895f8b72)) (q (w 0x24ea4b1c4e10ff1 0x24ee0c0817110ee 0x1eaa4b2c13b05a9 0x226415d49678ab6) (w 0x1b3c04e82bc9133 0x25a62fc85db0baa 0xd143d584c305a5 0x25ae06082d68987))) (q (q (w 0x25b6141816906d1 0x249418e81690f19 0x8224b7c36306d2 0x1a924b8c1c30342) (w 0x13140e185190efe 0x163a3bfc5830992 0x10ec44049738b82 0x20c04284ef092e)) (q (w 0xe6c1d18027009a 0x9e21585cb07b6 0x1a6a026c42b12e5 0x172c2c743db8cd6) (w 0x25ce26c88489103 0x3044bac389081d 0x25e60a480e492ef 0x1d6a0f5c1eb01e9))))))) (q (q (q (q (q (q (w 0x119a4bdc1c9038a 0x173c2c744678d42 0x25f6212858e8d43 0x1f0c1bb87ff0b71) (w 0x1ffe15082910b86 0x25fe275842b0d41 0x16ea4c0c16706d1 0x156e15387f70ab6)) (q (w 0x20240e68579097d 0x16d40a585b68b77 0x1f42ab49838a56 0x260c3fa407d80f6) (w 0x5c403947f589b6 0x28415e49858302 0x6ec36785d50143 0x92c25f49878352))) (q (q (w 0x4ec081424f849e 0x3640824989820e 0x263606c82d89317 0xa84148887700e6) (w 0x264628f84be931f 0x12a434e83e507ed 0x26562bb84aa9327 0x27415f499787ee)) (q (w 0xb3a04ec1b30566 0x9940cf41eb83d6 0xba41b1426184c2 0xd924cdc2851333) (w 0xdac42d499d85d6 0xb5c0a3807312ae 0xb4c27084c704d2 0x7024cfc2f103ba)))) (q (q (q (w 0x83c003800b0532 0x10241cb8789041a 0x264088439785ae 0x10261d784fb0602) (w 0xc44204885d0a6d 0x102414c885a8813 0x214c4cf872d0672 0x51c03983970b1e)) (q (w 0xb4c263826905ae 0x102627081dd0ff2 0x1fe610480850419 0x10c43d1887f020d) (w 0x102406a8045041e 0x9a40a380730ff2 0x77426382d705a6 0xfc1c3440989c2))) (q (q (w 0xeb403983a30736 0x22fc133846f091a 0xe3c44e840b0992 0xba416f8722807f) (w 0x1c5416e87128737 0xbb4382439b8736 0xbac380446f85d2 0x11da237c46f0e2a)) (q (w 0x22fc20580db075e 0x16e2246c38f091e 0x9243ad470588d6 0x5a41af82f30326) (w 0x22b42a384f68327 0xbce02482108493 0x12c10844f789d6 0xbac386454789d6))))) (q (q (q (q (w 0x37e06f82d48e2b 0x1c8e24d84d1097d 0x1a6437c89130801 0x147c39186c70d86) (w 0x13e429d487f88ba 0x159c2b28267115b 0xdec09f85b89227 0x1cd24cfc0730f86)) (q (w 0x37c03949a185d6 0x1cde175873681bf 0x76443b80df0019 0x37e170872903aa) (w 0x21dc039896506f5 0x228a4b2c1d903ab 0x24dc24349a38afe 0x126c26884ac926f))) (q (q (w 0x269e23085a4934b 0x23862c188e10bf2 0x26a61a3852f0b6d 0xb4c1bd81d91309) (w 0x111c3bc88c49357 0x163c20a871102ba 0x26b63a6845d07c6 0xee406283830da1)) (q (w 0x169c24e881111ee 0x191c34886e10d1a 0x165415782c10c7e 0x26b43cf83070e5a) (w 0x16041f1845d0e52 0x1cec39f82e1015e 0x10ac20a89a10e9a 0x1b46275858f084a)))) (q (q (q (w 0x1ca24d6c6910b4d 0x26c638689af85c2 0x26ce3a185cd0e65 0x26d639a85cd0e91) (w 0x1c442ca886b0e59 0x1d4c37c88c50c36 0xf8c2d386930d2a 0x38404c873b08ba)) (q (w 0x269204cc0c1083a 0x1c8c28486c10d6a 0x26400681bf0e42 0xb4c16a81c30336) (w 0x26628f857f0342 0x1bec0e186210e45 0x1cb402488c1041e 0x264189833910ee))) (q (q (w 0x266275857f0a3e 0x21ae10780491109 0x1cfc04c874503ba 0x1fc204cc4eb0b9e) (w 0x30437c82d50626 0x1604391887f0d86 0x2644d0487f8a3e 0x22162e1874c8133)) (q (w 0x26617580990e6a 0x26de183898506e5 0x21fc28f81c30ef9 0x1df61f1858508ba) (w 0x230a1e3c3c7070d 0x111c49b48c38656 0x1e2c16a493782c2 0x163a3c5c86f00e6)))))) (q (q (q (q (q (w 0xe5a428c4eb10a2 0xe3c4b149b983ba 0x10ac35089a09377 0x50440146a189d6) (w 0x7644db82a100e6 0xce418382d505a6 0x1c34350873e9007 0xb5c0a389568d43)) (q (w 0x255e0ee84c705a6 0x7524b2c4f712c9 0x13ac0ec891307be 0x21da0eac2a310a2) (w 0x7560ea82d310ba 0x2592368c6d10e19 0x13ac43586d10342 0x21fc3a246d18b32))) (q (q (w 0x1d12428c7490e76 0x21ae3a4873b0efa 0xb4c36882a110ed 0x16640ea886b03ba) (w 0x163c21284150d42 0x77442841d589d6 0x2682368c2d30386 0x13da0eac70d03aa)) (q (w 0x17343a480df0132 0xf3c018839e81bf 0x69c2ec44f786fe 0x1cc44a86d090a3) (w 0xa84148836b083a 0x2643a446d18b9a 0x13ac02182110133 0x37c04c82088087)))) (q (q (q (w 0x173402185cd09d6 0x754350870d0da2 0x1c344d7870d1342 0x2664bf873e8087) (w 0xf7c1cf40df8e6a 0xeac1d783870a6a 0x39c23a8049000e 0x7740a480730722)) (q (w 0xb4c16a85b70dea 0x1cd2073c4eb0b72 0xbac4d880e7068a 0x756212847b0e1a) (w 0xbac0ea85c30e69 0x756021874d0e1a 0x163c3a685c31341 0x1c3402184eb03aa))) (q (q (w 0x1342e1873083ab 0x1cdc4bf87408d43 0xd1421280e68da3 0x13435087310b1e) (w 0x13ac17581d50da2 0x10e4d880430e1a 0xf4073c1bf0421 0x1d5c4d241d58532)) (q (w 0x2612350c5090372 0x1b461be8375068e 0xb4a37ac34f0b6d 0x209a0a3c2d7028e) (w 0xbb438947318016 0xa444c2471385c2 0x842148c37506ee 0x14244d24737807a))))) (q (q (q (q (w 0x3ac02147578372 0x21ae2128916904f 0xb4a413c8270a7d 0x1ca43fc1d90696) (w 0x1f52489c877112a 0x1f5628487570f3a 0x230248bc1a91325 0x20da361c6c30df2)) (q (w 0xb4a41bc45d08b6 0xa8417949658672 0xc0c0a089268543 0xf3408d8110924f) (w 0x8d411c82fd011e 0x1c0168025046e 0x60c22a411b80ba 0x14d41ee84970922))) (q (q (w 0x8d62a482488307 0x1a9211bc4e71101 0x106c49442398ebe 0x63c08142498196) (w 0x63e02581070746 0xc021e6c3150dc5 0x26240744227844e 0x115631782ba81d3)) (q (w 0x10ec23c449183f6 0x152611182fa8877 0xab405782f7059d 0xea41c5851a85ef) (w 0x6740f243a98ce6 0xf9c2ef83a8833b 0x17c37243a987ca 0x171e2e389a88a37)))) (q (q (q (w 0x20c2177c2ef120d 0x1394013462f85be 0x276176809c804f 0x322371c4270fe5) (w 0xbac10d40c983d2 0x1b9618487688437 0x156a3afc30b1229 0xb741e6455b8aba)) (q (w 0xbde17082f6879b 0x2aa3b4c581113d 0x2dc08b40ab85d6 0x16ee2c385ba822f) (w 0x24ea418c5891289 0x135c2aa48818616 0x15762ae89668aab 0x1f6a25ec2eb0979))) (q (q (w 0xb9c0f547db85ce 0xfe20f803e83d7 0x145a173c45d065d 0x180a197c513075a) (w 0xb7c3b3451385d6 0x1d9e17488e68a2f 0x24b244fc2e1127d 0x105c3be48e785c2)) (q (w 0x60e03781828efb 0x210211bc42f046d 0x111c05a83e3082e 0x18bc46e84c0920f) (w 0x237624d8587039a 0x1af21a0c5830681 0x134c46e49158caa 0x24b63f2880891bb))))))))) (q (q (q (q (q (q (q (q (w 0x17620b5c61f02d5 0x90a30fc1b10346 0x181c069493b80be 0x43c17e493f8bfa) (w 0x259e3a9882a928b 0x16824bfc42f0b1d 0x91a4c9c5a504ae 0x147c46349a180c6)) (q (w 0x26be19f82fa9353 0x22e2312c62503a5 0x245c15f409f813e 0x1f3245cc0af123a) (w 0x1b3a3e6c309021e 0x1e5c28b40b18162 0xd6a48bc2e306c6 0x245440449b7851a))) (q (q (w 0x134438c4915855a 0x135c3a147198e36 0x26da38cc71909a6 0x1444287425b84b6) (w 0x8fc27e450f8486 0x19dc1ad826104d2 0x1e9c3e983010286 0xc24032805f0762)) (q (w 0x2092032c2250f9a 0xa3c287423f855a 0xc040a180650f9a 0x986112830905f6) (w 0x1c74394881f0e89 0xe7426f839086b7 0x131c1c8450f874a 0xa141ad4511872a)))) (q (q (q (w 0x235a1adc7350e92 0x1d243a287f10f0e 0xa2c42f471b8e7e 0xc24032876e8f0f) (w 0x1fc62e9890280cb 0x155c10183cf0ec1 0x90c12084ff0342 0x7ec0e1819e8aaf)) (q (w 0x201c3c8888e8ec3 0x226e212889a9207 0x1e224dbc25d0a6d 0xeb41c383a50862) (w 0x24005825b136e 0x96e112830905f6 0x13438689310e7d 0x18ba1d2c7290e3a))) (q (q (w 0x105c4dec3f70eea 0x143c39f809b06fe 0xe94218876501fe 0x16bc2d987290dda) (w 0xbec180825b0d9a 0x224042808d07c6 0xe3c155873b00da 0x137c26384c904ba)) (q (w 0x1c74121828d0336 0x1941128245037a 0xc4c48140ff8612 0x96e36682fb0e52) (w 0x1d14135825d0a72 0xba419089028557 0x10842288492874b 0x118c45e873b0e7e))))) (q (q (q (q (w 0x1d404683b10766 0xbec33b84fd0f46 0x15a40e5859108ae 0x1afc3c287230592) (w 0xe94394857f0a3e 0x1cd4174825b0e9a 0x1f340de871d051a 0x9140d0824304d6)) (q (w 0x72e1848065044a 0x1cd40e586651331 0x9ac0de871d051a 0xc2403282450486) (w 0xe943948815044a 0x1d14155825b0e9a 0x1c7439a82e901fe 0x6f4135828d0e92))) (q (q (w 0x91412181a10336 0x3fe184822500ca 0x1ca20e5c3130edd 0x67c0e181df0d4a) (w 0x235c25687450ad6 0x18a4315864b0d6a 0xba40e587610366 0x67e26b82250366)) (q (w 0x72e1f180cb0805 0x9ac3a48309033d 0x42c180419f8e6a 0x8f40cf871d0f0e) (w 0x19407f84ff051a 0xd6a0cfc309044a 0x212c266423d915e 0x105c22e82e70d2a)))) (q (q (q (w 0x135c1f185810e36 0x1cfc1748749050a 0x1cec405823c8487 0x13fc3a685a90486) (w 0x90e38e873505d2 0x19142f386230aad 0x1b343e987290c5e 0x135c12081a10486)) (q (w 0x1cd41748749050a 0x90e17d83130e3a 0x9161a885c1114d 0x1c7439a82e90479) (w 0xb5c07d851a851b 0x9142d4828d0cee 0x26c05e8243085e 0x3fc27f800b024e))) (q (q (w 0x66c0d0885f0012 0xbec032819f0482 0x235a05ec309044a 0x1d1207dc4d71352) (w 0x1d3407d8243915e 0x1c7439a8749050a 0x914366823c848b 0x2f41e583b109f2)) (q (w 0xba40cd81a109fe 0x217c38e82410e6a 0x1f3407f8065033e 0x1cea05ec309044a) (w 0x1cfc38689311136 0x5cc1e1817b0106 0x16a429983b10fa6 0x13fc394828d09f2)))))) (q (q (q (q (q (w 0x68442f871d078e 0x1940cf82410336 0xbec00487cd01fe 0x2f61848225017a) (w 0x2f436685a9115d 0x1940cf82410336 0x2f607f82250612 0x1d1412d80fb0e99)) (q (w 0x1cd414282e9017a 0x217c38e874909fe 0x1940cf82410342 0x2f607f82250612) (w 0x1cec1c484190395 0x1d1426f87dd0992 0x191434886b911ae 0x394057862f0c7e))) (q (q (w 0x235a072c7290e1a 0x15644578745122a 0x5f41b9837d0626 0x1ca416f84ff01ca) (w 0x1d344b287290b06 0x66c05e89af067a 0x67c42f82410e3a 0x894032800b01fe)) (q (w 0x143a032c2610612 0x17bc01b40bd870e 0x3ee3cb875481cb 0x3ca07fc9a91349) (w 0x21fc0394173826a 0xb7415d419b828e 0x1e9c148419f855a 0x231a0e5c307126a)))) (q (q (q (w 0x8f6284875709a2 0x9063ab81b90fc5 0x235a122c27f0479 0x21d212dc1b30fc6) (w 0x6ac117426185be 0x9f42fc428d84ee 0x1bba148c66d04da 0xaae16e82ad0642)) (q (w 0x7fa173c2df111d 0xe7a19ec1b305be 0x207a1adc025005a 0xf6c1ff437385be) (w 0xece0df89a0874b 0xde01b85ef0bb5 0x169a058c0b10585 0x73445143db88ba))) (q (q (w 0x118e1c3884c8807 0x19ca249c0cb11cd 0xa241b4451b8bbe 0x1d5a2abc1690a73) (w 0x11744a145598d6a 0x16be18d83648b53 0x1794244867f07ad 0x19a447983250b3e)) (q (w 0xaec32385e30d5e 0x9c40b382ed0ade 0x12222d9c283050a 0x167c1dbc487076e) (w 0x178c357866911e6 0x59c2b782bb0c8e 0x1e622cfc5b305da 0x23c41b445b389be))))) (q (q (q (q (w 0xbb42cf86ed8ade 0x167e20e81b302ce 0x115410146ef8e7e 0x25743a444558ade) (w 0x1d862e5895c8e37 0x135c44481c30b65 0x2bc176856f0366 0x1d143b08749050a)) (q (w 0x16042bf86ef0e76 0x1cfc210873a8ddf 0x167c2c086ef0ec3 0x1bbe30e899a8b3f) (w 0xfa3b2c38f004d 0x137c210858f09be 0x135c46747658eca 0x135c25647878a12))) (q (q (w 0x3240a680f28f33 0x38c24786d90182 0x1e32064c38f01d6 0x21a40aa84810aaa) (w 0x1e1a071c41d11ee 0x22a42c745558ad6 0x15ae2c085cd09b2 0x1b6639680c10f7d)) (q (w 0x25722b5c56b0e91 0x1ce43a18787884a 0x16042bf856b1366 0x15ae2cf87350b3e) (w 0x137c21287650cf9 0x166407587330e5e 0x167c0f485810afe 0x1c422b5c56b0a7a)))) (q (q (q (w 0x1cec21287290192 0x1a34462891b087e 0x16642b686470c22 0x15ac17685810b06) (w 0x32620e847b015e 0x11222b5c4df10d5 0x2bc176856f0192 0x1cfc3b2873a8193)) (q (w 0x16042cc80eb0192 0x3262bf874503d2 0x83a1b6c36d05a9 0x1fe402481c10532) (w 0x51c003826900e6 0x1cc43c488af05a6 0x1c5c27081c183ba 0x21c046820e8533))) (q (q (w 0x26ec064871c810f 0x3ac2c080c90532 0x22c2064c57f0e8a 0x112613f82998f6a) (w 0x3262c180c90e51 0x167e05782eb1031 0x1cbe39485890e75 0x1d2414281b30dd9)) (q (w 0x1d2414282988ddb 0xa6638e856f02ce 0x1d12398c9790815 0x161439247338b0a) (w 0x1cce399873a8e87 0x1d9639385890e71 0x1d0e3b285870e85 0x60e2da818310dd))))))) (q (q (q (q (q (q (w 0xda409a824d0bd9 0x206448f83650aae 0x15b40b3841d0c82 0x19a43238611015e) (w 0x1d962b788b10bc6 0x1e263a285870e51 0x26022fac9010be9 0x170439f47b584fe)) (q (w 0x161439e47cd8e9a 0x173c2e187408fa7 0x1d1e3e987468e83 0x23aa3e9c0c90e99) (w 0xa643e647dd9102 0x1f4c2e185bf0e6a 0x70439547e38192 0x1cba0e0c73d0b12))) (q (q (w 0x3ac3f181c110a6 0x1c7a0e0c58b0192 0x10c395c46f0b86 0x32407581c105da) (w 0xa6614c873e8383 0xa6439ec4df0099 0x14523f1c7350fa6 0x15841d583af051e)) (q (w 0xe4c215847509b6 0x21244c1858f0b6a 0x1c82147c4d90a56 0x19143af86b90aaa) (w 0x1cbc48388b10e22 0x1d242b7873f0e76 0x1f4c14787e30e7a 0x258a1c9c71d0382)))) (q (q (q (w 0x163c397878b1372 0x3ac3e9886509c2 0x7061c984e10382 0x3ac0e080430a7e) (w 0x170414c87348383 0x70214cc7d30b7e 0x232a14cc299119a 0x109414c87d30b86)) (q (w 0x25842c742998382 0x11bc395871f0986 0x3ac14c82ed0e26 0x174214cc1c10192) (w 0x22dc20585ad007e 0x163c0e0803f871e 0x1d321c9c29909c2 0x3242c783930b7e))) (q (q (w 0x704212829909c2 0x3242e187d28193 0x70414c84e112fa 0x19a440a83628193) (w 0xafc44485e30386 0x1d240d980af050a 0x1c642b7871d0f12 0x1cca0e0c7350192)) (q (w 0x16fc14cc0c90f0e 0x1ca0e0c1c10fa6 0x32439943938a5e 0x16fc3b287488987) (w 0x1cd4026858f0e7e 0x1f4c0e084eb03d2 0x11ba0e0c4c3084a 0x70607581c10086))))) (q (q (q (q (w 0x20441dc88f901c5 0x188c20e80f310c6 0x184434685e70d72 0x191c322873f0182) (w 0x1d2415f87cf05aa 0x6cc2698345015e 0x1ccc3c487450532 0x3242b6856f0e3a)) (q (w 0x3260e087d30b86 0x13ac2c784250985 0x70406487d30b86 0x324021853f0193) (w 0x107c44540c981d6 0x13343f484c681c7 0x1c3c2bf87088383 0x15fc2c087388533))) (q (q (w 0x94c01b441f8e8e 0x179c334895b1336 0x3243864117822e 0x130e2c0873a88df) (w 0x14563a6846f0dc6 0x2c0048047017d 0x52c0f28073017f 0x202c16a840d04ca)) (q (w 0x107c214826581ba 0x145606485150532 0x1c1a261c4c30e99 0x163a297c70f0b02) (w 0x1ca2aac5cb09b2 0x19f426e814710ba 0x10c426ec1dd09c2 0x158a2b0c41f0a5e)))) (q (q (q (w 0x14ec426802d078e 0xa4c1d783df0a8e 0x7740a5847700e6 0x202c16a840d03b2) (w 0x10a406e84eb0cfa 0x52e064856108de 0x32414c89bb0a5d 0x118e1d684628a77)) (q (w 0x41c29b80870052 0x12c13480730f62 0x5fc0e082d3028e 0x107c27081dd0812) (w 0x21ea043c42f046e 0x37440581d902ee 0x14ec21780870383 0x1c0a043c5150296))) (q (q (w 0x1ca20a5c70f0b06 0x1c9a28ac74d0b06 0x14ee423857f0b06 0x41a043c0870a29) (w 0x178c08b451582f6 0x105c15d84550c8a 0x55c0b481b309ae 0x1cec3768749050a)) (q (w 0x15b42b7871d0e7e 0x11c03941178192 0x64e0ab819288ab 0x1c7228ac0470a29) (w 0x45e08b856185d2 0x21c08b85bf051d 0x254c2c741178e6a 0x45c237842901ba)))))) (q (q (q (q (q (w 0x1c2208bc4df010e 0x792147c7070b0a 0xb541aa886f017e 0x11bc06e84291016) (w 0x2fe04381170e66 0x45e39980870e7a 0x11b42b1c0dd0819 0x45c23784218842)) (q (w 0x214a05fc087017e 0x45e23787c709c2 0xe140c7851507c1 0x20ec1d183bf0056) (w 0xa3c27583910096 0x10c408b85bf0192 0x1f1c08b80c9051e 0xe160648117051e))) (q (q (w 0xa3c1c285c10f8d 0x255208bc0c9022e 0xa3e08b846f0852 0x45c14784eb12f9) (w 0x185a05fc087017e 0x124208bc29f02f6 0x15bc0d9828509ae 0x25cc3a481c30e3a)) (q (w 0x2fc397839b071e 0x1cbc2d98735010e 0xa3e05f8789017e 0xfa14fc17b00e5) (w 0xe3c4b9842509c2 0x1384212858f0e5e 0x9d41b143858e5e 0xe1414743e1863a)))) (q (q (q (w 0x2fc3c48087017e 0x2fe06b8102810f 0x41a147c4310a5d 0x170c2614385808e) (w 0x52e2b5814a8923 0x17342e7858b091a 0x21c24880c90b86 0xa3c214814a891b)) (q (w 0x170c2e685cf091a 0x21da0a5c0c9010e 0x37416a836d12a2 0xa6420f853b0852) (w 0x21c06485c30296 0x137c3dc846e8297 0x20741cc8876851f 0x10a406e858f05aa))) (q (q (w 0xa6614c841f0a76 0x61c29a855d06f5 0x99c23a8073075e 0xb4c2dc80dd01b2) (w 0x1e241a282d50f56 0x32414782990b1e 0x52c237843108de 0x11c05e436d810e)) (q (w 0x1cc1ee83ad0012 0x97406c853503ca 0x1eac16982050ab6 0xd1421085c905aa) (w 0x26217818b12fe 0x11b40d28395092d 0x25fc0c580090e86 0xa64237836d085e))))) (q (q (q (q (w 0x21c064814b051e 0x61c0ba80728013 0x7744c7820e810f 0x142c02a8232817b) (w 0x326239807280ab 0x19da0a5c3df09b5 0xc2c3884117822e 0x2d449b41a58e42)) (q (w 0x32606485b8840b 0x64a084c1310211 0x9dc46d4131814a 0xac405b8682851f) (w 0x1dc416183630122 0x9dc174863f0cca 0x19ac1b140918356 0x8161f182048533))) (q (q (w 0x2e41b6c0bb0019 0xe6606089ac872b 0xc4c0b482d50122 0x1174174836306d2) (w 0x1ddc3f2409184ee 0x1d442d387710182 0x199433386910f0a 0x24622e82e90122)) (q (w 0x1fbc05280b70325 0x19742d783630ec6 0x234c37f866b0c92 0xc6c15785950e76) (w 0x1d9c3cb87ee875b 0x244390441f85d2 0x812210c3090e76 0x11be39d871108ba)))) (q (q (q (w 0x121a239c77b0b4d 0x64c1b1448d82ae 0xd8c0d881308923 0xd9a098c7ef0ec6) (w 0x6c62ed88d904e2 0x2532058c0b10575 0x187c058427188ba 0x5440af85da8987)) (q (w 0x14be14188d889b7 0x14ee22380b5110d 0x15a42adc45d0e75 0xf6e1ed873a8abb) (w 0x1ca2b5c27706c5 0x23522b7c10d111a 0xd9c1db84890506 0x16b603c816a8b17))) (q (q (w 0xb4c0cec25f0339 0x1d4c3d045b385f6 0xeb439645b58ea2 0x15c42cd84be8b93) (w 0xa7e0b7829e8b37 0x3f6022817b01f9 0x3f607e816f00e5 0x1ef22e5c0b51265)) (q (w 0x844168835b07be 0x3640258293041e 0x1974098836485a3 0x4c6157866b0c92) (w 0x40c08080830279 0x14bc1b4408381ba 0xd6e48784db06ca 0xd6c26182b30141)))))))) (q (q (q (q (q (q (q (w 0x1d603a86768143 0x4c6174831b0261 0x1d22261c1350801 0x139439d87450efa) (w 0xe8a26dc43104ca 0x1154039852f87be 0x10843ec85b30696 0x1cec20b85c908de)) (q (w 0x136c33e839105d2 0x99638e843104ca 0x1c82210c4310fe6 0x105c2378091022e) (w 0xba41d6873b0e5a 0x10c413284df0cfa 0x1cfc39a871d0842 0x35405c81028123))) (q (q (w 0x9963d7836c822f 0x14ba1b6c0dd0106 0x147c12243ad89d2 0x20c05c836c848b) (w 0xb4616883be86db 0x45e08b82650205 0x45c27582d10cf9 0x10c4048836d0722)) (q (w 0xe1a08bc0910096 0x84442683ab005a 0x1b4044808b08ee 0x414275813d081a) (w 0xac1df408981ba 0x13ac41d818f0423 0x10c404483910f8e 0x24402581170122)))) (q (q (q (w 0x45e273829a8113 0x10c404884dd0111 0x2460dc82c28113 0x1d320c7c3cf0a1d) (w 0x1e1449640898112 0xe0c25742658c96 0xb34066897a8537 0xed41f942d18596)) (q (w 0x17844a487cb090a 0x22cc2b5436d82d2 0xed628d838c870f 0xdb21f9c0b50ea9) (w 0x149428f858b02ae 0x15a42b985910b26 0xe0441b41578b4a 0x130425f815709da))) (q (q (w 0x199437c88d7095e 0x1d4c35a86210d5e 0x1944329864b0c9e 0x134c447849b0c9a) (w 0x12ba1b6c321039a 0x1d4435a862f07e2 0x134c447849b0c9a 0x6d60da829a87e3)) (q (w 0xa6e1df802d0741 0x3ee05a80fb06c9 0x1042210c1cd1141 0x4c437f44118712) (w 0x2102098c5950b4a 0x22439444bf87ce 0x43411383b08983 0x19543108520844f))))) (q (q (q (q (w 0x147c2b486ff0df6 0xfbc2ff44db8642 0x1ad4310862f0b36 0x126c32686510ea2) (w 0xab40e6888f09a6 0x166c16443ef8366 0x194431081cd09aa 0x245a26ec64f0df2)) (q (w 0xdb226fc2850642 0x6cc171832107e2 0x13641c781e286db 0x1d24044836d0e8a) (w 0x4c4396806509be 0xc8415683870e42 0x1be40ab413185c6 0x193c33286850d52))) (q (q (w 0xb8c190888f04ca 0xe341d24157882e 0xa0c0b4866f06ce 0x99617182d10baa) (w 0xb4605b83831379 0x33406781c504c9 0xb8c19083410d4a 0x1d4428b4265855a)) (q (w 0x55c16882650c9a 0x4c439d841707c6 0xc841f741318982 0x222c3a2415785c6) (w 0x1cec22b843102ae 0x1e0c2dd415788ba 0x147c26a82c909ba 0x13040ab813084cb)))) (q (q (q (w 0x15d440441318e22 0x4420abc4dd04ca 0xb8c07d41118286 0x4c426081610642) (w 0xf8c1f380d08263 0x99637883408287 0x1ac2098c1310e39 0x4c439a42d18b52)) (q (w 0xbec08883008263 0xc840ab84da8223 0x4c439f415785c6 0x117420b82048263) (w 0xd9e28f823c840b 0x69c13e826d0eb5 0x1d540cf8363016e 0xdb616e863f0cca))) (q (q (w 0x4b447085910f95 0x181c068806900ce 0x162ef80050baa 0x2472033c0a51221) (w 0x73c3f64387816e 0x12fa002c00501a2 0x1fb406841cf814a 0xd8c492827d04da)) (q (w 0xe1c3ba83fa84db 0x1fba13ec0b70706 0xe962ca85af0922 0xe1a1f7c4610919) (w 0xe1e05b83830f76 0x1d5449280a506d9 0x18521b6c63f0cca 0x149c2d280930872)))))) (q (q (q (q (q (w 0x195c3c2834105ea 0x165415683210c96 0x19a4033826c8127 0x19e32385e30d1a) (w 0x1bdc1a080050555 0x64c32d86590c9e 0xd8c05b80a502d2 0x1d8c3f785af124a)) (q (w 0x24c31f86650d52 0x165419082dd055a 0x1d8c05b83a4800b 0x1bfc33586490cba) (w 0x1416888d3019a 0x24e270867c800b 0x1207dc2dd01f5 0x1619082dd055a))) (q (q (w 0x192c0cf80670681 0xc84390836d0372 0x157c449406785ba 0xdfc325884d0556) (w 0x3ac390806706da 0x12c3e382dd0642 0x2fc006406789d6 0x45c0df81bd072a)) (q (w 0x12c2e88067017f 0x10c426083fd0f8e 0xc02033c7110262 0x3f40068223021a) (w 0xe5408181010082 0x132c3a240fd80ca 0x70c1c485190976 0x1e1415582710aba)))) (q (q (q (w 0x1c841b6864b0d22 0x1cb416880c101fa 0x1c4403380050e76 0x130416e832101d6) (w 0x3ea002c1310862 0xc84002806782c2 0x9ac1b140058982 0x178c0e18669041e)) (q (w 0x6e4325819f0556 0xb74190872106da 0x12c27585d1017e 0x19c388873b0f8e) (w 0x105c09880678642 0x10c42608005017f 0x19c39440058e6a 0x10c4098808907fa))) (q (q (w 0x40c08e810480cf 0x2fc168846f0182 0x1ca439d832105ba 0x4c402584310112) (w 0x1639a800500ce 0x17e42ed89870161 0x4ac05a816a80cf 0x192432e8365057a)) (q (w 0x1bfc14482750cd6 0x2262ca80ef0de6 0x2c60de81d70415 0x147c35f87850779) (w 0x3be0a88066817f 0xd8c1b283e100fe 0x1439f40fd85ba 0x45e3d4819e800b))))) (q (q (q (q (w 0x1d3208ec29112dd 0x249408e4005800a 0x274069859e823b 0x167a04ec6490bd6) (w 0x20ac06986470c22 0x181404e868f013e 0xfbc24381b108ba 0x27620e80af02ce)) (q (w 0x27e2c9845b0b49 0x4ae2b985910c31 0x34c098c2b3039d 0x6c63a889668327) (w 0x17da0dec38107f5 0x201440c8461003e 0x183417285a51022 0xacc3c287510ea6))) (q (q (w 0x15d42bd82ad0562 0x12f433286670cd2 0x107405782eb133a 0x111c0c941bf82ce) (w 0x20ba0c9c605040a 0x3ca0e7c68f0c92 0xe5c0cd420591c6 0x77427089630126)) (q (w 0x1c340df873e8127 0x1c32136c0050417 0x18843074291800a 0x70c28f859f0e46) (w 0x21a44b442d18182 0x19a40d187510c1a 0x26043d980ab0cce 0x68e0b382eb050a)))) (q (q (q (w 0xb5416982d10e89 0x1ca40d1871d0126 0x2bc29e8005083a 0xc8419283230522) (w 0x24e39f826d0626 0x24c396831b0415 0x1a1c4084093800a 0x1b3c019838301f2)) (q (w 0x1b82019c0af0af6 0x127406981a387ce 0x11143e582711292 0x7ec269809d08fa) (w 0x167c06082db0386 0x1a4430886af0bce 0xafc31f86470c8a 0x178420e80af05d6))) (q (q (w 0x181401982bf0f2e 0x59c20e80af11b2 0x1ca419183250626 0x1cb403a82eb0642) (w 0xc8439481670436 0x252436540758366 0x2741c083eb0f96 0x178c35786690266)) (q (w 0x7dc0fc863f0c8e 0x17840198641057a 0x107403a828311b2 0x1c8419183250642) (w 0xbac0578167051e 0xd6c0c9859e8067 0x111c2da86670c16 0x107405780330e22))))))) (q (q (q (q (q (q (w 0xce192832105d6 0x9ac03987370019 0xda444a80e10342 0x1d4433483db100a) (w 0x1824305860d0d22 0x19ec16a80c10b3e 0xcc38e84e710fe 0x6fc18983210e52)) (q (w 0x59c3a4821b0e5a 0x24c14882eb083a 0x73c47b40338e7e 0x1cd203ac78d066a) (w 0x442f840338066 0x24e49d86768023 0xca04ec77b0fc9 0x233a019c59906ba))) (q (q (w 0x3fa069c49b09a6 0x1152070c1af0a12 0x5dc080810701b2 0x215433b40ff885a) (w 0x6fe21781c08327 0x834015825901fd 0x20ec14d83bf0a8e 0xe4421784eb0096)) (q (w 0x1c5401981bf837e 0x23423141c18ac2 0x83c4db80230336 0x12c457810712ae) (w 0x1024270817f0f72 0x8e0ee842f046e 0xcc2cc835d0382 0x24e20cdc5610e2a)))) (q (q (q (w 0xb7439441c184fe 0x26541fc419b8336 0xa4c1798072839f 0x1bbc45141f789d2) (w 0x18fc2f186bf0cd2 0x26c0fcc1b30586 0x1c8c421895a8417 0x3fc1a582d30386)) (q (w 0x147c20f872d0416 0x1d243a281b3050a 0x1c740cd80330e1a 0xabc18d808881ff) (w 0x66c05781f88113 0x1c743a2874901fe 0x1d140ab872881ff 0x3fe07f871d0e92))) (q (q (w 0x55e2278451044d 0xbbc45887951009 0x80407841f98c92 0xd4334860d0c5a) (w 0xec2078c16305de 0x55c0914201928a 0xc240c94123821a 0x64e33581f882af)) (q (w 0x41c05080bb0e21 0x18b401d87510cd2 0x5dc00680730c56 0x77c06c80d512b6) (w 0xb4c16a81c303c2 0xa1418983210e52 0x5fc38840a1885e 0xc404d80b5020e))))) (q (q (q (q (w 0xa140d9883f0586 0x18b43338751085e 0x66c050899b0cd2 0x1c7407f870d0066) (w 0x1b3c36240a18e92 0x23a42c983e503a6 0x179c313821f12b6 0x191435e88d90bf2)) (q (w 0x20140c980f10c7e 0xc4c05782850336 0x135c19283230642 0xc8439484b50366) (w 0x28438e80ff0e92 0x266c3cb88048177 0x3fe0a988fc81e3 0x2ec0cd81b301e1))) (q (q (w 0x28638e87490142 0x28405dc8350065 0x3c613582988143 0xd94144827501dd) (w 0x3be335864906c6 0x1e341c0844b07f1 0xd94144827502a2 0xaf42f1866906c6)) (q (w 0x15d42b985910b26 0x3bc34786ff0592 0x48c0064151816a 0x5fc18481070082) (w 0x14e2091c065072a 0x6a4367896901fe 0x3fe40288b10376 0x1cea0a9c2ad1161)))) (q (q (q (w 0x208c21580c112ea 0x195431082cd104a 0xab416486ff0df6 0x19343a9812a8327) (w 0x106406588250a82 0xb32095c2ad015e 0x74e32580bf0822 0x15341c082890fe1)) (q (w 0xfe20efc4ab0a9e 0x141c25485d3089a 0x1b4c15f81df01fa 0x18fc33286850d66) (w 0x4ac3b0873b03a6 0x66c019847b08ae 0x126c268851f015e 0x164c2c88573055a))) (q (q (w 0x19343a9861883a7 0x106406588250a82 0x147444e873b07c6 0x11ec2d185a50a32) (w 0xab4057819b0066 0x2094132873a83bf 0x66c0ef86ff0caa 0x77e15680a109c2)) (q (w 0x54419081bf0e51 0x1cb439081230e22 0x1c34044842f048a 0x66c019847b096a) (w 0x4a403940898142 0x8240b5804503b6 0x9ac144814d020e 0x3f41b2809b0342)))))) (q (q (q (w 0x1d540cf87fb07c2 0x116190863f0cca 0x12c08287e102ed 0xaac06081c3098e) (w 0x1384217864b0d62 0x8c39480450642 0x1c343a2842f09c2 0x11ec2cc835d0112)) (q (w 0x8e050819b0066 0x1b24335864901fd 0xc9416981c31146 0x1160cd83130646) (w 0x201445184eb12e1 0x1bfc37d86490c42 0x102c20c873a8113 0x2fc34683890c32))) (q (q (w 0x115c458863f0c8e 0x15a42ba85730b22 0x2fe057851f0592 0x2fc37f80f10111) (w 0x66c23d804502a2 0x284019842b09a2 0x25dc41140458046 0x1cec32a86210d62)) (w 0x15a42c686ff0df6 0xc84156819303a6 0x147c21580450e52 0x116011819b0066)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1144037463540572278),(4,119),(8,22971287808256118655918089),(16,128450877253388956818538501),(17,572022031445925912),(19,1085491218543345816),(25,123153826103361),(27,1697235575965313212420),(31,77682339392357426699886784),(33,11342643257),(34,572022031446237249),(38,17114661089),(39,90673421170501635002310673),(42,90673605782061409068417053),(44,386576056485756745253679241136164585996292),(50,102815948365981),(51,11363446576274997485584),(53,222654191878160),(58,9683530053251382688682284949129538414824623603728),(62,13577312604388730216457),(65,972895729294188692),(67,106114550341785),(72,169328549142548),(73,584364524956127916391413399709),(76,12953395296),(78,1544804497485185075),(79,14093884494344469831742),(80,92367500525633),(85,3246919717339086921733),(88,70126220726139199461548168),(93,132499674939457),(94,70126220802705890684903560),(100,9445881501854521999504),(105,1603340847884378153),(111,11342184512),(112,38387564205356123972542505),(113,127008694321367),(114,1787942247279435780),(115,8560081978854747472005),(116,534854781217937638013594124424),(119,15975389310328653676573),(123,693275741697817797491660365832),(125,292768064330792989),(132,52174673558427725714604732584797896727),(136,8043627195683057139858),(138,15636602905),(139,3837364157482826915876),(141,296760788041313190439944448717391366594693),(142,6490633545776634918178733798383661),(149,21103989407179991378845179707249844249),(150,12986944727638819987479),(152,50583440916499),(153,468422744321892377),(155,1603340298195673129),(158,100616119697552),(161,1252046328155013143),(163,12282282143),(165,9445881516150924640401),(169,169328549224473),(171,66497819985342022083092628),(182,29016581061176261829951504),(185,693273020692386448246155976724),(193,5192928280498898865054328204812471),(199,972895180410650705),(204,124825206662251983023669283),(205,69826907742265),(206,126455314186407),(207,169329153204260),(209,15237560108916391952403),(210,106115556016156),(214,732891937394506636878170759173),(216,15384998937021754146836),(218,1603338648525545477),(222,1531274456747057172),(224,13577312605488242237485),(229,1153027620029669533),(231,107606942218118059579179028),(232,108203030288100962167349295),(234,1044930232648343685),(239,4685551092090105793311720889311257),(241,8560329690579020873890),(245,421996660355358394052522362193109764456468),(247,217710886494298),(251,1085463179050647710),(256,8633995065286276374685),(258,693303852728149327362685870100),(264,8560262136585616793736),(271,14500744185532438495268),(276,128654404575399),(282,562166743172481012388667231381406129405982),(284,35665710034615109809389600),(285,71636086715060426458071173),(286,508967237944999981),(287,11437373172956122243097),(288,508963386500202541),(289,15973269606),(292,693275741660924309344107044884),(295,108203214755541699262816303),(301,486445388363350057),(304,169328482033705),(312,103367843581523604913446982),(316,732891937394493123879929782280),(318,414379547988213765),(325,97318390276254),(326,11068532868722635128873),(333,1044953874094661768),(335,95668317429913),(336,1044941227764777105),(340,8855234388183685071007),(356,14093884496544566927422),(371,1396172513494884393),(379,4353679320268096610326),(380,62870636635070970534658181),(395,11806208973589243617321),(403,6267482471272442496316973145858068),(404,93696104717478324525588505),(406,14093884494345543311407),(407,16108069036),(410,19345137664825822487494672),(414,10920940896236622626824),(435,572019281995628589),(441,3984960620922673635364),(450,972865490711117969),(451,396361850943848453),(457,1148550412170936464),(458,89070979195029),(460,15237690713305317572695),(461,105565331456057),(468,487303957835891515062943690270000734814212),(470,8892303529910509641864),(473,71333560125763489614766213),(474,459406196936425476),(475,12986944728738331992096),(476,1531272257321148436),(479,1044953874094424196),(483,15906414724),(485,8154384221869138354346),(486,4353724367810517450772),(496,11806425149669892349999),(505,169328549224477),(513,108203546859990918711664681),(516,127005875314844),(521,127008492937366),(528,108203214782563847118446633),(541,1144036915731415198),(548,34154552733071926370762777),(562,1058450378654703789),(563,14462814860124271362078),(569,14130737436900499054614),(574,459406197741830160),(575,963859941059395735),(583,127008090284182),(585,531472588946726937),(592,3800475185030400983044),(604,1908838),(609,846786653651262990050518360095),(631,132506252443808),(635,1044943970637488137),(647,972895181216448648),(648,1071974373085733030),(649,169329153237017),(650,972863841443676305),(651,20669980713),(659,14093884494344469569567),(662,11437553315291949621270),(669,1531277205526208541),(671,11274756121),(675,96768365985945),(676,855787295844196525),(682,132506655138008),(683,11806425167262682382353),(684,229255758536749),(685,117656267792479),(689,999917878961954969),(692,1720444884026638398),(695,3813556047655863219273580453986451),(702,15938536383717355175986),(710,28412966773666577981521945),(715,14757962780147769360442),(719,1261061226339966998),(723,12618104422856315822102),(724,770037092184147794407211909142),(726,29015916919841163728584713),(730,1878051628054413332),(739,140203907358895),(741,35666890770368609630339101),(747,27202085455049552476389380),(748,218255339962372),(749,217706389553168),(750,220459195646028),(752,224853215133712),(753,3449141),(754,213858098855952),(755,3481897),(756,3514653),(757,3547417),(758,1697280615260121800708),(759,3252489),(760,22971287808256118655918084),(761,3219725),(762,9924807708507631837218),(763,25993897523213369436422148),(764,215507366297616),(765,130568490019389275818967082),(766,220455168622608),(767,15385134061506068627506),(768,855787295844065437),(769,169328750559257),(770,3252503),(774,3449113),(776,3514649),(777,106389051208817216625811481),(780,841831266790481127105383071764),(781,14093884496544365551703),(782,12281438247),(784,3481959),(785,3481969),(786,14462706750640181534754),(791,169328482000916),(792,3547433),(793,3219755),(797,3481901),(798,3547437),(800,436884901338488840),(801,3911115109376611991556),(804,3547445),(805,3383607),(807,3449143),(810,3547447),(811,3383611),(816,34897455101275552323147618288940118525485949304873),(817,1540282755446136857),(821,3547457),(822,216061149134924),(824,179777265418316),(826,131403519107230),(827,842273747243344016),(828,217710416576588),(836,3449173),(838,3514709),(840,3383639),(842,3449175),(844,3514711),(846,6896299072636995834853215824977924),(847,12987016787982040105037),(848,508963386097508372),(850,11437512784544570728486),(855,3514721),(858,3416421),(859,3449189),(860,3481957),(863,3383655),(865,13245334264205453803579),(870,1148521271623344298),(871,26642636804),(872,9445881489759759892637),(876,106115153477655),(877,2548021),(880,15237560108916392214578),(882,855786745148711044),(883,7121298999746791547040),(884,106114751766686),(885,7121285486199130292377),(890,1153061708312830135),(898,1153061707440677054),(905,100066832883737),(909,17181638768),(913,13208400243661858463782),(919,14362787959),(920,65289927250954462520598674),(928,141300197212256),(935,11806425149670295011373),(936,3416373),(937,3416405),(938,169328549224468),(939,195720653889581),(940,855787295844049043),(942,111225344855152482161369129),(944,14563410006),(948,314473646274691918979631038534),(949,126456052408487),(950,169328549183533),(951,855787295844180131),(953,1387141124581597225),(956,12581116359116990382112),(958,6752080350259691921495),(959,574474000999981869804061917239),(960,106390158035981836896362528),(962,3383679),(966,3911115109377417396240),(967,115457101795695840444506167),(968,2548009),(969,89767095790219430734381078),(972,13134590746619298521124),(973,8560081978304991658116),(974,3023205),(975,9445602263833748250781),(977,12819243169),(978,869295345141883030),(979,106115691405456),(980,1391669466039353380),(982,1950089428332740628),(983,100616656674966),(985,2398328957552069705748),(986,96718234970215894076465177),(987,187470088273940),(988,17181769881),(990,855784545856987280),(991,106115422937238),(992,1044931881915932808),(993,140200686117008),(994,6085460710890110692861538700902412),(995,17181253785),(996,140200283398294),(997,224307486400605),(998,17248010336),(999,1153061707440644286),(1000,238047623151636),(1002,4685981958661636489261),(1003,8560149534498828394632),(1005,6287839149721668752245907385352196),(1006,9445602263833748283549),(1007,2398324453952442335252),(1011,11585127269531094761514),(1013,111225344855152483302244369),(1015,169328750559268),(1018,9445881516150924640430),(1019,132504104607902),(1020,1044928033423917201),(1022,1040437629076840592),(1023,1148524020469473449),(1024,38083487868852574695440400),(1025,869297544702009501),(1027,89464310932993562019962916),(1030,93696104717478324525719593),(1031,9445818463005818880169),(1032,1531272257321074713),(1033,118210252169369),(1035,107606942200094863365799956),(1037,93393098625424360997068820),(1040,127006345191593),(1041,1612358493171146822),(1042,93694961032856553415655449),(1043,466969),(1044,89466672332408328712167432),(1046,1387144421774139412),(1047,1387139475246972948),(1048,6937351636593147726148268479406105),(1049,16624427273292065200537604),(1052,70126220906306276112539801),(1053,108864805871769),(1054,11437512781245968597014),(1055,10920981429183494561800),(1058,123709958054038),(1063,1044931881915957401),(1064,1787953793560887300),(1067,140203907670182),(1068,169328750395412),(1069,1044931881915957393),(1072,71284232806784039183714656296160665620),(1075,12618104419557713690646),(1076,693275741697817789794676277265),(1078,7969961814378463568008),(1079,140200551833744),(1080,6937351684653888907418214047563801),(1081,106114751733918),(1083,106115691372688),(1084,1044956624082018502),(1086,995415928669397190),(1087,102816619552937),(1089,104465886994601),(1090,17248559230),(1092,257508454977724304683071471636),(1096,1040453574210543766),(1099,118210252169363),(1100,13135468948547038543908),(1103,53332152868889),(1104,13208400242012188368934),(1106,9408924951217222058144),(1108,1777750),(1109,767561209928672056132652630020),(1110,1144045712898310318),(1112,169328549183513),(1114,1603340847951454243),(1116,841892318171624014777869025305),(1117,46524764840704485379734106967715774468),(1118,38387305919409498479771664),(1119,9372026982013452738758),(1120,14093884491596093177915),(1121,14093884482798926389303),(1122,1531277205123080217),(1124,19608019702233996458672799008914849812),(1128,4169428062209994760233),(1131,195720318345257),(1134,463909248217456660),(1135,540388007014710686552275117742668730499076),(1136,970660447901533819813868453904),(1137,12752183319),(1138,108207679151342560238952546),(1139,531458844581371926),(1141,9445602263833748283552),(1142,693275741697817784297118154772),(1143,1153052359444062334),(1146,13577375657532494512176),(1147,1531277205727543316),(1148,1603343596932366372),(1149,85222352920708),(1151,14093884496544566927454),(1154,140200686051478),(1155,436896996369252381),(1156,115457101795695841518247991),(1157,15385052980216275828741),(1158,1071984270166646947),(1161,968380035039084688),(1163,292768064330924073),(1164,1531274456679522324),(1168,292768064599228441),(1169,11806353092076257083423),(1171,65893578467996486855745682),(1172,693275741697817783197606526996),(1173,11400637341584805478450),(1175,229251932897305),(1176,436896996302069785),(1179,29319919509902466429984788),(1180,13577312605488242098221),(1182,3578961115065113509917),(1183,25993897577256564964868112),(1184,17181843609),(1187,14093884494345342271579),(1188,4686026979260921790480),(1189,7748194939520871458821082179813392),(1191,89464347826477860947042312),(1195,77682044239927205229420713),(1196,38387564236874176417480720),(1197,10920981429183494561830),(1198,17181843672),(1199,9445881502955711479991),(1202,106115422937254),(1205,12282282007),(1206,11806353092075854307345),(1213,16624242828372074685399044),(1217,1153061708514517151),(1218,106114550341789),(1220,972864940955304072),(1221,7969817686545936883848),(1222,855784545655709849),(1224,886403455877045606638934573094),(1225,14093884496544902397999),(1227,107606942218118059310743572),(1229,1441214007528112169),(1230,1441187619047473177),(1231,9445881489758954569872),(1233,1612358493171146790),(1234,1603343596999467044),(1235,115457101795695840645857311),(1237,77378373754333265394999453),(1240,12215058489),(1242,17247895616),(1245,127008022913193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2267079,get4 s2267079 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2267079 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c8413583090125 0x178c334874f06c6 0x13e427d81a1105a 0x1cc29b83590ff2) (w 0x51c263831304d2 0xd7420481dd05a6 0x4ac2c6408989c2 0x163a049c2ad0642)) (q (w 0x10ac049873b007e 0x224394832103be 0x1143a280af09c2 0x11ec2cc835d0046) (w 0x8e050819b0066 0x1d22019c3ed0ea9 0xda2011c0bb0046 0xaf201fc28902be))) (q (q (w 0xfe2022c0a50566 0x2435240898aee 0x28602483ac8127 0xbda052c00911cd) (w 0x241e640bb8012 0x3c62bf8402817f 0x124a07ec1b306e5 0x109c41c40ff8b12)) (q (w 0x4ae2c082708247 0x1f520a8c4d30841 0xc242b7415f89a2 0x5de20b85ca82d7) (w 0x8e2008c0770021 0x134c07040778012 0x46e036811a81c3 0xea20c9c00911bd)))) (q (q (q (w 0x138c091419b8ada 0x4ae20b812a8247 0x5420dfc4170a75 0x240bb41518b0e) (w 0x1de16e807682ef 0x46a070c27b01c1 0xf8c0cd411b8756 0xe0428381ce8337)) (q (w 0x20e2148082839f 0x74e39d80dd0e19 0x2092011c0090045 0x6cc3f741df856a) (w 0x209404e883083c3 0x6cc416409d8b52 0x106c22e809c83f3 0x106c3c0409d8196))) (q (q (w 0x83605a82c28417 0x6de05b81b70585 0x86e15c82170fcd 0x1f3a113c4570cc5) (w 0x115c2d342378b82 0x8a627d82288473 0x8c4117801900ad 0x16dc23883928033)) (q (w 0x198a118c5c50b72 0x2322122c63f0d22 0x13ba12cc12f026a 0x3043e4426588a2) (w 0x9c21580a084d3 0x13ac02640278722 0x2860978172809b 0xbe209cc13904b1))))) (q (q (q (q (w 0x18414583b30786 0x1a4447185a680c3 0x15cc2bb823482e7 0x12242f6801707ee) (w 0x1a8c47b80f908d2 0x401c40178bfa 0x17bc07c8017043a 0x5e03586350bb6)) (q (w 0xe639d82370e7d 0x1ae38884510e7d 0x135c10ec1af03f5 0x13ec1318534846b) (w 0x96618a8728846f 0xf5a131c3d30915 0xa1400b426d8a7a 0xedc13687490892))) (q (q (w 0x19fc35384690912 0xda403d85e50bc2 0xe40b388f70c82 0xc5401180af0626) (w 0x18fc156831f063a 0x191c357868d0c22 0xbac0a985e30cd2 0x227c3e68870802f)) (q (w 0x18fc348864b055a 0x8c00b826d82a6 0x9b401c841d05d6 0x5e17583130046) (w 0x9c620e84190071 0xa0e2df895f12b9 0x2bc17583130409 0x464030428f8e52)))) (q (q (q (w 0xbec17e82010476 0x4a41bf803d0766 0xc2437284650cee 0x1c8440088110e3a) (w 0x155c2bd826b050a 0x19a445883690f6a 0x182c30687510ea6 0xc4c01182f1051e)) (q (w 0xf60b3872905d6 0x144c32386110409 0x18605782eb0626 0x22c407982b10bed) (w 0x19a43a8860d008a 0x93405583690cce 0x1a605782eb00d2 0x1c4430584470b69))) (q (q (w 0x1cb4034803d051e 0xbac141874900c2 0x5c3948271015e 0xc4c01c81670e76) (w 0x1a6212871a807b 0x115c08cc8e31191 0x242df81298b72 0x1f34094420585d6)) (q (w 0xf41f182eb0012 0x5c39480af0046 0x24ba094c31304e2 0x197c33380ab0d9e) (w 0x200419b85570512 0x17ea11dc2eb0046 0x15e415886430d3a 0x22c447b83b90aea)))))) (q (q (q (q (q (w 0x19ac3a88753008a 0x1ecc05583690cce 0x8ec12b824d04a2 0x8143a480610252) (w 0xf8c09c80170e52 0xf418982710012 0xec2030c0af05d6 0x18fa055c52904ca)) (q (w 0x9c4004851302e6 0x115c01e80170e52 0x1840b387cd0b72 0x1c72094c0230626) (w 0x59c39f804d03f2 0x256a0b9c0af00c2 0x94c0b986450bce 0x4e40b181291002))) (q (q (w 0x1c74138800907c6 0x16dc0558749009a 0xd7c0ad87110e0a 0x1f3418982eb029a) (w 0x1840b3873f0046 0x5e0578017007a 0x1d3201ec2690b3d 0x175a00bc023002e)) (q (w 0xe7a030c4b10706 0x107424340ab8092 0x5c490872c8253 0x2fe06080be8273) (w 0x26720b1c4450379 0x21bc118417382ce 0x8c61ef880e837b 0x1a629e85bf00d1)))) (q (q (q (w 0x1ca405280c11089 0x17040c140a588da 0x11ec1fe87610072 0x11b405280e308da) (w 0x1cfa01cc069002e 0xf439f406982e6 0x144c394872d007b 0x19a43a8860d02a6)) (q (w 0x5c01c80690cce 0x29621585548073 0x38e39480ff0e75 0x3ac0de80a5004d) (w 0x8141a78138804f 0x1064013873f02ce 0x38c057873b07c6 0x169a013c0170072))) (q (q (w 0xd84076815b0c32 0x1ae4334820311f2 0x178c348868d0bce 0x7e431f86470c8a) (w 0x1c7414284d70366 0x2bc004847b009a 0xf8c0138749002e 0x9e01c873b0832)) (q (w 0x59c306803d0271 0x9c034873f0cd2 0xbac01c801701c6 0x5c011874c802f) (w 0x9e28c8150802f 0x67a01cc60100e5 0x6cc101403d8372 0x6240438004809b))))) (q (q (q (q (w 0x1d340118734800b 0x2961a7833900d3 0x2522071c0e90205 0x3a62d08569049a) (w 0x1e144d1861d0591 0x9ec11a40ed8d7e 0xffc067847c81ff 0x15e43cc41398802)) (q (w 0x1c3a0adc2c10d6e 0x9220b3c023002e 0x5841b441738152 0x6f6157876c8307) (w 0x16b20fcc33b0a91 0xf7c2b2412f825e 0xa1c139878c840b 0x8ee3d482c0846b))) (q (q (w 0x1f22105c6ad0415 0x1654484424981ba 0x8cc1dd84b284a3 0x126c11d42658a1a) (w 0xb2c09a80d084d3 0x17344a040d1859e 0xdd40c387a684e3 0x35c207428386fa)) (q (w 0xabc2ca86e0851f 0x1e42f642918012 0x28412981eb002a 0xb3c15f80f501e6) (w 0x192c32485eb047e 0xab400486850d1e 0xed200ac0cb015e 0x8fe20083ff018a)))) (q (q (q (w 0xa4e218804b1311 0x82a14cc5c30b71 0x111c309420b8d12 0xa5614a83748557) (w 0x53e063814f01e5 0x23a15ac5950f1d 0x9ec0d64025804a 0x15944568230811f)) (q (w 0x6b61ef806f09d2 0x1e9a064c7c30191 0xaf61bb837d054e 0x6044c287a70529) (w 0xe214ac307057a 0xe618587a703f2 0xdf41bb829d0f4d 0xaf6213886c853b))) (q (q (w 0xb264ac80e90a9d 0xce4182819d05f5 0x1e94043419d92ca 0xb2e02580dd057a) (w 0x63e1bf8031031d 0x1d12168c4b50721 0x13143a242db8a56 0xbae264874485cb)) (q (w 0x1d12177c4c70e89 0x12d40f342f3899a 0xbde25a853483cf 0x1daa0f2c4b503c9) (w 0x138c3a242f9896a 0x7760ee87448637 0x1d12190c5310e89 0xe3c3a243238a66))))))) (q (q (q (q (q (q (w 0x75e0eb8744864b 0x1d120edc1db0e89 0x215c3a24337891e 0xcee48687448673) (w 0x1d121a0c7fd0e89 0x260c3a241e383c6 0xd6e45f874486b3 0x1d121afc7f50e89)) (q (w 0x10243a243638efe 0xdb64ab874486cb 0x1d121b9c4130e89 0x22443a2438f9376) (w 0x2f605e87448723 0x1d12091c1230e89 0x2c43a2414b8296 0xe4e41087448163))) (q (q (w 0x6b211bc4b5046d 0x12d40ce41ad896a 0xe5e398840e833b 0x2ae27483df0155) (w 0xcba1cfc0a71251 0x194088432f8456 0x1ba2088c00b044a 0x5d614e828302ea)) (q (w 0x93c19e80350bc1 0xe2c35f85e70ce6 0x32c063863f0c8a 0x2ec41788dd1112) (w 0xb7c1568009015e 0xda05dc1cd0936 0x201c19e824d00f6 0x2416782e7026a)))) (q (q (q (w 0xde0e682df055a 0x21ca03dc5590d81 0x872063c36b131a 0xe0c01b413584f6) (w 0x93e3d382fc843b 0x3e407a81591065 0xa0e192828e82b3 0x2f618d804b0179)) (q (w 0xd7a147c1870681 0xc140fc429d8fee 0x3262e380c883f3 0xc940f1800b072d) (w 0x134c10e81168017 0x18fc32581b30936 0x45e28b86450bce 0x269a0bac30502e9))) (q (q (w 0xc9443e421d8142 0x1cb40f0871c859f 0x72e0e5872c85cf 0x1ee21afc42b0e7d) (w 0x2a1cbc5c30972 0xbaa005c4b9084a 0x61439f43a5864a 0xea62e7873e830b)) (q (w 0x1cfa1d5c42f0e7d 0xf6439f417f82fe 0xece236873e875b 0x1cfa1dbc46b0e7d) (w 0xf7439f43bb88e2 0xf0e211873e877b 0x1cfa0c5c18b0e7d 0x5e439f43cd889e))))) (q (q (q (q (w 0x6360c6873e82f3 0x1cfa0c4c1890e7d 0x125439f43d78932 0xf6e24b873e87b3) (w 0x11da1eec47b08e9 0x11ec22943ed88f6 0x16037800487df 0xad2037c2e102a5)) (q (w 0x160c12841538b06 0xa0e213828284a3 0x5204ec5890139 0x162409c401585c2) (w 0x9b6170826c8273 0xb5a05dc4d30175 0x3e4060807f1052 0x18c42f5803501ea))) (q (q (w 0xad61de839c80ff 0xb52038c0710551 0x1e40b642a990ee 0xb5e0aa878c82db) (w 0xe7602388771025 0xfc606e818b020a 0x8120f2c47f03c9 0xc2c3ee420589ca)) (q (w 0x243c9833c8617 0x634039433d855a 0xc64491417982f2 0xc661af858e831b) (w 0xa940d6440389d6 0xa963d382fa835b 0x102637a88e512c9 0xaf406e80050279)))) (q (q (q (w 0x21dc4418912800b 0x103e004883c827b 0x2cc1c180890369 0x2ce0ee89648113) (w 0x3d2208c3ab0b1d 0x12120b6c0f302da 0x12dc30d40818102 0x11742bb83ff0ae2)) (q (w 0x121a209c7850d22 0xf8c09c40818102 0x19c41c640818102 0x1674370841309e2) (w 0x19bc2c8866c8273 0x1e1409c838d0c36 0xfa406684008273 0x70c060840e819b))) (q (q (w 0xe461d2839107d3 0xf6a0ebc1d70749 0x81a0c4c189077a 0x21ca063c0c70096) (w 0x21c02585471316 0x1f1c21880c703b2 0x10c4168829a818f 0x2f402582cb09d6)) (q (w 0xabc35040bd818e 0x81e1a1898c818f 0x772073c04101cd 0x16c43e3429b85a2) (w 0x12c2138005081a 0x1cec00480dd112e 0x204c3d185468597 0x10415e80830052)))))) (q (q (q (q (q (w 0x3743d782cb001a 0xb40fb40418e76 0x19b423340838156 0x26943ce81c083ef) (w 0x25ac43341c18a12 0xac08342bd8712 0xb2e1d783dc8057 0x10060df80b50f6d)) (q (w 0xd0c43b887310b5 0x7e00f84a0881b 0x163a209c3af05ed 0xc6c0eb441f8972) (w 0x70c45081dc83af 0x77418d840c8843 0x62421d83d6881b 0xd141a18877011a))) (q (q (w 0xeac1f8837706fa 0xadc0d141898316 0x4c00e81fe8347 0xf8418f80668027) (w 0x192433580ef007e 0xfe0b48262803b 0xf72033c31f0599 0x41a0a2c43d028a)) (q (w 0x190a0b4c3ab0316 0x6e425941ff91ee 0xade14087ea84c7 0x251a166c4350911) (w 0xb34245434388b6 0xf86182872c859b 0x66a048c0a70121 0x1b42211c49b0702)))) (q (q (q (w 0x2572213c5c30ffe 0xebc1f644298b9a 0xe84045802a875f 0x1c82015c3a3077e) (w 0xd6414e408b860a 0xf7214ec5bf0b8e 0x52448243058826 0xbdc0a482ca86b3)) (q (w 0x128c0e389908597 0x15cc09c83fe838f 0x186c1a185690aea 0x4e622e87850d22) (w 0x2414002804710ed 0x130a06ec0dd05aa 0x1ac1d842f788be 0x79e3e081e680d7))) (q (q (w 0x188c37c84a70591 0xee445c88f702ca 0x1a5c34a82bf07ee 0x5440d83331192) (w 0x2740658663055a 0x11741f18581083a 0xabc483409d815e 0xe8620683928593)) (q (w 0xf8c05787d10af9 0x1d342ca81b90936 0xee61578585068a 0x168437f86490c05) (w 0x209c28f859508ba 0xea42e189b50e9a 0x1c341ae83b91356 0x1614401872d017a))))) (q (q (q (q (w 0xee608981a50742 0xa8c3a480af018d 0x2f438681a50772 0xe84401872d0226) (w 0xafc47b801e8773 0xabc05788110bfe 0x1a7c1f180c50ea6 0x192434c86af0b4e)) (q (w 0x1bfc37b86fd0086 0x106c2ca845d11fe 0x109c1d489b50e9a 0xe842c283b90f3e) (w 0x1c341ae88030e5a 0x1de40df401f817a 0x1d34062c45d088e 0xea42e1841b02ba))) (q (q (w 0x1d3435f84088773 0x6fc3be872d0d0a 0x134402184030592 0xd942c283b90936) (w 0x7c38880bd0e1a 0x115c06088c88773 0x229414c8905029a 0x57408c4299868a)) (q (w 0xa640d6840310ee 0x10c2c7841507c6 0xee44da87490546 0x161438880a706ba) (w 0x2f4386801f06ca 0x46422e835e8233 0x10541f182990e9a 0x1d242c782a30086)))) (q (q (q (w 0xd7405383b9136a 0x161438880bd0e1a 0x7e275801f06ca 0x7c394826d0e99) (w 0x1c4208cc7c70e1a 0x19540b9852d0396 0x11742d3869b0bd6 0x10c20a80cb0232)) (q (w 0x13ac3e3858f0e1a 0xff400f872f0e52 0xcdc1f482ea803f 0x46621283250972) (w 0x7340e183390e91 0x3341da417389ae 0x1c32066c5830256 0x1a426785cd0f72))) (q (q (w 0x135c3a541ad82e6 0x1ee20e5c1ad02e6 0x8c26b870b136a 0x6b60d684cf0396) (w 0x3ac0b981670e69 0x133c2c74173835a 0x141402d41cb86be 0x17cc1c184b10042)) (q (w 0x1e342fc897b093a 0x3dc434815d0186 0x23dc07c80f502c6 0x6b40fa81c9083a) (w 0x1ae4323868d0c22 0x7cc0f6882f0c8a 0x6b405781cb0043 0x8405781ac80b7)))))))) (q (q (q (q (q (q (q (w 0x860b9805b0752 0x10a202dc3cd00d5 0x21dc1ba406b86be 0x3de284875c81eb) (w 0x24e20b9c0b71215 0x21c1bd41ad84f6 0x18bc00980368397 0x1b2432486550c62)) (q (w 0x4e0e681510366 0x2560828095020d 0x54612a82570125 0x268a0e6c2230e41) (w 0x1ec4d141ed8d86 0xd601a827880f7 0xc420f9c22b0619 0xc2439041f58456))) (q (q (w 0x95e115830e8447 0x1c82123c2470e41 0x894390426d852e 0x18e0318720844b) (w 0x1c8202ec05d0e41 0x8ac3cd405f80be 0xa5e232872084f3 0x1c8214cc6eb0e41)) (q (w 0x1ba439042eb8796 0xc3637387208613 0x1c82187c8eb0e41 0x46c39041d583aa) (w 0xc463b787208237 0x1c82032c0650e41 0x5ac390415782ae 0x8a6115822882d7)))) (q (q (q (w 0x1c820fcc1f90e41 0xe4390419d833a 0x2c605887208073 0x1c82145c28b0e41) (w 0x5d439041118222 0x1c6115807082eb 0x1c82115c6770e41 0xf84390430b8616)) (q (w 0x39e07387208673 0x2b61c180ad102d 0xf7c0a580270ac9 0x108a013c5bf09ca) (w 0x82c48c414b8706 0x186c12887248417 0xf9c05183f486cb 0x2ac04183c68147))) (q (q (w 0x792036c06d0462 0xa741ac82d30b8e 0x10a416a85b912be 0x10a2041c3451282) (w 0x6cc05d40ab884a 0x7960f3820e8177 0xd243e187f70409 0x4a0f3c5bf0b6e)) (q (w 0x1ca2102c4d30176 0x235c35986bf004e 0x267c1ef856709fe 0x20c27281e705b6) (w 0x9e2e385bf03d2 0x267c168806d0e39 0xb6c2e385bf0156 0x1c02013c02703ce))))) (q (q (q (q (w 0x812036c717113e 0x9c4394806d05be 0x16e41dd814905aa 0x1fdc15187c30192) (w 0x146416d8027054e 0x4a013c5bf03ce 0x5c386401389a6 0x9c041c73500db)) (q (w 0x1a2013c5bf1282 0x1a601389410b9a 0x19a064c0270e99 0x1e42fc4067819e) (w 0xd8401081c9009a 0x18fc32582e30126 0x178c33486450bce 0x9c0b340218a2e))) (q (q (w 0x127c11f402780d2 0xe1c2be86910936 0xabc2ca863f0c92 0xa54185872d0ee6) (w 0xbb401387350b9a 0x1b64464407987c6 0x1e4388815d0592 0x24c41f180af0e52)) (q (w 0xbb439d841b08ba 0x32401387350012 0x1c3401387350156 0x2ac39d406980d2) (w 0x1cd42e6871d003e 0x1cd200fc069004e 0x7e00f802700d6 0xcd2013c24500dd)))) (q (q (q (w 0x1a604f845b1326 0x10c41a081870709 0x1be147829880d7 0x1e60eb82830019) (w 0x153c125824d0125 0x784396409f82a2 0x1cec0ef872c8157 0x61438840c98e1a)) (q (w 0x9ec0d58054819f 0x526126880080ab 0x3e2043c0870129 0x17b20a8c16500fa) (w 0x53c04f815900fa 0x24c3c8895a80fb 0x24e14281c9063a 0x1cea009c2df0025))) (q (q (w 0x11e20a7c753037e 0xf6c1eb8257079a 0x6241f88965040e 0x3c42a88729079e) (w 0x62c275871d04f6 0x1acc35f807b0386 0x147c3ab86b70dae 0xea4284858f099e)) (q (w 0xeac3a680230e6a 0x1cd41d4858f0972 0x3c63a683ab0046 0x37a0acc17f0e21) (w 0x216206fc74d0046 0x1cec05a83e31256 0x1ca418783f1034a 0x3ac24d851f0026)))))) (q (q (q (q (q (w 0xabc2ca818b0012 0x37c25c871d0366 0xea42c781750e5a 0x8c1d580f10e6a) (w 0x1df439d40df8e9a 0x147c009872901ba 0x1cd400480eb0972 0x12078c71d0046)) (q (w 0x37a002c73b073a 0x78a078c74d01e2 0xe1c1c480cd0322 0xf8c22e84170256) (w 0x193434981190e76 0x1c7439482df055a 0x1be428c8364819b 0x70c32783a50486))) (q (q (w 0x1cb419e85950a5a 0x40401c80310182 0x1c440be8515020e 0x1d44317809b016a) (w 0x1cd421884d7019a 0x1c7439482df0046 0x4e28f80128073 0x1c7407587290072)) (q (w 0x146419d83948073 0xe240bb87690e22 0x11c396802b0b2a 0x1df41a0806f00d6) (w 0x141f1845d082e 0x2407884310072 0x1d34011873501be 0x76c043800c800b)))) (q (q (q (w 0x10c4025884f0162 0x1cd4136831b01ce 0xcac0f6402b8046 0x7940e181f90e5a) (w 0x2f4394804b041e 0x13ac011873504da 0x163a680050056 0x1c7413584eb109d)) (q (w 0x1ec070823d0386 0x48c071402b8a3e 0x151c0038029005a 0x12c218831b04f2) (w 0x105c23988c2800f 0xbf439d872d08ba 0x4140a080c101b6 0xdac1b7837110e6))) (q (q (w 0x10c43e3804b000e 0x1cd405e87290012 0xeba003c02b0046 0xcdc1ad840b01b6) (w 0x1abc34f4029864a 0x6b436986dd0272 0xb620b845d09ae 0x7f4131818f01ed)) (q (w 0x1a5c31886b50c46 0xe24095869b0d26 0x146412182e50386 0x12e4014873b005a) (w 0x1c7413d84d70862 0x14240dc802b000e 0x37c004801f000a 0x105c2d340058e9a))))) (q (q (q (q (w 0x7c0028748800f 0x15dc25283f6800b 0xae00f87488053 0xb639480fd0e39) (w 0x179c2ed80e5107d 0x145c48b8645063e 0x253c38e40398126 0x1c44089805a80d7)) (q (w 0x1ee093871080b7 0x22d40cc81f1045d 0x6bc24f82170572 0x24e1d9874c810f) (w 0xfa058c2230e21 0x165c2fe85dd088a 0xa7c0b5403f886e 0x88c3ac834b069a))) (q (q (w 0x1b842f18032819b 0x13c400c86370c72 0x140c2a984f509e6 0x2422287cb0902) (w 0x214415d4033855a 0x17c2022c1b7008a 0x36e117822d0a16 0x16f404085190e45)) (q (w 0x105c3708145007e 0x103c068814307fa 0x65410c81970606 0xc0d380db0426) (w 0x1b0400480170002 0xc4c3a686ab0d26 0x1814156827f127a 0x618e831f0bb6)))) (q (q (q (w 0x36c2f883a70441 0xe2fc86330f8a 0x140c00c84f50aa5 0xfe424183e5023a) (w 0x2dc029801b07f6 0xcc31987c50006 0xda42f085f90be6 0x191c346827f127a)) (q (w 0x176c02286450c76 0xab418e831f0aae 0x1cb401180010372 0x17842fc85f30066) (w 0x18ec31f86d5127a 0x155c2ed80450c8a 0xda418e82ad063e 0x600f874904fe))) (q (q (w 0xe00f874f0e91 0x1143a485570bb5 0xc7418f80010ea2 0x7c1568003062a) (w 0x199c3a8803c8003 0xf1401740018002 0xec10083c10236 0x8ac0ab86cd069e)) (q (w 0x33400680630e9a 0x1c440118065072a 0x661db874c8007 0x6e00086db04c1) (w 0x1ca2000c2dd0001 0x924002401b8036 0x161cb8004805f 0x71a019c41d0555))))))) (q (q (q (q (q (q (w 0x135c0d6403b8afe 0x1162c48066807f 0x52029c2af0481 0x2f40ce40158832) (w 0x19e20b80c480cb 0x702040c017022d 0xb7400e40b789a2 0x276170809c803b)) (q (w 0xda062c5770335 0xd3c3a640378366 0x3461a2874c819b 0x1d3206dc33f0e99) (w 0xd5c3a640df8646 0x3961aa874c81c7 0x1d32078c3470e99 0xd4c3a640f78692))) (q (q (w 0x45e1a8874c8203 0x1d3208dc3210e99 0x16dc3a6411d8776 0x49e2dc874c8247) (w 0x1c42095c5bd0e99 0x42c388410d821a 0x43e08787108217 0x1c4205cc0b90e21)) (q (w 0x5f43884139860e 0x50e0bd87108283 0x1c420abc1810e21 0x18c388411f823e) (w 0x17e02f871080c7 0x1c420b3c1710e21 0x494388416b82de 0x4860908710824b)))) (q (q (q (w 0x7d20b7c11304ad 0x29c03e41138226 0x38e071812680fb 0x5c63de80e500e5) (w 0x5de16a8407024d 0xa4401dc03b0189 0x334095417b8d7e 0x5160a282fc8257)) (q (w 0x894088810f0601 0x8dc17d41118162 0x48a0bec0cd0256 0x5fe28c851f019a) (w 0x60622b80c106e5 0x49a092c05f0249 0x3c4039418581a2 0x1adc44c40f181ee))) (q (q (w 0x2cc39441878bc6 0x2ce15782ad0e5a 0xc44006810d049d 0x69402f80630f4e) (w 0x6260e682fa80c7 0x63e068874106f5 0xf241e08025048d 0x964396402580ba)) (q (w 0x64600f832e80bb 0x41c4c4814302e1 0x2c408582fc82e3 0x45e08b8188832b) (w 0xb4a080c1010329 0x33416a418981ca 0x65e0ab8072832b 0x59c0ab830901e9))))) (q (q (q (q (w 0x42c03940f5861e 0x640c2410b849e 0x5600a891882cf 0x520ccc51105e5) (w 0x36c0914015815e 0x5e606f81788247 0x66e18988c10819 0x49c1bc811d0611)) (q (w 0x3dc184419d81b6 0x6940a0837d06ee 0x89400640f7910a 0x4341f782eb004a) (w 0x17c03d8121021e 0xb3c43c83ee804b 0x69407a410f864a 0x48605882fc81eb))) (q (q (w 0x45a0d3c0cd052d 0x50c0b580730162 0x10c402581708287 0x4e417d41ab8136) (w 0x4e41bb41ad81b6 0x6de067874101b6 0x2141eb811f02d1 0xddc12e8073011a)) (q (w 0x63c06888ef00e2 0x1f3420140718282 0x48c0bc819c810b 0xc12045c7410116) (w 0x23bc0c280d904ce 0x1406e82d505a6 0x2360688885003e 0x266c1b48253025d)))) (q (q (q (w 0x179c334820303f6 0x36614286450bc6 0x1ec02d81a70e51 0x45c080807300be) (w 0x145c3f7809b0e5a 0x1cb202fc1b30586 0x6cc3f7805f0162 0x16c08d824280bf)) (q (w 0x154428c819881bb 0xf5c1ec83cf0126 0x37626b88d701ba 0x56402f80eb01b1) (w 0x1cd43a484d70366 0x41a02fc71d003e 0xb0c101809b0062 0x9dc0d786490c62))) (q (q (w 0x1d5c08d84fc81b3 0xa3410980d90d7a 0x1d2428481870c72 0x6bc0ac805b0322) (w 0x46c12f84fc80b7 0x1d5c06e83b100e6 0xeb41de811d0032 0xf5c1ec86bd0dbe)) (q (w 0xcbc3e680d90a12 0x16c13b81590e92 0x142406e40198756 0x36626b874880b7) (w 0x1cd400f805f0032 0x1cd417480830e3a 0xc4c01040198e3a 0x4742198127043e)))))) (q (q (q (q (q (w 0x37c08d80730762 0xab402284b905de 0xa140d987290102 0xdfc28783bd075a) (w 0x191c34680b507f2 0x1ae431f864b07c6 0x7ec0e1804d0062 0x83432285e7050a)) (q (w 0xb1c202405f8366 0x19bc01081f7071a 0x87c04082ad008a 0xa141f180090e52) (w 0x110c22581b311f2 0x18fc348864b00be 0x179c14281fb0d72 0x1cec0d9820d0c8a))) (q (q (w 0x1ca010c01f0e92 0x51c1bf80e5056a 0xc40e184af05a6 0x1340fd849b05a2) (w 0x1d242c782850972 0x179c35c80210366 0x83400f80d90c8a 0xeac39a80190366)) (q (w 0xc60d9820c8043 0x1ca404084b90749 0xf0c0498562808b 0x256c0e18044809b) (w 0x179c0268749050a 0x6400f80310c8a 0xba43e680210e6a 0x1c7439a806d0e6a)))) (q (q (q (w 0x860ec81888033 0x2c4080811700e5 0x11608e80e28063 0x67200cc0850031) (w 0x3dc00c404d8e82 0x20340b6405f8e1a 0x184406584190652 0x18fc323873b0c96)) (q (w 0x2ec057862f0016 0x24026872d0e3a 0x694067835d0e26 0xb1402f80eb0032) (w 0x17e07a8728809b 0x13600c8741009a 0x1d2416f88d10009 0x13400c871d0e1a))) (q (q (w 0x188c02d406d803e 0xd7c32281c30d72 0x2bc13d862f1112 0xb8438e80d90e92) (w 0x33c3a0801f00da 0xab402681b90032 0x1ca41d5807080b7 0x7c00c87410e1a)) (q (w 0x12e202dc05b009a 0xd7c396858f018e 0x16c3a480af036e 0x13400c8741003e) (w 0x126c0da8036809b 0x36400c870d000a 0x179c31f864b003e 0x2d431786450d72))))) (q (q (q (q (w 0xc9a02dc71d009a 0x2c39d83e30832 0x3ac05d808b0e5a 0x64162862f00b6) (w 0x16e02680b50e3a 0xc2438682670395 0x11408a82d311de 0x1ca4068835f0b1e)) (q (w 0x13400c874100b6 0x6407e8004808b 0x249c0b7405b8e3a 0xddc16980d50452) (w 0x34416a816711de 0x1d040c5805b0e52 0x1d2413d85090032 0xc6202dc71d003e))) (q (q (w 0x16c386806d822a 0x13400c8741008a 0x23ec03d4019810a 0x52c1fd4045824a) (w 0xa1448b8728809b 0xc4c090805c80b7 0x3c4b6803880e3 0x4342f1800d0cd2)) (q (w 0xa143948071033e 0x6c49e81110366 0x1c741428729055a 0xe6c39a805b00ba) (w 0x1c7400f87490032 0x1b3c22c81ee801f 0x5cc2d382bb1132 0x18ac34887510d6a)))) (q (q (q (w 0x70c20b895b0c52 0x654169873b0182 0x6cc00480a5005e 0x6e00f874909ae) (w 0x3040e98459000d 0xc4c2fc82d9043e 0x155c18b818d0386 0x1ae433481fb1336)) (q (w 0x19142f186910bce 0x6c39682e70c7e 0x7c3a484d7050a 0x6400481b30106) (w 0xba438e800f0e6a 0xa003c71d0e6a 0xe05280b1052e 0x1e00380170e69))) (q (q (w 0x2e40a180250061 0x3e08880b1001a 0x17404a814d00ed 0x83c007800d0386) (w 0x12c16280e70f82 0x41405f872c801f 0xa4c0b581010136 0x12c218800f0516)) (q (w 0x6e38684eb001f 0x68403c838304d1 0x17a42a380e700b2 0x9d414481cf09d6) (w 0x1af4323873b04d6 0x241c49e80fb0d1e 0x111c00e80b507e6 0xac156801b02c2))))))))) (q (q (q (q (q (q (q (w 0xdb43e3401b8e1a 0x8440b8401d8636 0x12c27584311076 0xe001801d05a2) (w 0x1c3402083fd0e6a 0x5240c14025800e 0x199c22f80ef0aae 0xb240a789370d1e)) (q (w 0xf8c01280b5037e 0x1ca402083fd082e 0x64003802b0e1a 0x192c08c40258e6a) (w 0xfcc483863f0e76 0x6c26784d1001e 0x1c3400c8025055a 0x3e39a80070056))) (q (q (w 0x1ca402083fd0005 0x1c3439a800f05ba 0xa6c15e4003800e 0x10c424583cf0746) (w 0x1a4c355804b09d6 0xc0b08447029e 0xff40048019082e 0x3c16e87290082)) (q (w 0x5c003870d0e6a 0x5140be40038e6a 0x18fc3258000801f 0xe4a000c735007a) (w 0x3e01780cd001e 0x6429e801b8e52 0x9600380170e1a 0x1ca400e81ab018d)))) (q (q (q (w 0x5c38680250e5a 0x6400180010e6a 0x8e4095401d800e 0x2dc35985190d22) (w 0xb541c980c10eae 0x1ca402080cd082e 0x24386801d03e6 0x40dc8735002e)) (q (w 0xac00380190006 0x1ca4007872c8003 0x1ca2007c53d018e 0x6c3e3831b06da) (w 0x14f400080030226 0x1f7c00780070032 0x44c0dc8161016a 0x1c000802b04fe))) (q (q (w 0x5c38680030032 0xe3eb81e48003 0x1f1a000c0010e69 0xb2003c001110a) (w 0x234284871d04f6 0x400c802b0012 0x8dc091400f800e 0x10c029872d035a)) (q (w 0x5e00f8749110a 0xddc1ba813f0ce9 0x36c09c8123024e 0x25940bf84208037) (w 0x31c161872d1362 0x1afc324870d014e 0x13443ab86b30d7a 0x400b88850056))))) (q (q (q (q (w 0x1c740dc8009001e 0x7600d872c802f 0x1cb40918519007d 0x1b5c38682ed00a6) (w 0x221401587570d6e 0x3e0078001002e 0x111c05480a303fd 0xdf40ab80f0802f)) (q (w 0x1094064402586ea 0xc4c06889b10e52 0x464013873a805f 0xe4c22b89b10e52) (w 0x18fc325802f024e 0x6e438680af0582 0xabc442831b0b1e 0x221400d872d000e))) (q (q (w 0x2003c00f0002 0x1c38e401b800a 0x2cc20088a8800f 0xc6c2c780278372) (w 0x3c0008019110a 0x6a003c71d000e 0xca42fa401b801e 0xd410a801100ae)) (q (w 0x99403580ff011e 0x1ae40438233045e 0x191431c864b0bce 0xbb40de81870c7e) (w 0x7a40dc80090e1a 0xac26b827b0a12 0x7400780070036 0x5a007c001110a)))) (q (q (q (w 0x1ae445a8137083a 0x14432386450d1a 0x1c3402a82330122 0x14240dc81870c72) (w 0x1c32008c4d704f6 0x6c015801105da 0x1e00c8007001e 0x19e2007c26d0049)) (q (w 0x23dc47c80ad0326 0x206c34686b902c6 0x126c41786470c8a 0x1c72008c41d09a2) (w 0x1c44281a5001e 0x2c39d400f8002 0x1c3405d8931002f 0x7a402f80f701ea))) (q (q (w 0x400c8885001e 0x22401b4007800e 0x192c34685e70d72 0x18bc31f86470c8a) (w 0x23439480b509a6 0x22143e3871d000a 0x3e07584470012 0x111c39480151151)) (q (w 0x5dc165401b8e1a 0x6141c9802105aa 0x163c00d80d111de 0x1c3408a801f110a) (w 0x2ec00a80168037 0x5638e870d0e52 0x30400a80d105a9 0xbb40d8860b073e)))))) (q (q (q (q (q (w 0x400d871d0366 0x1c3420e8447016a 0x64003800f0032 0xb340f740018002) (w 0x20cc2ec815107a6 0x23e2003c0f30186 0x23dc3c6883303d6 0x182007c86902c6)) (q (w 0x4240d1821b0652 0x1654195852d05ea 0x6e400480010e5a 0x5e32b864b055a) (w 0x14b200cc3a90821 0x1e1432581530302 0x8c00287348037 0x118447f401d8002))) (q (q (w 0x19cc33685e10b22 0x105c17b40218cde 0x117430d80e90ae6 0xd0c4a580210716) (w 0x1a4435f87851046 0xf4c1e886b304de 0x57c28f89a506ce 0x24000802b0a12)) (q (w 0x1cd400280218372 0x9638680010046 0x1514244815501d1 0xb5a017c2810a96) (w 0x1224291851d02ca 0xc620e88f70aa6 0x1644198833300e9 0x150c1e985a10ad2)))) (q (q (q (w 0x1074004802f0062 0x1cec2128390805f 0x5c178802f08ae 0x188c0b1802911ee) (w 0x1e1434686af0d72 0x191c322881b0c96 0x6e4284882f0c7e 0x134420e84cf104e)) (q (w 0x2bc00080230056 0xe3c38e4017804a 0xe6416c40298e52 0xafc0ee840d0c7e) (w 0x2405987290e76 0xa6014871d0ab6 0x6e439a80af002e 0x134420e84d7104e))) (q (q (w 0x401180250056 0x87c2b888e0802f 0x23dc2568151013e 0x3c0aa88ba805f) (w 0x192c308868d0d72 0x191c32281c9038a 0xab431788890c7e 0x107409983830012)) (q (w 0x87c12a8624801f 0x23dc09a88b5007e 0x1a342f386b90c46 0x6e428486470c8a) (w 0x1ae4311802e8063 0x192c3c286110d1a 0x20bc31f86470c8a 0x6e4000802b0a12))))) (q (q (q (q (w 0xa2017c0af083a 0x6e401187350042 0x5c01780af083a 0xa60128001104e) (w 0x21a447b8959007d 0x17ac34686d7043a 0x1af435d86b70f0a 0x15d42bc87990d66)) (q (w 0x4cc1c08031057e 0x2bc017802901c2 0x6e40048509083a 0xac0008025104e) (w 0x16542d54017802e 0xf6c396831308ae 0x70c1e7896505a6 0x1e1436b89a30aa2))) (q (q (w 0xb435986b70d7e 0xea4284851f11ae 0x9ec00080230e6a 0x24015871d09ae) (w 0x1cd404c83a9083e 0x33c1af80010046 0x40118735002e 0xfec27b8032802f)) (q (w 0x182434286a901f2 0x10740ae84470152 0xa62f1815a804b 0x1cec0ae841d10c1) (w 0x1402180270e1a 0x1c7434681bf088e 0x2d41608647016a 0x8400b81b9055a)))) (q (q (q (w 0x9e00080230e6a 0x5741c7820b0e75 0x1c3439484470152 0x8400280270e3a) (w 0x5c00080230e6a 0x9e04c871c8043 0x401187350042 0x22f40ae81288043)) (q (w 0x23d402a85230e1a 0x1b5c31c854f056e 0x142405a80290d5a 0x1426b827b035e) (w 0x1cd4015802101c2 0x5c22380010046 0x14436786808053 0x13c11982c107aa))) (q (q (w 0x154413d80b500aa 0x1adc324863d0dae 0x142428f80d30d7a 0x135c13d81af002e) (w 0xa4000802b0042 0xa41d4835f083e 0x5e00080230e6a 0xc3402584eb0005)) (q (w 0x5c13681a50282 0xbfa010c735017a 0x25c42c872d0672 0x35c36481030c92) (w 0x70c17c800d1346 0x39c001884f0f82 0x1cd405e801704da 0x13ac02580010046))))))) (q (q (q (q (q (q (w 0xefc0d082d10056 0x2d4275854701ce 0x1cd400b826d0042 0x10c402580010046) (w 0x132001c71d003a 0x1bec3a985ff0c42 0x160c2ca82510dee 0x428f84d10936)) (q (w 0x17fc31080c4801b 0x3437b86fb088a 0x126c2c1859504a2 0x36000851f09a2) (w 0x188c35681d1000d 0x1a2c34486bf0bd6 0x134424d86850d1e 0x1954369807c800f))) (q (q (w 0x52c36486bf0bd6 0x23141fd88f70d3a 0x9f40d48447000e 0x107417082ad0022) (w 0x111c054815d09a2 0x1ad445c8996800f 0x1bfc37b86490ea6 0xa94396401d815e)) (q (w 0x824150800d05f2 0x440d081bb0352 0x147c13682c5055a 0x2bc0008827083a) (w 0x4f2006c4eb002e 0x66c39d830d02ae 0x165400b81a50c36 0x6a406240118002)))) (q (q (q (w 0xfac268827d0362 0x742ff86210702 0xabc00886f70df6 0x134424d80090b2a) (w 0x4413841d0a3e 0x4ec0cb4011815e 0x29443f87bf061a 0x3439480110e5a)) (q (w 0x1c3439a8017034a 0x124210820e801b 0x1ca4430813d0d8e 0x45439d8007084a) (w 0x340ae844700ce 0x1c3420e8827015e 0x9b400184d10a3e 0x401580230e6a))) (q (q (w 0xd8a003c0170012 0x274195873b064a 0x42ca88270636 0x461d08728801b) (w 0x18c0ab81d50089 0x192c01281a50216 0x109408781f90232 0x3439d872d064a)) (q (w 0x209c18d8011013a 0x8c39a80070e1a 0xac00080170006 0xea403640038e3a) (w 0x1c3400080230e6a 0x36136837c800f 0x10fc1ec82270e75 0x1a4400a835f0016))))) (q (q (q (q (w 0x1c7431780bb0c7e 0x69416283a9001a 0x1cd40578007019e 0x1c3400b80010046) (w 0x2c1d4805e8017 0x40118735000e 0x14743304007802e 0x1b8415882b30c86)) (q (w 0x1b5c35980090f0a 0x135c00084ad0d6e 0x6d4283803a8017 0x96c35f86b90522) (w 0x12e431f86450936 0xabc00c84cf0156 0x5c1d481750e5a 0x401187350056))) (q (q (w 0x8c39a8027000e 0xe0c0bd40078002 0x126c31f823b0702 0x17c05a84b910b2) (w 0x6426782df0366 0xea40ba872d055e 0x5c00080230e6a 0x1cd401380070056)) (q (w 0x14fa006c0010046 0x1c006870d0132 0x1e00080230e6a 0x1f6c47c80a100e9) (w 0x192c30886b90036 0x3631f86470c8a 0x1ca438680130009 0xc00080230e6a)))) (q (q (q (w 0xa1c0064011800e 0x3c317873b04e6 0x1ca449880bb055a 0x40d980090046) (w 0xe0c1c082ed015e 0x107400184d70266 0x23e43c6400d800e 0xcb4293886911ee)) (q (w 0x4e0068010801f 0x1c000877d03a5 0x41402382a8802b 0x1c340a08431002a) (w 0x401187350026 0x8c39a870d000a 0x87403440158002 0x1a3c30586f700fe))) (q (q (w 0x164c22088f70362 0xb1426b81b30012 0x2bc20e80010046 0x1c001801505da) (w 0x184447640198026 0xafc4448647046a 0x6e17686790d9e 0x2c35e857b0f59)) (q (w 0x12742c8850111f2 0x70c06080190036 0x6cc39689650f7e 0x8c39a8013058a) (w 0xe0417680af0002 0xc26b81330706 0x2e0038015083a 0x184434686b9001d)))))) (q (q (q (w 0x18fc32386450f0a 0xe0400582af057e 0x107405782ed0266 0x40d98009002a) (w 0x2e003800309ae 0x12007c06500dd 0x3c396859501da 0x216431f8001002e)) (q (w 0x1cd4386800f0e5a 0xc0d980010046 0x5c00580b5000e 0x4c449f40058022) (w 0xbb4004832d1156 0x1cb43df800c8013 0xe7c060812d0012 0x182c35586f710d2))) (q (w 0x6c41c1820b0c9a 0x1074176813302ba 0x2c22380b5000a 0x4011873509ae) (w 0x1d2400380030366 0x3e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h30 h62 h64 h92 h100 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u42 := (R (R (R Z4138 u62 62) u106 106) u126 126)
  have u50 := (R (R (R Z4156 u62 62) u114 114) u126 126)
  have good : Claims4 f s2267079 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z995,Z2193,Z3390⟩,⟨(R u7 Z343 7),Z1198,Z2450,Z3691⟩,⟨(R Z595 u92 92),(R (R Z1498 u89 89) u125 125),(R u50 Z2754 50),Z3940⟩,⟨Z798,(R u50 (R u42 Z1729 42) 50),(R u57 Z3011 57),Z798⟩⟩,⟨⟨Z61,(R Z1049 u5 5),(R u124 Z2255 124),Z3477⟩,⟨(R u26 Z446 26),Z1225,(R u57 Z2499 57),Z3752⟩,⟨Z699,Z1560,Z2813,(R (R Z4015 u62 62) u126 126)⟩,⟨Z864,(R u100 Z1868 100),(R Z3232 u64 64),Z864⟩⟩,⟨⟨Z181,Z1123,(R u42 Z2330 42),Z3564⟩,⟨Z493,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2618,Z3786⟩,⟨(R u71 Z742 71),Z1584,Z2863,Z4152⟩,⟨(R (R Z915 u90 90) u114 114),(R u101 Z1933 101),(R u124 Z3296 124),(R (R Z915 u90 90) u114 114)⟩⟩,⟨⟨Z289,(R u71 Z1169 71),Z2392,Z3610⟩,⟨Z535,(R u26 Z1397 26),(R u124 Z2682 124),Z3833⟩,⟨Z774,(R Z1627 u30 30),Z2906,Z774⟩,⟨Z961,(R Z2061 u103 103),Z3328,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1018 u92 92),Z2205,Z3432⟩,⟨(R u71 Z368 71),Z1202,(R Z2460 u64 64),Z3710⟩,⟨(R Z621 u5 5),Z1534,(R u50 Z2766 50),Z3955⟩,⟨Z802,Z1765,(R u57 Z3015 57),Z802⟩⟩,⟨⟨(R u65 Z69 65),(R Z1072 u69 69),(R u124 Z2259 124),Z3508⟩,⟨(R u42 Z453 42),Z1231,(R u50 Z2560 50),Z3758⟩,⟨Z705,Z1565,Z2834,(R (R Z4048 u62 62) u126 126)⟩,⟨(R u50 (R u26 Z873 26) 50),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z3236 u64 64),(R u50 (R u26 Z873 26) 50)⟩⟩,⟨⟨(R u100 Z186 100),(R u7 Z1132 7),Z2344,Z3570⟩,⟨Z500,Z1362,(R (R Z2644 u113 113) u123 123),Z3792⟩,⟨(R u71 Z749 71),Z1589,Z2875,(R (R Z4163 u62 62) u126 126)⟩,⟨Z922,(R u101 Z1939 101),Z3300,Z922⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z1175 71),(R Z2408 u39 39),Z3616⟩,⟨(R Z545 u67 67),(R u26 Z1405 26),(R u100 Z2692 100),Z3861⟩,⟨Z778,(R (R Z1632 u30 30) u64 64),(R u57 Z2919 57),Z778⟩,⟨Z970,(R u57 Z2080 57),Z3337,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1022 u92 92),(R Z2221 u123 123),Z3437⟩,⟨(R u1 Z395 1),Z1213,Z2482,Z3716⟩,⟨(R Z647 u69 69),(R (R Z1552 u90 90) u126 126),Z2795,(R (R Z3978 u62 62) u126 126)⟩,⟨Z811,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z3116 57),Z811⟩⟩,⟨⟨Z141,(R Z1100 u30 30),(R u124 (R u100 Z2269 100) 124),Z3515⟩,⟨(R u26 Z457 26),(R u57 (R u26 Z1244 26) 57),(R (R u50 Z2566 50) u58 58),Z3763⟩,⟨(R u7 Z716 7),Z1571,Z2843,Z4072⟩,⟨(R u26 Z878 26),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3247,(R u26 Z878 26)⟩⟩,⟨⟨Z264,(R u7 Z1143 7),Z2370,Z3577⟩,⟨(R Z515 u3 3),Z1384,(R u50 Z2648 50),Z3825⟩,⟨Z761,Z1594,Z2882,Z761⟩,⟨Z935,Z2025,(R Z3314 u126 126),Z935⟩⟩,⟨⟨(R u71 Z330 71),Z1187,Z2418,Z3645⟩,⟨Z567,Z1447,(R u37 Z2712 37),Z3875⟩,⟨Z787,Z1652,(R u57 Z2923 57),Z787⟩,⟨Z977,(R u42 Z2132 42),Z3372,Z977⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1030,(R u42 Z2227 42),Z3446⟩,⟨(R u65 Z424 65),Z1220,Z2487,Z3722⟩,⟨Z679,Z1556,Z2806,Z3994⟩,⟨Z833,(R u100 Z1854 100),Z3211,Z833⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),Z1109,(R u37 Z2291 37),Z3530⟩,⟨Z467,(R u57 Z1253 57),Z2612,Z3780⟩,⟨(R u7 Z725 7),Z1580,(R Z2857 u103 103),Z4142⟩,⟨(R u50 (R u26 Z882 26) 50),(R u37 Z1910 37),(R (R Z3260 u123 123) u125 125),(R u50 (R u26 Z882 26) 50)⟩⟩,⟨⟨(R Z270 u5 5),(R u71 Z1161 71),Z2383,Z3591⟩,⟨Z525,(R (R Z1392 u92 92) u123 123),(R u124 Z2678 124),Z3829⟩,⟨Z769,Z1603,Z2887,Z769⟩,⟨Z948,(R u100 Z2048 100),Z3322,Z948⟩⟩,⟨⟨(R u7 Z339 7),Z1194,(R Z2434 u103 103),Z3665⟩,⟨Z572,(R Z1494 u89 89),(R u101 Z2729 101),Z3883⟩,⟨Z794,Z1656,(R u57 Z2927 57),Z794⟩,⟨Z989,(R (R u42 Z2142 42) u58 58),Z3384,Z989⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z996,Z2194,Z3424⟩,⟨(R u71 Z365 71),Z1199,Z2453,Z3696⟩,⟨(R Z596 u92 92),(R (R Z1499 u89 89) u125 125),Z2757,Z3943⟩,⟨Z799,(R u50 (R u42 Z1732 42) 50),(R u57 Z3012 57),Z799⟩⟩,⟨⟨(R u65 Z63 65),Z1051,Z2256,Z3483⟩,⟨(R u42 Z447 42),Z1226,(R u57 Z2503 57),Z3754⟩,⟨Z701,Z1562,Z2815,Z4035⟩,⟨(R u26 Z866 26),(R u100 Z1869 100),(R Z3233 u64 64),(R u26 Z866 26)⟩⟩,⟨⟨(R u100 Z183 100),Z1126,(R u42 Z2336 42),Z3566⟩,⟨Z496,(R (R (R u26 Z1314 26) u30 30) u58 58),Z2627,Z3787⟩,⟨(R u71 Z745 71),Z1585,Z2865,Z4158⟩,⟨Z917,(R u101 Z1934 101),(R u124 Z3297 124),Z917⟩⟩,⟨⟨Z290,(R u71 Z1171 71),Z2394,Z3613⟩,⟨Z538,Z1399,(R u100 Z2683 100),Z3835⟩,⟨Z775,(R (R Z1628 u30 30) u64 64),Z2908,Z775⟩,⟨(R Z964 u67 67),(R u57 (R u42 Z2067 42) 57),Z3333,(R Z964 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1019,(R (R Z2217 u105 105) u123 123),Z3433⟩,⟨(R u71 Z369 71),Z1209,(R Z2461 u64 64),Z3712⟩,⟨Z628,Z1540,Z2769,Z3956⟩,⟨Z803,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u124 (R u122 Z3089 122) 124),Z803⟩⟩,⟨⟨(R u65 Z70 65),Z1076,(R u124 (R u100 Z2266 100) 124),Z3509⟩,⟨(R u26 Z454 26),Z1233,(R (R u50 Z2562 50) u58 58),Z3759⟩,⟨(R u7 Z707 7),Z1566,Z2837,Z4049⟩,⟨(R u26 Z875 26),(R u101 Z1891 101),Z3237,(R u26 Z875 26)⟩⟩,⟨⟨(R u100 Z187 100),(R u7 Z1135 7),(R u42 Z2347 42),Z3572⟩,⟨Z503,Z1363,(R Z2645 u123 123),Z3801⟩,⟨(R u71 Z751 71),Z1590,Z2878,Z4164⟩,⟨Z924,(R u101 Z1940 101),(R u124 Z3307 124),Z924⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1182,Z2411,Z3619⟩,⟨Z546,(R u26 Z1406 26),(R u124 (R u100 Z2693 100) 124),Z3866⟩,⟨Z780,Z1641,(R u57 Z2920 57),Z780⟩,⟨Z973,(R u42 Z2122 42),Z3339,Z973⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1023,(R (R Z2222 u105 105) u123 123),Z3439⟩,⟨(R u1 Z398 1),Z1215,Z2483,Z3718⟩,⟨Z652,Z1553,(R (R Z2801 u114 114) u126 126),Z3982⟩,⟨(R u1 Z817 1),(R u100 Z1849 100),(R u57 Z3117 57),(R u1 Z817 1)⟩⟩,⟨⟨Z155,(R Z1102 u30 30),Z2276,Z3519⟩,⟨(R u42 Z458 42),(R u57 (R u26 Z1245 26) 57),(R (R u50 Z2567 50) u58 58),Z3775⟩,⟨(R u7 Z719 7),Z1572,Z2850,Z4074⟩,⟨(R u50 (R u26 Z879 26) 50),Z1905,Z3257,(R u50 (R u26 Z879 26) 50)⟩⟩,⟨⟨Z266,(R u7 Z1146 7),(R (R Z2376 u106 106) u126 126),Z3578⟩,⟨(R Z519 u3 3),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u50 Z2651 50),Z3826⟩,⟨Z764,Z1595,(R Z2883 u64 64),Z764⟩,⟨(R Z943 u3 3),Z2031,Z3318,(R Z943 u3 3)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1189,Z2427,Z3651⟩,⟨Z569,(R Z1469 u30 30),(R u37 Z2714 37),Z3880⟩,⟨Z788,(R Z1653 u92 92),(R u57 Z2924 57),Z788⟩,⟨Z979,(R (R u42 Z2138 42) u58 58),Z3373,Z979⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1041,Z2230,Z3449⟩,⟨Z440,Z1221,(R u57 (R u50 Z2490 50) 57),Z3724⟩,⟨Z682,Z1557,Z2807,Z3995⟩,⟨(R u65 Z840 65),(R u100 Z1865 100),Z3225,(R u65 Z840 65)⟩⟩,⟨⟨Z178,Z1112,(R u101 Z2304 101),Z3531⟩,⟨Z477,(R (R (R u26 Z1310 26) u30 30) u58 58),Z2613,Z3782⟩,⟨(R u71 Z736 71),Z1581,(R Z2858 u103 103),(R (R Z4145 u62 62) u126 126)⟩,⟨(R u50 (R u26 Z884 26) 50),(R u37 Z1912 37),(R Z3262 u123 123),(R u50 (R u26 Z884 26) 50)⟩⟩,⟨⟨(R Z271 u5 5),(R u71 Z1163 71),Z2385,Z3593⟩,⟨Z526,(R (R Z1393 u89 89) u123 123),(R u100 Z2679 100),Z3830⟩,⟨Z770,Z1604,Z2892,Z770⟩,⟨Z950,(R u100 Z2054 100),Z3323,Z950⟩⟩,⟨⟨(R u7 Z340 7),Z1195,Z2435,Z3666⟩,⟨Z574,(R (R Z1495 u89 89) u125 125),(R u101 Z2742 101),Z3884⟩,⟨Z795,(R Z1657 u92 92),(R u57 Z2928 57),Z795⟩,⟨Z992,(R (R u42 Z2143 42) u58 58),Z3385,Z992⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1003,Z2196,Z3425⟩,⟨(R u71 Z366 71),Z1200,(R Z2456 u64 64),Z3707⟩,⟨(R Z597 u92 92),Z1528,(R u50 Z2760 50),Z3945⟩,⟨Z800,(R u100 Z1751 100),(R u57 Z3013 57),Z800⟩⟩,⟨⟨(R u65 Z64 65),Z1054,(R u124 (R u100 Z2257 100) 124),Z3500⟩,⟨(R u42 (R u26 Z450 26) 42),Z1227,(R u50 Z2544 50),Z3756⟩,⟨Z702,Z1563,Z2824,Z4042⟩,⟨(R u50 Z868 50),(R u100 Z1870 100),(R Z3234 u64 64),(R u50 Z868 50)⟩⟩,⟨⟨Z184,Z1127,(R u42 Z2340 42),Z3568⟩,⟨Z497,Z1341,(R (R Z2641 u113 113) u123 123),Z3789⟩,⟨(R u71 Z746 71),Z1586,Z2866,(R (R Z4160 u62 62) u126 126)⟩,⟨Z919,(R u101 Z1936 101),Z3298,Z919⟩⟩,⟨⟨Z293,(R u71 Z1172 71),Z2401,Z3614⟩,⟨(R Z540 u67 67),Z1400,(R u124 (R u100 Z2690 100) 124),Z3841⟩,⟨Z776,(R (R Z1629 u30 30) u64 64),Z2910,Z776⟩,⟨(R Z966 u67 67),(R u57 (R u42 Z2070 42) 57),Z3334,(R Z966 u67 67)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R Z1020 u92 92),(R (R Z2219 u105 105) u123 123),Z3434⟩,⟨(R u71 Z370 71),Z1210,Z2469,Z3713⟩,⟨Z631,(R (R Z1548 u90 90) u126 126),(R u50 Z2772 50),(R (R Z3958 u62 62) u126 126)⟩,⟨Z804,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R u124 (R u122 Z3092 122) 124),Z804⟩⟩,⟨⟨(R u65 Z71 65),(R Z1097 u30 30),(R u100 Z2267 100),Z3510⟩,⟨(R u42 Z455 42),(R u57 (R u26 Z1239 26) 57),(R (R u50 Z2563 50) u58 58),Z3760⟩,⟨(R u7 Z710 7),Z1568,Z2839,(R (R Z4063 u62 62) u126 126)⟩,⟨Z876,(R u101 Z1892 101),Z3245,Z876⟩⟩,⟨⟨(R Z188 u67 67),(R u7 Z1137 7),(R Z2353 u62 62),Z3574⟩,⟨Z509,Z1364,(R (R Z2646 u113 113) u123 123),Z3809⟩,⟨Z758,Z1591,(R Z2880 u64 64),(R (R Z4167 u62 62) u126 126)⟩,⟨Z926,Z1957,(R u124 Z3308 124),Z926⟩⟩,⟨⟨(R u71 Z320 71),Z1184,Z2414,Z3620⟩,⟨Z551,(R u26 Z1408 26),(R u37 Z2703 37),Z3868⟩,⟨Z782,Z1642,(R u57 Z2921 57),Z782⟩,⟨Z974,(R u42 Z2124 42),Z3351,Z974⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1025,Z2223,Z3443⟩,⟨(R u65 Z415 65),Z1217,Z2484,Z3719⟩,⟨(R Z675 u30 30),Z1554,(R (R Z2804 u114 114) u126 126),Z3984⟩,⟨(R u1 Z823 1),(R u100 Z1850 100),(R u57 Z3118 57),(R u1 Z823 1)⟩⟩,⟨⟨Z158,Z1103,(R u37 Z2278 37),Z3524⟩,⟨(R u42 (R u26 Z459 26) 42),(R u57 Z1248 57),Z2594,Z3776⟩,⟨(R u7 Z722 7),Z1574,(R Z2855 u103 103),(R (R Z4077 u62 62) u126 126)⟩,⟨(R u50 Z880 50),(R u37 Z1906 37),(R (R Z3258 u123 123) u125 125),(R u50 Z880 50)⟩⟩,⟨⟨Z267,(R u7 Z1148 7),(R (R Z2380 u106 106) u126 126),Z3579⟩,⟨Z522,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2654,Z3827⟩,⟨Z765,Z1597,(R Z2884 u64 64),Z765⟩,⟨Z945,(R (R Z2033 u36 36) u39 39),Z3319,Z945⟩⟩,⟨⟨Z334,Z1191,(R Z2430 u103 103),Z3661⟩,⟨Z570,(R Z1470 u30 30),(R u37 Z2716 37),Z3881⟩,⟨Z790,(R Z1654 u92 92),(R u57 Z2925 57),Z790⟩,⟨Z980,(R (R u42 Z2140 42) u58 58),Z3375,Z980⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1044 u5 5),(R u42 Z2236 42),Z3456⟩,⟨(R u26 Z443 26),Z1222,(R u57 (R u50 Z2493 50) 57),Z3742⟩,⟨Z690,Z1558,Z2808,(R (R Z3997 u62 62) u126 126)⟩,⟨(R u65 Z849 65),(R u100 Z1866 100),Z3226,(R u65 Z849 65)⟩⟩,⟨⟨Z179,Z1115,(R u101 Z2317 101),Z3534⟩,⟨(R (R Z490 u90 90) u106 106),(R (R (R u26 Z1311 26) u30 30) u58 58),Z2615,Z3783⟩,⟨(R u71 Z739 71),Z1582,Z2859,Z4146⟩,⟨Z891,(R u37 Z1913 37),(R (R Z3263 u123 123) u125 125),Z891⟩⟩,⟨⟨Z285,(R u71 Z1165 71),Z2388,Z3596⟩,⟨Z529,(R u26 Z1395 26),Z2680,Z3831⟩,⟨Z771,Z1606,Z2903,Z771⟩,⟨Z952,(R u100 Z2055 100),Z3324,Z952⟩⟩,⟨⟨(R u7 Z341 7),Z1196,Z2439,Z3670⟩,⟨(R Z593 u92 92),(R (R Z1496 u89 89) u125 125),(R (R Z2748 u113 113) u125 125),Z3885⟩,⟨Z796,(R Z1658 u92 92),(R (R u57 Z2929 57) u58 58),Z796⟩,⟨Z993,Z2170,Z3386,Z993⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1017 u92 92),Z2203,Z3427⟩,⟨(R u71 Z367 71),Z1201,(R Z2458 u64 64),Z3708⟩,⟨(R Z598 u92 92),Z1529,(R u50 Z2765 50),Z3952⟩,⟨Z801,(R (R (R Z1763 u97 97) u106 106) u114 114),(R u57 Z3014 57),Z801⟩⟩,⟨⟨(R u65 Z65 65),Z1058,(R u100 Z2258 100),Z3501⟩,⟨(R u26 Z452 26),Z1228,(R u50 Z2557 50),Z3757⟩,⟨Z704,Z1564,(R Z2832 u39 39),Z4045⟩,⟨(R u26 Z869 26),(R u37 Z1876 37),(R Z3235 u64 64),(R u26 Z869 26)⟩⟩,⟨⟨(R u100 Z185 100),Z1128,(R u42 Z2342 42),Z3569⟩,⟨Z499,Z1358,(R (R Z2642 u113 113) u123 123),Z3791⟩,⟨(R u71 Z748 71),Z1588,Z2869,Z4161⟩,⟨Z921,(R u101 Z1937 101),Z3299,Z921⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1174 71),(R Z2406 u39 39),Z3615⟩,⟨(R Z541 u67 67),Z1402,(R u124 Z2691 124),Z3854⟩,⟨Z777,(R Z1631 u64 64),Z2911,Z777⟩,⟨(R Z969 u67 67),(R u57 (R u42 Z2074 42) 57),Z3335,(R Z969 u67 67)⟩⟩⟩,⟨⟨⟨Z35,(R Z1021 u92 92),(R (R Z2220 u105 105) u123 123),Z3436⟩,⟨Z386,Z1212,Z2481,Z3715⟩,⟨Z635,(R (R Z1551 u90 90) u126 126),Z2783,Z3959⟩,⟨Z808,(R u100 Z1799 100),(R u124 (R (R Z3103 u92 92) u123 123) 124),Z808⟩⟩,⟨⟨Z87,(R Z1098 u30 30),(R u124 Z2268 124),Z3512⟩,⟨(R u42 (R u26 Z456 26) 42),(R u57 (R u26 Z1242 26) 57),(R (R u50 Z2565 50) u58 58),Z3762⟩,⟨(R u7 Z713 7),Z1569,Z2841,Z4071⟩,⟨(R u50 Z877 50),(R u101 Z1901 101),Z3246,(R u50 Z877 50)⟩⟩,⟨⟨Z261,(R u7 Z1139 7),Z2359,Z3575⟩,⟨Z512,Z1365,Z2647,Z3823⟩,⟨Z759,Z1592,(R Z2881 u64 64),Z759⟩,⟨Z928,Z2011,(R u124 Z3309 124),Z928⟩⟩,⟨⟨(R u71 Z321 71),Z1186,Z2415,Z3644⟩,⟨Z564,Z1411,(R u37 Z2710 37),Z3870⟩,⟨Z785,Z1647,(R u57 Z2922 57),Z785⟩,⟨Z976,(R u42 Z2126 42),Z3353,Z976⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1028,(R u42 Z2224 42),Z3445⟩,⟨(R u65 Z418 65),Z1219,Z2486,Z3721⟩,⟨(R Z678 u30 30),Z1555,(R (R Z2805 u114 114) u126 126),Z3991⟩,⟨(R u1 Z830 1),(R u100 Z1853 100),(R Z3129 u62 62),(R u1 Z830 1)⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),Z1107,(R u37 Z2290 37),Z3527⟩,⟨(R u42 (R u26 Z460 26) 42),(R u57 Z1251 57),Z2606,Z3778⟩,⟨(R u7 Z723 7),Z1579,(R Z2856 u103 103),Z4078⟩,⟨(R u26 Z881 26),(R u37 Z1907 37),(R (R Z3259 u123 123) u125 125),(R u26 Z881 26)⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1149 7),Z2382,Z3589⟩,⟨Z523,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u50 Z2660 50),Z3828⟩,⟨Z768,Z1598,(R Z2885 u64 64),Z768⟩,⟨Z947,(R (R Z2034 u36 36) u39 39),Z3321,Z947⟩⟩,⟨⟨(R u7 Z335 7),Z1193,(R Z2432 u103 103),Z3663⟩,⟨Z571,Z1473,Z2722,Z3882⟩,⟨Z791,(R Z1655 u92 92),(R u57 Z2926 57),Z791⟩,⟨Z982,(R (R u42 Z2141 42) u58 58),Z3382,Z982⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1046 u5 5),(R u100 Z2254 100),Z3469⟩,⟨(R u42 Z444 42),Z1224,(R u57 (R u50 Z2497 50) 57),Z3746⟩,⟨Z697,Z1559,Z2811,Z3998⟩,⟨(R (R Z859 u89 89) u113 113),(R u100 Z1867 100),Z3230,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u100 Z180 100),Z1121,Z2329,Z3563⟩,⟨(R (R Z491 u90 90) u106 106),(R (R u26 Z1312 26) u58 58),Z2616,Z3784⟩,⟨(R u71 Z740 71),Z1583,Z2862,(R (R Z4151 u62 62) u126 126)⟩,⟨Z902,(R u101 Z1932 101),(R u124 Z3295 124),Z902⟩⟩,⟨⟨Z287,(R u71 Z1167 71),Z2389,Z3609⟩,⟨Z531,(R u26 Z1396 26),(R u124 (R u100 Z2681 100) 124),Z3832⟩,⟨Z772,Z1614,Z2905,Z772⟩,⟨Z958,(R u100 Z2056 100),Z3327,Z958⟩⟩,⟨⟨(R u7 Z342 7),Z1197,Z2444,Z3689⟩,⟨Z594,(R Z1497 u125 125),Z2753,Z3886⟩,⟨Z797,Z1712,(R u57 Z3010 57),Z797⟩,⟨Z994,Z2191,Z3388,Z994⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
