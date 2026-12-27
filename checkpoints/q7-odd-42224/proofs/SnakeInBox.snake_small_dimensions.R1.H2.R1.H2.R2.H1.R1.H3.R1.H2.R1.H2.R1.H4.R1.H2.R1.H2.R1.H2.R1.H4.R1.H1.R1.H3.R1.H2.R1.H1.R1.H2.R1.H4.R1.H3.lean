import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (lf 286725) (lf 97318524526761) (lf 6107586587) (lf 3490135)) (node (lf 29139004465157) (lf 104466155389082) (lf 1876131) (lf 15033491552)) (node (lf 10805829783) (lf 869299194305052832) (lf 69826438291503) (lf 123156845821996)) (node (lf 127005338443943) (lf 1827023) (lf 3350935) (lf 126457259802696))) (node (node (lf 40133852209157) (lf 7084346957107568115856) (lf 121510733455517) (lf 3539303)) (node (lf 118208171548823) (lf 103916399665309) (lf 196819964190790) (lf 10201194520)) (node (lf 123708011454623) (lf 125358554316997) (lf 15906709681) (lf 126455917625396)) (node (lf 97318121824393) (lf 5839167571) (lf 3473689) (lf 117661971955796))) (node (node (lf 112161729937549) (lf 4228309031) (lf 1826911) (lf 3375485)) (node (lf 720660063086346376) (lf 9298023808194401632412) (lf 1049465172316979368) (lf 13892812828)) (node (lf 11476967587) (lf 8560226109437932765320) (lf 2072701) (lf 105565599039546)) (node (lf 59926403964965) (lf 118761551593620) (lf 3522869) (lf 139653278580836))) (node (node (lf 5435957257) (lf 450585) (lf 123710025212113) (lf 11543830572)) (node (lf 85837127663781805736280084) (lf 140200551866543) (lf 68726792233005) (lf 116559507521576)) (node (lf 99517413499043) (lf 14027432133) (lf 17114710206) (lf 117660629778496)) (node (lf 8707709976289488437388) (lf 123709622509781) (lf 3244363) (lf 8707709976289488437388)))) (node (node (node (lf 872488965) (lf 11879702697) (lf 122060556427418) (lf 3514795)) (node (lf 117108525703317) (lf 33539064504365) (lf 128658297356450) (lf 16912539772)) (node (lf 12819095707) (lf 581699) (lf 17114718439) (lf 139649520484396)) (node (lf 127005875364007) (lf 44535388905489) (lf 3514795) (lf 14228774996))) (node (node (lf 110511187435657) (lf 3959840803) (lf 123709890928797) (lf 3244399)) (node (lf 963857191877664902) (lf 139100906021021) (lf 131407277777063) (lf 123155503644696)) (node (lf 123705863938193) (lf 1035941177416278150) (lf 130857723101360) (lf 105565330604086)) (node (lf 1044931881915957412) (lf 5839151123) (lf 3359011) (lf 138552693194836))) (node (node (lf 647215) (lf 105015642742935) (lf 140202833862871) (lf 3539325)) (node (lf 972865490711117960) (lf 69823216705583) (lf 13355992209000642732074) (lf 126454307012636)) (node (lf 1400995) (lf 745551) (lf 139104127525053) (lf 116560715481146)) (node (lf 90671650296583557193433100) (lf 52232641372183) (lf 3359035) (lf 90671650296583557193433100))) (node (node (lf 11879456905) (lf 532521) (lf 123710025113761) (lf 12214919222)) (node (lf 121506572230805) (lf 7084410014100092207262) (lf 139104127639725) (lf 126455112319016)) (node (lf 125906229502117) (lf 14832738501) (lf 1040509) (lf 138551351017536)) (node (lf 7449600047) (lf 119311441666201) (lf 3211601) (lf 7449600047)))) (node (node (node (lf 319495) (lf 11879686313) (lf 68725987057693) (lf 3457381)) (node (lf 116558702772373) (lf 68723839311917) (lf 195720318328868) (lf 92369177608216)) (node (lf 14966841503) (lf 55531042054213) (lf 9372022478413690945710) (lf 12080144436)) (node (lf 2751782949) (lf 15101206733) (lf 3293449) (lf 15034081376))) (node (node (lf 900812294115631238) (lf 11363464594523139899412) (lf 139103053717709) (lf 3359091)) (node (lf 10330320810210796666888) (lf 106115557073053) (lf 1071984270166769830) (lf 139648178307096)) (node (lf 123708011454617) (lf 1477220814650114056) (lf 1007667) (lf 13893025846)) (node (lf 32438747504683) (lf 1531274456545771540) (lf 3227943) (lf 138552827412566))) (node (node (lf 1695889) (lf 12282282134) (lf 140202699612319) (lf 3441023)) (node (lf 120409073885339) (lf 140200686117051) (lf 1958123) (lf 98967321215016)) (node (lf 55528357437477) (lf 1794253) (lf 139104060407996) (lf 126456320278586)) (node (lf 90673421238059478307602444) (lf 1540282755446259734) (lf 3350935) (lf 90673421238059478307602444))) (node (node (lf 7674638256168252833928) (lf 94902964506261946789871642) (lf 123709622460577) (lf 13422878792)) (node (lf 121506572181645) (lf 532541) (lf 16980484301) (lf 100067101294636)) (node (lf 56628540153895) (lf 14832738445) (lf 1024097) (lf 15033172035)) (node (lf 16040468655) (lf 123709622395033) (lf 3424597) (lf 16040468655)))) (node (node (node (lf 1368199) (lf 106114751733905) (lf 123709890978005) (lf 3408231)) (node (lf 47830836387863) (lf 106115557187765) (lf 130307766132933) (lf 102264782405656)) (node (lf 106113677910173) (lf 117111747322053) (lf 16040927441) (lf 116560312827956)) (node (lf 10920688686960707141640) (lf 123709085524113) (lf 3244303) (lf 16912449615))) (node (node (lf 112710479126669) (lf 12617949332) (lf 8265136760400524181660) (lf 3252619)) (node (lf 88520954929289) (lf 139100905971885) (lf 128108608430249) (lf 100066027552796)) (node (lf 1335331) (lf 114912455598217) (lf 8389615675) (lf 125356540198966)) (node (lf 102816082649251) (lf 121510330671253) (lf 3522861) (lf 138553498501216))) (node (node (lf 1695919) (lf 450613) (lf 1843297) (lf 10201653272)) (node (lf 1286173) (lf 140200686117039) (lf 68726792478765) (lf 11274838056)) (node (lf 55528894275589) (lf 1925339) (lf 8523735103) (lf 109964048269376)) (node (lf 6936768500368374268044) (lf 999917878962077846) (lf 3424585) (lf 6936768500368374268044))) (node (node (lf 46731190509587) (lf 94905178115550791936065562) (lf 1013431976446263456) (lf 14228185172)) (node (lf 8117414157133615939732) (lf 106115691421857) (lf 139104127393965) (lf 11543371820)) (node (lf 88858040197222780681601030) (lf 778319) (lf 3195139) (lf 13422420040)) (node (lf 12819226791) (lf 1008925627771322520) (lf 3359063) (lf 12819226791))))) (node (node (node (node (lf 9518817198302440767492) (lf 106114751783085) (lf 14967087323) (lf 3539287)) (node (lf 46731190509573) (lf 1548349) (lf 1925351) (lf 15301640199)) (node (lf 12819112095) (lf 106115624206496) (lf 13503584176538449985582) (lf 125355869110316)) (node (lf 127005875314855) (lf 1958095) (lf 3416479) (lf 138551887888456))) (node (node (lf 40134925950981) (lf 3691421747) (lf 139103053766813) (lf 3441003)) (node (lf 118209782161559) (lf 139100906021045) (lf 196819964190758) (lf 13892780056)) (node (lf 106113677893785) (lf 1630279) (lf 15906513073) (lf 138550545711156)) (node (lf 128104447402121) (lf 6107603027) (lf 3522841) (lf 123159530176596))) (node (node (lf 112161730035853) (lf 4228309015) (lf 123710025195735) (lf 3416479)) (node (lf 972865490711134356) (lf 9298010295745849426076) (lf 1925227) (lf 116558702215196)) (node (lf 1351843) (lf 8560262142083443769480) (lf 8389615709) (lf 109963645616186)) (node (lf 59926403964941) (lf 120960574849172) (lf 3359031) (lf 138553901154406))) (node (node (lf 5436219409) (lf 532533) (lf 123710025212065) (lf 12080021511)) (node (lf 85837127663781805736280076) (lf 140200551866527) (lf 15906726117) (lf 117659019165736)) (node (lf 125906229436579) (lf 14832771277) (lf 17114579134) (lf 123158187999296)) (node (lf 1433647) (lf 119311441764505) (lf 3342667) (lf 1433647)))) (node (node (node (lf 78582687194285503361908741) (lf 12953460911) (lf 1810525) (lf 3375461)) (node (lf 117110136316053) (lf 33539064438813) (lf 1876069) (lf 17046683655)) (node (lf 14966579355) (lf 680003) (lf 16040911023) (lf 100067638165556)) (node (lf 8486285992611741450374) (lf 53331750363153) (lf 3522821) (lf 14362001487))) (node (node (lf 110512261177481) (lf 3959840787) (lf 139103322218701) (lf 3309935)) (node (lf 963870386419851398) (lf 106115557138605) (lf 16040911015) (lf 125354526933016)) (node (lf 123708011454621) (lf 1035945575865442438) (lf 130857454665904) (lf 12214362166)) (node (lf 1044928033423917192) (lf 1744981) (lf 3391779) (lf 139652204838996))) (node (node (lf 9961593105864873607174) (lf 104465886920854) (lf 123710025162911) (lf 3359103)) (node (lf 32437673631771) (lf 106115691405495) (lf 16040960235) (lf 138548935098396)) (node (lf 1351717) (lf 876623) (lf 16980476124) (lf 117660227125306)) (node (lf 90673421238059478307651620) (lf 1540282755446358086) (lf 3391803) (lf 90673421238059478307651620))) (node (node (lf 14026940553) (lf 532505) (lf 123709890961617) (lf 12483354682)) (node (lf 121508719730843) (lf 9371810785588751483038) (lf 16980484325) (lf 138549740404776)) (node (lf 1026915284316102818) (lf 15906480325) (lf 8523849793) (lf 139650862661696)) (node (lf 11879702699) (lf 123709622493385) (lf 3342673) (lf 11879702699)))) (node (node (node (lf 581639) (lf 106114751766673) (lf 51132995575837) (lf 3506533)) (node (lf 116560313417877) (lf 33538661785629) (lf 1603340847750348836) (lf 94568200896536)) (node (lf 8191210140627843104918) (lf 55530236715013) (lf 16040960233) (lf 109963242962996)) (node (lf 22542605918217) (lf 123709085556881) (lf 3326217) (lf 15301640271))) (node (node (lf 24740957921293) (lf 103915996881045) (lf 139103053717661) (lf 3391859)) (node (lf 88520954929301) (lf 139101174472877) (lf 128108608659625) (lf 92369446043676)) (node (lf 123708011454609) (lf 1477224663142154248) (lf 679987) (lf 116560447045686)) (node (lf 32438613270563) (lf 1531270608053633044) (lf 3309863) (lf 139652339056726))) (node (node (lf 1302663) (lf 104465886920854) (lf 140202699579551) (lf 3473791)) (node (lf 120409073901723) (lf 106115691372719) (lf 16040943787) (lf 100066832859176)) (node (lf 55528088969221) (lf 1925325) (lf 139104060407996) (lf 138550948364346)) (node (lf 103915460010125) (lf 122610110881991) (lf 3547567) (lf 103915460010125))) (node (node (lf 82814444134824463330082835) (lf 94905178124558541550665770) (lf 1013431976714764496) (lf 1105999)) (node (lf 121508719730837) (lf 532529) (lf 16980484269) (lf 102266124582956)) (node (lf 56628003266595) (lf 15906480269) (lf 1024065) (lf 15301640259)) (node (lf 11745452199) (lf 1008925627905638600) (lf 3473749) (lf 11745452199)))) (node (node (node (lf 1630343) (lf 12953460905) (lf 139103322218715) (lf 3424615)) (node (lf 47832447000599) (lf 106115557187757) (lf 128108474179749) (lf 105563317338136)) (node (lf 123705863954589) (lf 125908377215173) (lf 16040927409) (lf 117659824472116)) (node (lf 97318121824421) (lf 14027399313) (lf 3293455) (lf 16913129596))) (node (node (lf 112711552868493) (lf 12148048020) (lf 9298167940976811344028) (lf 3449251)) (node (lf 119307817394327) (lf 139100905971869) (lf 15638241481) (lf 102265050841116)) (node (lf 2886000675) (lf 128106595131529) (lf 8523833403) (lf 126456051843126)) (node (lf 1053937981860438178) (lf 120960776315076) (lf 3424565) (lf 139653010145376))) (node (node (lf 927837191354318982) (lf 4362526761) (lf 6510338081) (lf 10470088732)) (node (lf 15944730714125) (lf 140200686117023) (lf 68726792429645) (lf 109962437656616)) (node (lf 95119098552483) (lf 128657491869900) (lf 14093884496544365527102) (lf 12885549120)) (node (lf 8707709976289488486564) (lf 122060287959190) (lf 3457353) (lf 8707709976289488486564))) (node (node (lf 15944596496389) (lf 104466222637226) (lf 1013430876934635680) (lf 14362001415)) (node (lf 8117414157133615939724) (lf 106115557105825) (lf 9298226494919463764140) (lf 13892943916)) (node (lf 100616656707747) (lf 909391) (lf 3227907) (lf 13893173320)) (node (lf 16040452263) (lf 1794139) (lf 3408215) (lf 16040452263))))) (node (node (node (node (lf 1335431) (lf 11879702701) (lf 14832853147) (lf 3318163)) (node (lf 46732801187861) (lf 35738222026797) (lf 1892515) (lf 15436144742)) (node (lf 14966595743) (lf 106115489988768) (lf 17114718443) (lf 126455380754476)) (node (lf 100617059360931) (lf 1712209) (lf 3449251) (lf 139651399532616))) (node (node (lf 79790579942186610048679940) (lf 3959857203) (lf 123709890928845) (lf 3162479)) (node (lf 118209782210711) (lf 103916399599773) (lf 196819494158374) (lf 116558433779736)) (node (lf 123705863938201) (lf 56630687899719) (lf 130857723298000) (lf 139650057355316)) (node (lf 128104447385737) (lf 5704933395) (lf 3440925) (lf 125358553464916))) (node (node (lf 647185) (lf 3691307031) (lf 140202833862875) (lf 3441021)) (node (lf 972861642219094152) (lf 1564735) (lf 7449976939) (lf 117658213859356)) (node (lf 11476983971) (lf 8560262142083443753096) (lf 8389501021) (lf 12482895930)) (node (lf 59927477723173) (lf 990910679573102740) (lf 3408183) (lf 139653412798566))) (node (node (lf 10805715085) (lf 434217) (lf 123710025179345) (lf 12080701492)) (node (lf 85837127663780156267462668) (lf 140200551833775) (lf 16980484331) (lf 123156577386536)) (node (lf 99517413531813) (lf 15906513101) (lf 140203706269886) (lf 125357211287616)) (node (lf 4228243495) (lf 123709622509769) (lf 3440973) (lf 4228243495)))) (node (node (node (lf 73735) (lf 106114751766697) (lf 51133398294557) (lf 3391845)) (node (lf 117110136348821) (lf 68723570860077) (lf 59930162274341) (lf 17046757502)) (node (lf 12819095703) (lf 1613893) (lf 17114718383) (lf 102266661453876)) (node (lf 8486322024707295297670) (lf 12396644407632502292496) (lf 3547567) (lf 14362992726))) (node (node (lf 110512261243017) (lf 1482805) (lf 123709890863261) (lf 3342703)) (node (lf 1253401) (lf 106115557138589) (lf 15503777959) (lf 126454038577176)) (node (lf 106113677861009) (lf 1646665) (lf 129757943038128) (lf 109963377180726)) (node (lf 1044931881915957384) (lf 46734814781461) (lf 3506467) (lf 123159664394326))) (node (node (lf 1302673) (lf 12752183462) (lf 140202833862815) (lf 3383707)) (node (lf 32437539397651) (lf 106115691405487) (lf 1941739) (lf 139648446742556)) (node (lf 55528357404707) (lf 12175328519692063703106) (lf 16980476092) (lf 123157785346106)) (node (lf 90673421238059478307651596) (lf 1540282755446358038) (lf 3440955) (lf 90673421238059478307651596))) (node (node (lf 11879587985) (lf 335897) (lf 123709890961569) (lf 12885426183)) (node (lf 88521223348365) (lf 9371806279240076607646) (lf 15906676941) (lf 139649252048936)) (node (lf 1026919682631049378) (lf 13758931085) (lf 1040481) (lf 14227767363)) (node (lf 11879702695) (lf 123709622493337) (lf 3375445) (lf 11879702695)))) (node (node (node (lf 1122439) (lf 12953460909) (lf 68725718556701) (lf 3539301)) (node (lf 1237015) (lf 68723570810909) (lf 195719848296484) (lf 98966247473176)) (node (lf 1318945) (lf 55531042086981) (lf 16040960209) (lf 12080242740)) (node (lf 3288670247) (lf 14027432081) (lf 3162383) (lf 15302516836))) (node (node (lf 24740957888517) (lf 103366241058964) (lf 139103053652125) (lf 3424627)) (node (lf 84122774184073) (lf 139101174472861) (lf 15638257865) (lf 94568469331996)) (node (lf 7084274890716363292816) (lf 1477224663142137864) (lf 203417839091762) (lf 117659958689846)) (node (lf 58827831877675) (lf 1531274456545656852) (lf 3326247) (lf 125359358771296))) (node (node (lf 1433759) (lf 104465886920854) (lf 8265145767599913156766) (lf 3506559)) (node (lf 102265185861787) (lf 106115691372703) (lf 1941613) (lf 102265856147496)) (node (lf 55528894341157) (lf 1794255) (lf 2089087) (lf 139650460008506)) (node (lf 130304812884133) (lf 122610110881943) (lf 3375433) (lf 130304812884133))) (node (node (lf 1220629) (lf 94905178124558541550665754) (lf 1013431976714764448) (lf 1695879)) (node (lf 121508719730829) (lf 532513) (lf 15906480301) (lf 105564659515436)) (node (lf 56628540137507) (lf 663631) (lf 794689) (lf 16912449603)) (node (lf 12819226795) (lf 977398781112287384) (lf 3490133) (lf 12819226795)))) (node (node (node (lf 1122313) (lf 11879653521) (lf 123709890977949) (lf 3457383)) (node (lf 47832446984211) (lf 139101174472891) (lf 130307497435301) (lf 10201096216)) (node (lf 106113677910169) (lf 125908377247941) (lf 16040730801) (lf 123157382692916)) (node (lf 92919941079177) (lf 15101206673) (lf 3326223) (lf 17046683727))) (node (node (lf 112711552966797) (lf 103366241058964) (lf 9298154428528259072156) (lf 3187075)) (node (lf 119307280507017) (lf 139100905906333) (lf 15638241449) (lf 105563585773596)) (node (lf 10699336765825203077155) (lf 8560262142083443769540) (lf 8255266875) (lf 138550679928886)) (node (lf 1053944579064422562) (lf 990910679573102740) (lf 3473717) (lf 126459138850916))) (node (node (lf 1187857) (lf 532535) (lf 12986944728738600452128) (lf 11274616839)) (node (lf 51129237069837) (lf 105015911309487) (lf 68726792429613) (lf 11274936360)) (node (lf 99517145063587) (lf 1679437) (lf 140203773386943) (lf 13893107776)) (node (lf 8707655931444491223180) (lf 118761685827734) (lf 3490121) (lf 8707655931444491223180))) (node (node (lf 29139004497941) (lf 104466222637210) (lf 1892581) (lf 14362402902)) (node (lf 6375596055) (lf 106115624304816) (lf 1957999) (lf 116559775957036)) (node (lf 127004935774371) (lf 1712335) (lf 3252619) (lf 116561655005256)) (node (lf 16040583343) (lf 6241869907) (lf 3424599) (lf 16040583343))))) (node (node (node (node (lf 1327238) (lf 106114751783081) (lf 14967070875) (lf 3408225)) (node (lf 99516339658901) (lf 68723839311931) (lf 1925283) (lf 16912449543)) (node (lf 10671579287) (lf 565315) (lf 16040943791) (lf 138550008840236)) (node (lf 127005875298467) (lf 53331750395977) (lf 3490053) (lf 14227767375))) (node (node (lf 92919001391241) (lf 3959873587) (lf 139103322218709) (lf 3211631)) (node (lf 819742003801809030) (lf 139100906021037) (lf 1612349146650951718) (lf 117657945423896)) (node (lf 106113677893777) (lf 963883583378350214) (lf 130857723297968) (lf 102266795671606)) (node (lf 792726454291169416) (lf 6107619411) (lf 3522845) (lf 126458065109076))) (node (node (lf 647199) (lf 11437260579116744491030) (lf 123710025195679) (lf 3473789)) (node (lf 972865490711134344) (lf 69823216705591) (lf 7315742763) (lf 123155772080156)) (node (lf 1368227) (lf 647245) (lf 14020088513050138345532) (lf 13893058618)) (node (lf 59926403915789) (lf 1761367) (lf 3309881) (lf 139654889193596))) (node (node (lf 10805715081) (lf 434201) (lf 123710025179297) (lf 12214255623)) (node (lf 85837127663781805736230924) (lf 140200551833759) (lf 15906726061) (lf 125355600674856)) (node (lf 125906229469349) (lf 14027432077) (lf 140203706269886) (lf 126456722931776)) (node (lf 7449468967) (lf 123709622509721) (lf 3178833) (lf 7449468967)))) (node (node (node (lf 188423) (lf 97318390276241) (lf 53332555767837) (lf 3424613)) (node (lf 98966516727957) (lf 68723570860061) (lf 195720318328900) (lf 85772107743256)) (node (lf 14966579351) (lf 55530505183301) (lf 140203773485231) (lf 105565196386356)) (node (lf 1384489) (lf 14027432137) (lf 3178761) (lf 15033172047))) (node (node (lf 900803498022609030) (lf 3557187605) (lf 139103322218653) (lf 3482023)) (node (lf 1677910025) (lf 139101174472885) (lf 131407143297191) (lf 138548666662936)) (node (lf 123705863905425) (lf 1477224663142154308) (lf 1007699) (lf 12214460470)) (node (lf 1044931881915941000) (lf 1531274456545771588) (lf 3211559) (lf 126458199326806))) (node (node (lf 1433745) (lf 12752183446) (lf 140202699612375) (lf 3408255)) (node (lf 50031738724379) (lf 106115691405471) (lf 15906726059) (lf 94569274638376)) (node (lf 29140078370853) (lf 1695949) (lf 16980345020) (lf 125356808634426)) (node (lf 90673421238057828838834188) (lf 1540278906820018198) (lf 3522875) (lf 90673421238057828838834188))) (node (node (lf 14027071633) (lf 11511056562061215858712) (lf 123709890896033) (lf 12886007872)) (node (lf 103914386137229) (lf 1581121) (lf 15906676909) (lf 98967589650476)) (node (lf 1368103) (lf 15906611405) (lf 1040449) (lf 14362001475)) (node (lf 12819243183) (lf 119311307448473) (lf 3391829) (lf 12819243183)))) (node (node (node (lf 1237127) (lf 11879686289) (lf 68725718491165) (lf 3359079)) (node (lf 47830433718291) (lf 68723570745373) (lf 15906709733) (lf 100065759117336)) (node (lf 53328528777241) (lf 55531042021381) (lf 16040960177) (lf 13893009460)) (node (lf 3288670217) (lf 15101206729) (lf 3211535) (lf 15436734566))) (node (node (lf 42334217805837) (lf 12617949348) (lf 9298167940976811344076) (lf 3506547)) (node (lf 119307280507029) (lf 103915996946589) (lf 15638257833) (lf 98966515908636)) (node (lf 8265006124671624773776) (lf 128106595147913) (lf 8389615707) (lf 123157516910646)) (node (lf 102815948431523) (lf 121510599237781) (lf 3506473) (lf 126458870415456))) (node (node (lf 1695903) (lf 4362526773) (lf 9371950412022486253726) (lf 10200743943)) (node (lf 119857371906203) (lf 140200686117047) (lf 59930565189677) (lf 105564391079976)) (node (lf 55528357404677) (lf 1925327) (lf 8523735135) (lf 12885450816)) (node (lf 130304812884109) (lf 122060287959238) (lf 3408201) (lf 130304812884109))) (node (node (lf 15944596496403) (lf 94905178124558541550600218) (lf 1013431976714698912) (lf 14227767303)) (node (lf 8117288054694580748428) (lf 106115691421873) (lf 139104127590605) (lf 109962706092076)) (node (lf 56628540203047) (lf 647239) (lf 3162371) (lf 17046683715)) (node (lf 16040452267) (lf 1008925627905540248) (lf 3539285) (lf 16040452267)))) (node (node (node (lf 40133315338245) (lf 12953460881) (lf 139103053766869) (lf 3506535)) (node (lf 100615985504407) (lf 103916399665325) (lf 1892455) (lf 109961363914776)) (node (lf 123705863954585) (lf 125358017413317) (lf 15906709713) (lf 125356405981236)) (node (lf 128104447402149) (lf 8265082710607389065360) (lf 3522835) (lf 17047347326))) (node (node (lf 112160656195725) (lf 1499191) (lf 9298167940976408625308) (lf 3219847)) (node (lf 88520954912905) (lf 7084401006900703232156) (lf 15638012073) (lf 109961632350236)) (node (lf 11208532131) (lf 7969930299079227113608) (lf 8255135803) (lf 139650191573046)) (node (lf 1417261) (lf 120960776315028) (lf 3506485) (lf 138553766936676))) (node (node (lf 3288473609) (lf 450601) (lf 123710025212121) (lf 11275395112)) (node (lf 51129237020685) (lf 140200551866551) (lf 59930162339885) (lf 13892911144)) (node (lf 125905424130211) (lf 100344827939109294114897932) (lf 17114710238) (lf 116561118134336)) (node (lf 8707709976289488486540) (lf 122060220711062) (lf 3195211) (lf 8707709976289488486540))) (node (node (lf 46731190542357) (lf 103366643761306) (lf 1925349) (lf 15033171975)) (node (lf 10805829787) (lf 106115624304800) (lf 69826438324327) (lf 117659287601196)) (node (lf 100617059377319) (lf 1695943) (lf 3293443) (lf 123158724870216)) (node (lf 1450033) (lf 6241869851) (lf 3473751) (lf 1450033))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24be12c82650da5053e0aa814f0dcd24ae43e88be923704c41f88479089a22d400a801b068524562dd89151256246c496c2650dad246e1d5822d03e30b5c09882ff0606158c2b0846108be07c448d8069019203cc049492b8b7624a613382650d2116ee48a82670b7624a434d86590d460b5c2b18463089a0c0c41fc219107d24a6494813105ae231418182070ac6118422f891a915f0f9c45749298cde1d740df892908c604bc49549298eba19bc494840b0bf211ac22f892b043a24941b8855f0a0a0d6c20e8042925724842b14929804e2484493c8550499248617282e700b517e6337875d0192031c03a80950146027c3b083a1076217b432685f9079a110423c839d00b60b942b148af889222ba48dc4790702113402d8017002a031a2ddc91504ce06fc2a0822d1202086c490892302620c0c18282d1058610b407a892512360e0c1ab85290b7613ea492c02700e1248e12c86969243086c2a0822d06fa0e7423784611236196448fc87d0ac5246e181830505a20b6416d82c300b603cc48d47d986a61f6248ac57112292476173890e8b77086c18280f30b76246e00b8015018116ee10d84bd12320c0c16b82d908fa16ea48cc38306fa14aa48bc3a1079d2036127824d002e203248ac2670ec61aa448982650dc9244e3c88681122610fe12c8736887710fc1a8843a92270b5c4628911849a05fc02d890f813e093a486c18304a5242e0c18250921311f423f8510920f134c0dd4905843a240e01581ac8aef18f42bb80029203096439448ff812a0f3a2f1c4f10a9502fe03380bf005d0d362f1834c91fb107c204484984a2093c0fc884891f705fc12648f9897a1f0247bc2ad046923d61d083110766213c24748f38a5e0ec2478c16f04a123be188848e91db151c45183b0901705ec40548eb864a1292474c2130406016a323c5a3091d184625084fd0a51168e32386108b1b16342d148e7864a1282472c08b047118360c1824c8b07160c30648e382ce08da442c095110917862f0834c8c630e841d985f58bea17b4326863091c3028c1ee48df881e236a46ec311105d236e18883b491b3028c12748d7843614b246ac0b9034d234e25f852c91a305ec12648cf8ae21eea3ffc11f0ffd233605182508c1b183424848cb883e0f0a464c64d0bf109f6165827c918f101406b48c5825a086418148c380da016a18ec31d07752306284852b116a0b6c45fc44d0ac922ee28288ba917b048409988689177139429248b9813e016a45bc485000d22d610f820b00b522ce278835a91630e7423c48af81460f6a456c06d03e2016a455c10901a91316262848e91530e841e640618662018419748a78a7609ca452c50d041214aa451c6450be318ec2f848a182620c1244fc1b704f5227604882388bbf177c1a64877811a21da44dc4d50a950a16142875291331ee41488700912f0b84171805a912b11242b14893836e09fa428c08910ed0b36166885090e703fc43948918ade1b32439c27d04fe040c439488f810e08e2446c42f0a9d222e15d854e911315c4365488790da0c82442c2c5049d220e2198881856a153a43fc39707e211ea43ec2d905b6016a43dc1ad027e06ba43cc2cb049d21de21983be90eb121c1ad4801900208c2439c1f500b521c6159854e86d30da4190486f8816152a436c36b06d2152a435c165103d21a6286805a90cf13ac2a548658a121582431c20900b521863f684a490bf059410881ae90bb1fb424a45a58be218ec2d2485b85ae093a410c1651041191e317864690b312543b2485785ae158242ac17b000d1f963f2849490a707640ed8373007d2146167805a909f184431785f2908b05fc422484d82f6092a425c1ef1093040c02d484782f60942422c2d30495210e04980c09083081c0bf81ac8b4f16342d3483f840e016a41ec6430c1920ee33287e8907306bc0d6813f02d920de0ae8236906b0a5c145875290670abc11b4831856620b2417c3a1076520b6279854c90570dac29648298cde1f52413c20d02ca069a412c21104361bd2411c665000d1986330800690430aac11b481f857208da40ec66f000d206e33887d48c1f18ec30748198cd6001a40bc2af0a9d0f1604583c4902b1b5c09886e49027086c29548118216035a407c369063d203609f80068b2f012c1a685970c7e177a405c24d04a20434054480989d61532403c4410ac5186e31d861a8c97193432540a7820e029a2fec63b0bf92016216841d06b517062c685c090070b5c2b148018b1216fa3ffc12f00b51ff616b85ba8ff70dc402147f98c6214d23fbc7f70605167610d811d0605160602585810b391fde08e812d00b51fd6090813300b516ee16d821b00b6009c2dd45f5874214d22c4c5890be905060f081df028206f23f9c419084a0d6a035c16700d51fc61ce84768fdf0354204417182a205c424884a30fdb182c3f5c64d0c2d170e32685c28fd31204003406b897a08740d7806b0a591f9e0a184888afb000c02585790c7e165a2bdc0030afa15ea3f2c5bd0fc718bc30845ef8c8617ba3f0c04d009e0ba23efc003069a15ec31c85e08fbb109c2a547db855e15323ecc359087916ee0d681af027e06322c2c5850b751f5e28685608fab057400347d3896e060c0d647d18e861d3c3a487cf86220eba3e6c141000d0c6e18d83ba8f9719a43e4c25d0cdd) (ReplayFast.packedGroup 6 0x64c25249bd824e26ee10c830493730abc11c49b787420ec41e589b58bde17ea4d9c48f109f213c1d749b1820a115a4d7c163046d203e40783be935b21b418f49ab8e4e14e439e49a98b3e19124d3c1f3028a06ea431c21d10c525164a28302934b0c7c1dd494f884a0e4423d48b98832111423a4671922a09341278189117115f626b8670872b0e9c1d487de8133026404b857c842f085c1ca894e9347143c2b049a182c218ba4cfc21505560c124cec4dd0ce1266e0b08638932b0aac4ca49998d6e0ac437744ed89da138c1ad447d88fa265e240893c932b0bfc182821310f9264e282855e82a70c5c0a98494932325b4243881c931f120430e498d855a0aac35a477386160c1c1d746838f261dcc341859692ef0c144bb82fe93170b5c12649898f360d6a4c3c78906b522ce27588b2930b13c44b648b38f2a22ca4c1c6ef09f213a444d409181b202424c0c13f049925fe15782bb0d7925f636f835a8ca7194c2d584a092f70c042f6415982b212524bcc3110fcb1f94118496f856625ba4bbc2d5116925d638381610c6d25ce066827892df0c1417f82d511d125b63ae835a92bb0af42a7468d8d1a0cc24a8c83d0bad24ee2f987e3092924e630a849491371c5c1ad4873849a094408680a88ffb1cc41ad468d8bae20f424a467d9136124233cc1b30b3119d637d88b28ce706c42be467182a2124232dc39d08f519361ce852c8c8700a41cd80708c7f032406083e3015518f60db862e8c770b643fe405380a621ca31cc681000d18de34480068c6b196400346338cd2001a317c679000d189633e80068c47196c003461d8d1a001a304c65f000d181633880068c0319d41ad45e58ce6001a2efc01b000d0cae1bf832a864f0dfc193432986fe0ca22e8c675000d16d62e885b48b2717442c9404b8c0a012a001c6050005164630285908b6318e42d845dd8c7e177a2bcc63f0af1162e31e858a8ba718f431240738ba601ca005c5d3001516e62e985b88b3f18ec2cf45d98c7617622cdc6430b35165632185948b97190c2e5457f8c1215fa2edc6090c0116b630485dc8b5718bc30e45a98c5e176a2ccc64d0b3114d631b85348b3f18d429a459b8c6614d2264c62309910d7e2f2835e827b16b409e45998b5204f22cac5ab027901ce2cf80728097166c025458b8b2a012a2c3c5990095002e2c5800a8aff161c00540038afe000a48dc3971235249e48c893890e7015c4394905897e2412281c13110fd05e60088178804b0dec281400d801a00921c6c375071924261c189088acf0b7c2b348ad870622b2018c015006100be00a802e873f0df41cf40a9802e02a2055c0170155062e00c818a831b00640c644578702115a22ac38108a914461c18510920f07dc48340bf802a02fa463c0e9118d029e00b80a6919f0b5c181484b889211d2402c2d70acd15e62bc80028b9f174c2e745c98c9a17223fcc06d10951f6622285628b7711dc21fc51d0ac910ee10b820500b50c0632687f883e319bc0a1800681eb03d418082670d2603d421f83010dea16ec2a083ab087608b42b481f08b7716ec37d85690ae21c2438088cf100907c60f887088b770b5c4b04301887e0c042dd82150fb11ffe052824e8fb315041d5843b0fb2249c49d84630ac61ffa4a2c24d02fe1fd249dc7d9124e0c0a49bc4030ac5249e16b87ff8ad2099c35847d98a820eac49b8303045a0eac2a089370ffe254416b89150fb215a449d47ff802e005442147d98a820eac49b89510fb210ec01382d305ae0e743e98305124a14440eb85288b7716ec49645f98a1a14a22ddc43f0b7619bc49345bb92de0c042a083ab12a210ec21f82670d3617e42dd892c8bf319bc3ff82e5128916ee2a083010cde0eac4a8843f12da16ec027804d05d615041d58301087610fc01386bd010a102c3e985f90ece117c1f883e70eb21d842af83a1064a13f41d885ed0c2f193430b84a08b7710fc16f894486030c044ae85ba92e3028c1ec495b802e006412545bb86021d74402895b0b7625be10b866f0eba10fc4b6c9211289259e01680c88b7716ec180875d100a256e2b4876b119f14142b045bb860210fc3ae88050cde25144ad8920860316ec4b38215060110de28484b0860310fc2dd82b10ae215a418082d70f750c062a083ab086e0c040938119119e25ae3eb805a92d30d8c1b7852892cf15c4340443f81ea10fc4b2c2590de1258e10f839d0a5125862b48708887f10fc1d585410ad224044ae895104b219a439f8947042a24bc4a68305060621f416c839d124a009c0e981d7034e06bc29484a9028e06324afc2590e61257610a82b102560c124adc39d12912566168856492af0b4413d443f8ae210fa4aac5090a4d254e1c0837d08f125461a78355087910de1a78355086d253e27a8528929b096413386969297036421e49498a0a139c294494788c604cc3fa887d0a1a15922ddc5710ec50eb61d6849481eb099c2dd80f5128b15a43b54943836a09ca4a0c3a1076124fe04a88a8927b1a1400340f5837e150411685710ad21eec3cf868d0d6204c413286ed04360c1418180f504b21cfa3fdc7fb124903d610d813105960b4c16a82c300b603d41ce89249277099437649398a5614b41b784cb06b524de0918131087524d604a80c09267043402d493188060f5a48ac2d505a6016a2ddc5bb122a)) (q (ReplayFast.packedGroup 6 0x22f627a84e713110c3e20f854a860f12dc45e4099860e0c3a007c00f01310e5618583949093282c424480b800a202a521c2e713a519e611486788ceb13cc33a4053809a014a515c26d145526664c6899886571bec1ad401b80360caa194c01b065105160a2818a940310545004a41855e20224eac40308ad0ece1d08325062212944ea83b2947f0c941d08311092a182c30988c90b5a16241e783310766025400e8075018928f6180860a9477135c0124a3989d215322d1c5a30a8d28de151854e946b013401380ab018d0566189815894671e7c1ad4a31906e1872517c311076528b626a89ce9457099c368432780360c9a514c04f005e2102513c9150ffe016a512c2b5086a1542511c26704c21c2a50ec07f11bd25164a28a1c9443234431a438b87160cd250fc24509490c3e18783130fbd287601781aa94370944086824c94330c443234a17844e05d40d9814d094a165430c4a15879e14d62ed853482330c1417e82d90231284e1d0841500fe23b2508c0af07a1215642a8250941f176c3094a0d906e18da323c6470a8d203e40783c09417005c00c8250941305fc172824c940f01d4502c14b0475280e4688822940314e447649e593ca094242ac01910a927fe08080a893fb01d411d49fb82ba18d24fcc829046d27de0ae862493eb057433049f382ba18724f8c15d0c65279e4f3824c93df057431c49ed86820dac19049eb85960bf24f4c15d0c6d1f5e16c87d693cf05ec31b49e582f6208a4f0c4cb0a21277e01681ae93b700ac0d749d9820e02a24cac18704a125ae01880c6928f10544a04945835201a40d5407d810a01f435246c18d820d6a495c3e1084e2692461c0ff118521a63aa828f0d99206614582748e870e0c1c0855e8cd70b5c17e439384c61d044a283930e9a15b43aa821b0e8e19ac12c82670e4e1a6416b88cf10ae04b43a147d182de069a129c09f04a51d2e05183e307b91d0e2ce8868872724ac131874104ce1a6409882590e4e251406c822d09161d1c335896f0de61d0c09887470cd62064181839312291d0e0aa82670d320f9c1f883ed0e961d0c3a4831112761f421c9c0270192024c213847b07320e4c4d248198e8e19ac10c8207122a016c04f8818925724ac3a9494584ca1b52495c29509d9247e28288569033213440c491b813e031a460c0c90202031245ec183035a0324062810110c51fde27687528feb13cc15f47d1810a237208cc12702311d3e10d81a88233046402d464d89ca15322fcc1230609146e16b82ff05fa274c45644ed8e8e19ac2b885730ad21d343a0875509da135428d85f9043622d436a826d04be1a6448787268bf30c0c45e87f508d217e228dc4d50e821d1c33582d705b60b6443e8727116a1fd41ce864d0a5214142ae87f10a361d2407a870d0e8e19ac12f89950daa1bcc25e89da8a371d1c3f944ed8ad21d542b987410ae21d343a7874909da1d4428d886489db1d3c3a485690eaa15cc3a085710e9a1d1c335849f0fa2146c276850d0fea0c0c10d88b50a3a1b54226847904da0fb434c44ed8a36159428d87470cd6113445a830302621fd4234869909da14ac13084c111f61c9a28dc7470cd60b5c16c887d0e4e1fd412f826104b21b5434c870d07da009c04580c889db1d1c33587f709da149428d852889db1d1c27647f7888a10642b289d908ed1f4633587470ae21d342b987410ad21d543a7874907d60e5c3e8850308e611ec34c844d0fea22d4286852b097e277a3e8c5710e9a0e5c3a7874907d619ac3a385730e8215a43aa84250832251c1ad84790a0a113445a8927097e1b5442b89e48e9f15a43aa85730e8215c43a687470cd61f4410f887d0e9e22543a5474f8ae21d342b987410ad21d543a787d10e8e19ac45a8121089a087c43e85650a3a086c36a87f708f20eac1e383f504be247439347f78e8e086c36a891b04da1a623e8c74f0ad21d542b987410ae21d343e8844d0e8e19ac3fb852b0a1a15744a247f78e8e19ac1ce887d12d51f463a785690eaa15cc3a085710e9a1d1c335892b0fa20e7448f47d1875615a43aa85730e8215c43a687470cd62304295850d0fea11e43fb82d70e4e278431d87d093c3098434c47f78fee22541fa492b8e9e15a43aa85730e8215c43a687470cd60e5c295850d0fea11e41f8869912560b5c13087268e9f15a43aa85730e8215c43a687470cd6146c3a78743097e1b544f082d713cb097c39349e3907a26724f0c66b0e8e15c43a685730e8215a43aa851b0e9e1d0c25f86d504da0c0c0988698928b1fd4181492b8e8e19ac45e451b843e22d428d892a8e9f15c43a685730e82251434c81310ad21d5418288cf0e4e278c38682ad0d7610543a787d184be1b523a7c32d075612f43a788ef0c26183c2c4864513c21f424f1c5730e8215c43a681310ad21d5446782590e4d27862978546928b15a43aa85730e8215c43a6894513bf09b436a48bd860622f42b249458e8e19ac10d82610e4e0b5c4a249dd8422149a4edc4dd0e9d16863f185a093b30b643fa4951891e254419749d78bde0eba4eac5ab0be5274e080824e93a3022c11d49cf861a123a2a9c4f90aa5273604583be93970e841e549c9865e12843f585d4938f107c1df49c589e60ae615c854c93870aec2a649c1883e153a4dfc36f0a9d064e2fd85ff107a16a42d584950662) (q (ReplayFast.packedGroup 6 0x13fe215854a899313fc2644a8985de2a22545c25d0e792a26536825d0da52a1e01380c891e31fac47884a4950b104c18a83ae95070f9c4b84a81812a0e0253fc3a1044107de0fb89f582ca27d20fbc1f70d9d29f6126813f0c7129ee13586ae92eb25d411b41f782c218220a0c1f7028129e650d8743034d17ae0fb851083cb079425145938b2617aa53bc5ad0665287e04980c2942b0c942cd8a150c32287a3cdc64d137e1e6a53ac8370c5d034615480d094e713941ad499b933608da4c8c41f08622642535c4f114d50a1e38382870de529c621187f894df13944c347dd893e1f72430c41f10c129b613480f984be1ca2068c0d101f129ae272897c94d315c43754a678e060c4437b480f862212523eac8e10f650cde19b8328818b0314016808b0476059c40740c58116031411d80170fa929963a1821d013e0e0448d4a639152298a3a5c0a3108e1d2a531c3d1064a1df2530c08b101d1e5e20f879694bf15c43e14a5d8146296e06280c300ce0e0252cc47f06b5295e0ad81a70402083c02d4a5590f618e2526c5790b5e05e2513c15d0c5d27760b389fc90a7256c429824a90ab028c42a49ad89021ed20b1c1630c71213e18881f3909e12520c9c311032505160f98144930b14ec112830092ef10d45194897802a225a07cc42301f125be20780851281257e4af876b0ada1d8a4afc5750ade1eea152c2a50c5d2566044862e92a7098c13486d0926701340818031018102f60c18251143602f444f492185ae0f76462889c8663069c05a83dc801b0cc4030800c88a7114c2b1491982aa1c023a5c5df0e9524562b886ae922315cc35748e98ae21da246dc48306b5114e229805a918f04b408e805a9187028c43c48b5896e2772459c0c301920284013805a91430a9c2a6489f8e861f4a44eca0b0c7610ea44bc02900b5223e3b38485103922362b987c2886f12dc21b487d8aea1d9a431c5750ebd2186218835a86330c641ad485382fe016a424c2b5111920fe2b887c6900b15d42b987b88ff313944c247f38a1a016a3eec32907ad146e42b8a0b0a351e7e3d1842f0d851e6e211835a8f2f10c44b64795883e0d523c8c4270fba12641dd405180a224ca3c6c051107d046602881188f130144526477b80a21fca152c05105491d7602888c28e8f0144513430780a20c1a338c0510ce11d0e02888628e6301444bb471780a225ba37dc05111d10d6e028835a8dbf014448a46a380a21fe231dc0511241174602888968acf014443e443b80a224421c1c05108750e06028884886ff014445a42cd80a20b321bec0510c75016e028805a86af1f14242861c86ab26b41dd434f8576223a053c0a707bd095e016880e847b00bc0d34221864a0f2a06bc0d901ad06ee04388f680af0c940c983ca80a306ec028837d07061d7402b86df043614a20ecc1650469015e02b875c837b0a742a64059855e227202bc2650e2e06f43ed805180a2125c02b81bb0eb9015e3ca805709aa016402b81bd8f36076412b405180ae06f4028879509aa0d5c1be834f070614ac10a84fb00b30d541a7826d04ca1a8c38b82af047201d404580870f12016421c881680b308f41f883e70ef623d43c6405180ae063c02c805106fa0e0c3ae85730a561e6c2798220837b015c0c7805900a213bc275879b037a0e041c185690f3e159416b825784be1cc211ec13112a506f6110891882930c9443088ee80af015c1aa84f3117a1b7c0a481d90e6206f42b9875d0556096438b41bd84b2097438b875d02ca29520a4c05706aa13cc45e86df029206f438b895f03b30e041c185730ad21d74402879e837b08441c1837d0a56067c02885730eba0aac11a899f03b203b442940578dbe015c0b786fb09aa0dfc1ab837d07020d3c1c181bb0eba086c0de852b0f2a13ec25b84bf033e1e5c3bd88330e2e0554248860b0fd61294192825904ce1e3439886a301460f7a0ddc7430375015e37d805706ae0d3c27d84810ba106de25e81670e9d015e0a4835506ae22cc0db823d00b2015c12b87310e860bac12642578eba016402b8381070608fc1748565037508f63a384d506aa0d5c1a78383043608f414182b5055e15243608717044a055424886150b8208c4133825900ea021435187310f12215c3cf856d077e0fb43c8423d84ae08f438b42578706096413387310d46215c450879f0ada1e4211ec8370ba106de26a8257047a1c5c13f81b702ba174211ec15506aa0d5c1be8381069e0e0c24886130b1208f43ae881312b212fc3cf877b0ada1e4444f86c10a9e102c2138789010a236a12bc29d05461d7438b823d847a095c398423d87020e0c2b381bb8ade1e7a0dbc057047a231c2a7414980b20d5c0db8149037506f625e821b123106de0de81b70ba106f602c8357029206f252ac74f046a209c25f80bf133d227e095842f08ed16de2c485b6912703d43af487584d2099438742a5854a227c43a80051126042421d4893836e0a9413f487590ea06dc152814303b121d6449803d10e926fe4df854c94a7107c21887fc91270a9406888929497292c11b43658a560d9429346338c661ff2528c4e50aa1293e2828564917f141445f462b809618aa526c30505fe087c43e4a1989ba2862319c4870c65292e0a18632949315c439e4a4789ca1ff2499c015060a0bfc0f780691265291622483e708e9) (ReplayFast.packedGroup 6 0x1d9c35683dd0f6e1ba4281878111ba27842fb8751043617043e782308dd30f743db89970f7a1dec3d787f10f4e10fc390815515c61d9c205842f12821b242fb826505261704374823104361f3a3f8c7f107ba1edc21386ad07da2b8c3b3850306a91fc635683dd0f6e0fb421f872115c61d9c0988ae68ef7265c1ee87b70d5a2b8c3b3813107ce1fc43d3877b0d5a0f743db83e715c61d9c098842708f62b441b0887f12551fc635683dd0f6e0f9c21f872115c61d9c098884b112a11e41cb832915061fc244ac3dd0f6e1ab4571876702621a142258ade9097212c3e18997112a155435683dd0f6e0f9c0df8ae30ece04c434288b108960dfc45c804f073a11ec010842b085e22fc3fd84c0917f010c32148b9887e1c8457187670d0a22e2458c43f0e420f743db86ad15c61d9c34288b111731b7c3f848958d5a0f743db83e715c61d9c34287c508922254458856690970f743db86ad15c61d9c098843f0e4215a407a8a450f891dee3e185690f8a1dec42547918f221ab41ee87b707da2b8c3b381310d0a15a43e288b9129e0d6c271850512c6149c2b388bf06fd1e4635683dd0f6e0fb45718767026210fc390879115cf1f0c2b487c51172253c1ad850510ae1fc23c8c6ad07ba1edc1f687908ea31ab4571876705060f743db8131087e1c84342830505fe1e3410682cf0e0a0a243a848b1825e22c2571c43f04c61c8254ec1fd0a212a461ee8a9d0f6d154e1ee87b7056628e42a98a908f9f10fc3908223044a1f3c39d4a919522153a51cc2b314712a9e46380bb1089084e18282ff04260b3252fc2cb04f50f761ee89e18dd210fc1328720927b0bfc182821f059922be20f867487bb10fc39083dd0fe3096439d44538ace114a2fcc2b50bf10f761ee86ac8f9f1f3c3a846ad8d5a10fc13387208edf0e6c02784bf0a56278446943dd8aea1d9c1ee82d70edd0f762ba876707ba1dba3e7c29d13d5057e0bd815e8cb70ad42a645bb87c60efa27fc3a10f9d10fe21f876709fe097439d443f94be1edc45786ad02622a9c14c8751055e1f0c1558705055a1b2414184ff0e761a143f887c515ce10fc1f687a70cb60bdc571893d0b752b8e22f85628cb710543c081310a720c0c32d8ae915c5196e342837d0cb52ba625e865b84be1ba221fc685154e0ab415588af0d5a297c3db8ae7026210fc226837f0606159c2ae839d0cb61fec295899709812b9e09883f10a0610fc226837f0606159c2ae864312d2010a3f8c7f1154d2b9620a8a1895c728643de4a5f954e0abc52f443f88f20e742b3843f060524f6233844d15bd22be27f82610e75223620f8a7290fb0c1417f82d50f1913fe553893d09fe21f43e282d7028e093243ec4ff0fe30abc57147d987c6022c52e476f8ada1f1227fc7670fb209ac3568ae710fa1edc342888d115e006c27f876f073a013409787f106b6139428289931176152c294845f0e8601a423f84c11593221c19f488d911a1d9a3ecc767111a2b9c564887d0f6e109c2a7854b054613c4266835b088a2b943ec4ae78f8a15bc3b34ae585ce035447e4aa7954e08da4adc17b12b62272571c5690f852b6e00e83348ef72b6c3bd436d86da0c8226dc4db13392b8618282fd025a0b32339c53b04ea229c06580cd0ce52b7e1bf83028b4704b418244db89ba168a1d3c33b07810e561d483a7072a026426d47ed91d61fb424846538ca6156a56ec89b090e208a1e9c3d3064d2b6e224899295b314e450c4a7194e21af249dc93b11b926a64d48546811f023c1df4ad7855e2b56494869495a715a43b44ad187c20eea567c35106b213ea3f8c44508361fc252bc17b14ad2b363b286f502a21b5a565c73704ba1d8a564ca0b000e0234563c14304750a1614287690dea0a343a04ac595822b0e36b826d0d352b0613582690d212afe0b384bd035d2af610d88cf02661dba55dc12f118e257a315c37b0c560092184c30906160f3a2ecc5d906652ae623f871e886f060c21b415f82be06a255bc15509212ad6289855e8ceb139433a461789fa185a559c07f128d234e1cd88d29563088c11287268c5b26fc3164aaf899a0d6a556c10305d12aae015834088a311442b1476f8c761dba0d2c1a500e1291e15d8a308d8313c436049b589e20d6a29ec53d060116662cc860a934f26fc523854c89ff13c427f4811881e03823f9c8dd136a29fa269c78b09a51dbe2b18561089a1fca33dc4071021134e3b7867b0b2d0a4626989a6850f08a40d988a6850b0a1c148828490bf12fc42f4aa9897e14aa42fc02d10bd2a9e0a1893c89c30c641dd44d9937e15342a784e5083e226a1a6c4e109b20d322c5c58b0bce0e32552ca0b1016001a551c7eb02de23aa550c4bf0e8621ea54fc18504952a7621388669537153c218841f0c5b19341ad40138026004425245b58b6a18b226dc4db091d20de3d880a30d5d207e41b862280f707dc40f400b80f60c4c0054a79941629e2499c10d1265295e0028a5694970ab45254a99855e20da0ecc2ab03b122f627988bc952f0db418f495b804e069a21dc95b0875228627988a0952b133424448ff874223742f688f1864a232447f88f095270c444a845538856154a548c41b06b524e641e88ee804314ac29684e50a21002e01a81570042002c49c4a8f897e1d0c4ed817f0351276e25f874313b6016a546c17b0351)))) (q (q (ReplayFast.packedGroup 6 0x26b40b18639100a1cdc3f480b9005a12fc43d821b0f71058e05c870109ba219438e816301161e8c04386c7082a01d40dd88050e6e1dfc12f83110dca0ed4451887e82c71c0405c81630f6a1374432871d03761ab445a887f081621f4458848b100a1cdc05c878f0cfe150c10d8899113e1d3415682270d8e105420b87a3078616ec1df830d0f5a22b445983ef0c16184c3bf85c90fd616b44758325048205dc197806104ea032c2c548b7825a2a1a45ac6450c1e219438e8a05092122ce05c821b0a8212dc284c4ad0a1122c63dc80b8915b102c05c821b113e0ab436384150f46273c1e1489f8e860bf4096856691330a643c4487f8172151c43f85390ae61d343b1889584361e2243fc0b90a8e14e42b9874d05321d8a356c8050fd21cda0b1c8650e3a058c11d41bb90fa219438e870101721504141828d052e22643a686c70ec606ec356895690fb1f3c05c48058172150440288650e3a21f411d80b90ad21eec16b8a7c90fb02e443e809f016615a43dd837f119d21f605c885b0f9d219605c88650f9d180621b8601005a0c9a432c2590e6e219413282630dca24843b1486584ce1aa2430c183120a1b7c306484b83d20092402c8050ec51f3e2b487ba8f731d8c2a088048a130dac284836509f51e9e04f896a8f370aac4cd427d816e094213dc11105fd02e63dc80b90e3a09f43b182af0f9e1e6c13e87630f721e9c05c871d055e09ec39b88498e2e01643e6c7cd0fe304741bf427b84f61fa612f86e48f9f09f43b180b90e3a205c3dc47a78f7202e438e827d0ec61dc61578a9a8ecf12b42af427d84f609a4372427b81721c744f780b90e3a09f413d8763047618e42b787bb0ee22274423895b004e02dc3b3477184f62b2a39dc4b7096109f613d876304d61aa213dc0b90e3a1ee454c863881731ee405c82630ec61f3c39d841f04b2099c13287370d521b9443387b50e02055420f867f0ee21e3c10d89210a9e152c441827d04f61eec14184d50d8e1d34248860b0c2a17242e0823100ea02044e387a706060b1436f805d0fcd11462b3845100b51f4e455856289c32184270473b8f7202e439d87d28fcf0a1c339473b8e7621823e9c5e314e6152a3e7c0b90f72098c3e7886110e21d8a3e7ca390ec51ef60138a570c711cee2438638817302e413187628173099c05c427d844a1d3413dc29d059609ec13e800513d607ac39d40b98f721aa413286e50f46086c48982590e6e1ef4462859d06061834429805b0f4e028c05c817f0f5a21040d384bd097e052c3da8a3f0efd1ef610d87cd0f961d3411285f90d8e021436f80270ce21a043bf87cf097a1ed418887bc8f9f086c36f802714a91f3638b82fd05a61d723e5c29d0f111f2636f83028f8b159c2b147c3813e016a3dec283056624643f24653864a245c50788ee859314ec16485010ca51ede17f81ed020201b402d47af84322492002c00510f91e9e0028aa6842700141094791800a24f2229c00508a51e360028aba8f1300145704781800a2a823bdc00513b51dbe0028a8e8ecf001453240bd800a02f2332c0050cc91d7600288c68ea300144594601800a18023a3c0050f19046600281188e8700143c4473b800a1d72398c0050e8d0c1e00283068a1700142854721800a1d0a38bc0050e611c1600287168df7001437d46df800a1b7a351c0050d4518ee002863a8ba300142e84567800a159a1c1c00507051ba600288ac86ff00141bf42cd800a0b32364c0050fd10df6002837c80b7001402d46ad800a1f32339c28b0ce51a2625f839b15551a161578304800f001400345858a1a0b642b24295882a021414a8685046216fc2c285890c8a23cc2a346858a6214cc476449f893e2a72340c49f0edd17ae24f85ea87bb236c1ee4437886e0f72338c7d307b9008624f80208cdf127c54a466992160f7205ec0bd07b90cde24f83368ccb22dc1ee465f932a0f72306c60d07b9196645a83dc8c03227c1ee4553921a0f720a2c49f02890c1e18383dc8a2321941ee450b8ce20f72284c95507b906260c483dc830306041ee44af895e0f720bec17d07b9061e0c383dc8a07142c1ee44a989520f72242c48507b9060e0c183dc86fb127c1be44b7896e0f72259c4b307b912e625c83dc8983127c26044b5896a0f720c5c49f0315063624f818c896312c41ee44ad8a120f72255c4ad07b9122625583dc8907127c3f3443f893e12221b5c48307b9006e24f801a8653127c2884017893e0ca200ac36b06de0eea002c43f04b2199400286890ae21a042b9866f087e005400b826104be196432f81310436154c060823306090066272854a800b10fc11f87cb000a13943344005800a140c30086390aea00643374601883610ac3004019800a140c21f8019002a1a14300841b080618e42b6861d0cd2097c32f821b156a06b2334c669087d1a16281843f06de19a612c87db0cc9140e28187c9087d140e21f88170a05154e00c80150436069a281c2590cc910fe505866887bb2b8c3b3843f0e0a0f742a987c2887f140c3e183dd95c61d9c1ee87b7087e1c8434286ac8a0710fc39085030dd21e9c04286c907ba1edc57188490ecd1ba637487c315221fc2374c7910fe1140e21f872107ba1edc57187670d0a140c3e186ad8ad21f1412c89e1157a1cea281c9970ef61ebc3f887a7087e1c843de815515c6) (ReplayFast.packedGroup 6 0x1cca1a3c7cd0e2d0cce17f830505aa1bea057c69304d61bd204dc3e707ad0126157821b05f9011605787990ae21c041bb837901361e1c02287ba808f048402d4045815e1e64199870107ba1de400b84b50eb6011436e826d04be1a8439783e712e101161a5804500920d1c1a4804701361e1c38086510d06186c38a837b06ee0dd40db821b02de2afc253801d0c1b29dc30f44b5815e15cc3cc43dd815e1e6425a83e5015e1e6425983dd0ace1b1a1eec3dd0ac61e72259c399026602e2229c44d0ac90f4e259816711c618340c182f7035109ee05c844d06fd026e04d80af0ae21e6204dc71d04f602bc3cc809b06671124363409b84f61e2c04d83ed07d60f4c350877904da1b7422980af0f3215a4130879d086e1cba04dc78b01361de419986648dcb04c4061409b815e1e6404d84b58ae61d6a04dc27b015e0dec1bb84b50942187c2ed86e50f3a11341bf809b0d42022c09880c90df30c0c014856681370de41bb83d1012a026c37c44b584f612d435686a104da098436e88610e5d1be642d872e8d5b0e5c0458131018611ec087841906fe249a269c42507750f7605786e484f71b241ee827b06960d241a38049008e011437c87790666005c1eb84d286671ab430f85db0b5a02bc3cc837906ee0dd42b983d10666114c3ad8095003a1a8409880c68df302bc1ee87930d5a1b943ce8619107a09ec2f28799072e11cc05c841906b614142b286a3129214ac37c84bf133a1b721eec27b0bca1cdc1cb83dd08e51cde13d85e5134a09ec2f280af0f3210641ad89930d8f15a43ce45e58722109423945d5873a159a13dc3ed0d4202bc3cc85730ad209843ad827b0f39114e1bc837706ea1b1c35685d50c3e0ccc2ed8a1087bb10641ee427b90061cba037c47500de11ca057c5e50eb6114c057827b0f7a15bc3ce83d98892264a13dc5e50eb6114c057827b089215bc3ce427b88a61cdc2f280af0cca186c38a847508e601bc1cb801707b2040413d8877077e022c09a427b88a61cdc23983970ef219941a58349068e012402380450f0e194413d47378bca1d6c22980af07ce1cda3dec4530f5f10ac3d64771885615422f2c4530cca186c38a82af0c9a1eba229c6650c361c5422985750eb62a642f244538aea1b7405786650c361c541bd875b055e15b43ce882d0fb61f5c40486f909aa114c3c98171043e19ac39740af815e1dc42ba875a8ee31ef43c386650c361dc438a47bd86ee0de433287bb8f161ef44e540af8cca1e2c30d8715015e1f2c3ad82af0f751f2e1bc83770fce1e1c1d083cb0bfe16ac3e547e78fce1fa2275c42709d611ca3f4c42708e6152c275c39709d60d523f3c3ed0e6d09ee2a584eb0d0502be057879d04f615bc3ad427b815e199430d8715055e153c20d846304f6115a057c78b015e1de41bc83770f96186430f883d0bb6272c3c383eb084e0c6c2a583bb145a1e4a3e7c3970a5902be2268665015e1ef62ff85ab0d5902be1ba86650f160ddc36385d5065e0c34199837907a21ef405786a08f971ab433247bd8cca1e2c30d871506f20ddc4e587870116232c22a83ed0f691eee3dd8131024204cc350837f04c20bf436f872e8f770c1438b821b0e5e097c36e47b9884e205a38ec71d0e291ed621383be8f5f153c4df87ad88360d6a3d1c4270a9d1e7e4d780068f37016c1bf85030a551e3e1f8813108f51e3614587e68023004452644e187d613823bfc10313a51d8e09687ae80f706fc03d4479809e1e3222cc4270f3d0fce22c83f287f311641fc413788b204da21cc45908710fde22c83f6873f11641cf445588b2115205cc479017111de23b80b888eb11d405c447388e602e223dc47b017104be09780b8826704cc05c411b823602e208fc11f0171048609080b88887110c05c441d883a02e220dc41b0171106620c80b888db11b405c4131826202e2233c46701710f861f080b887cf0f9c05c43e587ca02e21f8c3f10171119623280b888df11bc05c446b88d602e2238c47101710e761ce80b888d311a405c4399873202e21cbc3970171118e23180b888c3118405c444b889602e2226c44d0171111e22380b8888b111405c4449889202e21c8c3910171109621280b8885b10b405c442b885602e2214c4290171049609280b8825304a405c442f885e02e222fc45f01710fb61f680b8884f109c05c412b825602e21f5c3eb01711d3614e88948e8b01d44db473784d61a8238ec61b0e0312142f2465186f60ddc1ba83111391186e30d82630eb5186e356861b0ca20de41bd826504ce096436e86a10e5e086c490879d0dca15b43e580b90e8a04c429d8303058a156a372c5690f311b1e3f586ad86ee0dec25046a9830621ca33fc487000d185e13385bb84c61a6a107c6170a51058e10a889e817302e4372826504d21c743b1879b02c50806107820100b502e605c85ba8c731d740bf88d5108916ee2dd863902c6257c44e804d0f7902e631c85bb017224843e746398b76058c39b825915961c7410682ab017215a444f87ba8b771aa40b1826704d61c744108762882f083415582fc87ab12fc4ef424187aa10220b1c8b102c621f20ddc15d02fa12dc3a74163800e219438e81630d5206ec0ae8177082e05ec12044178436058c35481a70e9e12fc05f88cf0483098439b41bb82c61aa413686e482ef057411d41638c72)) (q (ReplayFast.packedGroup 6 0x109c1aa4597884e152a284c03b04c61c6227bc12900b5114e27b839487f3108c44543678f0e0dfa13fc40b08ed078614c871713d61dfc1bf403b8c5e00ea076c4450ecd00ee076803b0c7900f61bf82f708a500ee076803d03c21a9401d86e104be1ccc285821f025a233c2f0403b807600f40768541096e086c2b485090f550786130826d0e661b840c184b7144e1d3a076c27f01da09fc3d4803d03c20abc431427f8f5200f438082af0ebe15bc3d58767088a1eec2a5842b0b2d07862a787670a9a100c3dd40ed8ada1eaa024c121089602e201ec1e10d4a09b40f086a50dc200f413f83670ebe098439988cf05ae2824521804900b603b43d4436783c209ac352427f8dc20784352821b04d61d7a01ec6e10f5600f410d8714807b1b843d5856d007a1df43d584bf072e15bc14d852b0ebe132c24f827f00b1096e10e868083c3096c3d5856d03c1096e12d83670dc2097c48e873286cf078401e877d06ce086c4314367944e0f5212dc1e10ae207843d485750ebe0dfc157889e83c300f43be839703c21d7c2b787ab06ce047c097805b0a1a0fe4370825b0e6618ec2b043f9897e22921b3c1e10ebe15cc0f0875f0ade1eac01e877d072e0fc405c84490036113423d84030f5210ac3dd89870a0a14a40f78897159107be0f789a283c31de43d2803d0efa0fc41cb813108f602e420181e10dc2102c1b3837f089a17821b3c03b0dfa226418286730e91078625f821b124d00f60f087a1007a1ccc1b3875f04be1b8410d875b0f4e0fe41f3813106061e2c05c839d0f391e2e22485e08eb71d6c35247798f520abc380475b807a098439943f98ae200f439983670ebe097c3d386e086cf00f412e8732807b00f43af8573007a1d7c0f087a1065a005c3d483670f561cdc15d82a30eb6152c1fc87791326261c2ba842a8ef315d422443f98836100c49883df01460fe23adc7bb0a92113c3e984088e6f08dc2a6866b89ca120a1b3c715007b07843d08367007a1eaa1b3c85b014a0dfc33588cf055e1ea42b884490266161439841e1865a07841b387ab0e6e1d7c42d82d7012a09340b788eb0c3e176c4038a628e6f07841b387ab007609a413586e10d4a227410e80270aea15cc097839d0f5201c41a780430bd713c41cac42b0a950d9e38a81e1007b0d9c056856d0ad21ea41578717069600f21b3c6a50ade1d7c1a3827f855e1e320f0c73304be1b840f087ab0ade1d7c2b487a683c31ccc12f86e1064a09fc0f0431382ae0c4c24a427f82de1ccc3d2803b0dfa0974130875f0d4a086c3d3889f09ba0ab42b881310606159c1ce80270ec6069c0a5804309220dcc107860a83c31e9412f86e1064a00ec37e867711d6097413086210c321d7c35285cf107a086c3d3889f113213742b882830e9212440988539044e285c0ab8303142a0b144a1839483bf051c0c5405385fa0bfc029874683b70a64168805882d30b1417c82f7018e032404a82330fa2091a0b2c6df026600120a0c0cd019e160202cc2fd05fe04843a3403d85fe04ac02c403b8076135401e82b90f5100f63c5803c81db15c4099406582ca060c25b8211035100f639985730ebe0aac01d84d504be1b840b28417041a00f4182403b8f961ea431e803b0f961ea43ad82ab01da1b842b487ab02c609b4352403d83c2076c032803c81db0854155816503b207844cf806501da00fa01ec1030e6d00ee01d87cb0f520aac31e403b8f961ea43ad87cd007614a41b389a103c100ee1a9827f0f961ea43ad8141007a00ec36181df02d2076c3bc85eb0f2618f23bcc7cb0f9e1ea20b4c27f0e921f2c3d4828f0a72052c0b487a50ef21f3e25685e08ef30ca424885730c1e1d7c32287790822151a0efc50d0bc105060a081de8f9b085431e47cb85721d6e3ad84f30f511e2e2b487ab0c7a0aac28d475b8ad21eac2b8875b088a1cbc2b9875f0f161de2152c3e508e509fe13f87ab0ad222843d4427f84fe158c14f82a505a218f62b9875e854b20b43d4427f854a0a7c31e827e8f7b0e0c294467b824204cc02d42a5854a19ea3ddc4f114dd1c062a6854f137e139438047a78f520abc53a479d8ace17821a1c39706851e6e22483d68f330e7405c47938ae21de23c6c5690f5111c61ce84710f911e2e09982150606267c182871903ae099413382590dc21a9439987630dbd1de62b3877900b61e1e22685628ef308542868585088a1d6c29483911346261a3adc4f509ce261a39bc1f500b51cbe28a855e853712fc3e742138536084c17e8133059918be240862e8e3b11642a747158ade1d7a380c41b130d1b7605183808bbb263c2ee46a1809a1e9a2eec6a10ae209b435887c10ae61dac0988265068e1c9414182ab05320ab438487550d9a14e436e85dd072e11ec20584da8bbb1f0436e878515ca177236ec3ed07e21eac57287848d8f028c09880c700521b7c46c46a184be1cfa341c08b018519ce14186518a72136a30dc13302421e6a18dc419063517862b487aa89c3152c23984e5088613822eeca610f55165e1b589868b1711141ad4045808a1e321cac0450729161e0228672869b01141a64581808a1f7a25ac0450b1502660228098801f011400744a7808a165a1eec0450bb90dee0228580809701140254379808a17821bbc0450b0d04fe09f818a86eb0e4423d434b82661b7a1a4c6b9010a) (q (ReplayFast.packedGroup 6 0x151a200c50d0cf6011c2b3855d0f3100ce01a803307ff089c2c343fd87fa09d41ff840113510ff62e685c90b3e19041fe85468f67025442d47a584b61b7a3b6c3e107ad011e3b6804706050a26144878582aa1f923b6c133060511b623683028e93092c4ff83028cef0c0c17e812b058518e626e8a12820f041c204462585aa1b7c3a389028c2312fc39088388c03232c5674343897e0d0a2eec445083611da2d5c5dd0f8d15ae1f38a5c849309240fc805b112e18921c0c56f123a056613486ec816f15d433b8159016e1d2431c40b78cee05642ba812f004e1d2405b80c082b315d433b812f004e013441d83810ade1c94310871907421c7c1e386010e420e7400d807106da1a24389832501e202dc0608095079e194c2ff84d50b56184205bc0b713c903c6097802700e203240ac80f108f50e062ba856b0112208c3b68381013e02cc52b8677073a0fb410e815887031db42ba83ed0c720e04063476d804e19da2b5c57507da1db4013856a8efb15a4391476d8aea0fb4064812f0ad72274392856b0f6a1c8a1a1c02d07e20d0a3a4c09f004e295c41146778ade1c9431d8a0284ef033c06584a684e309c429882768c4321543104639804e189609780c68c43188400287610c4a18744fb82630e35188600287610ade1eca30ec95b043a2272302c6050e26001413187588c0b206c30e860502f629e230ec0050eb2009c44e856f0f09173e22b84030dbe0b2e1ce847a800b001c0a1800484a70b54129420782621c043cc86de82b31fec23d40ef82620fb40644005800a1f2c0bd862501de081c3e787c9018e15b41f340ef8f9605ec490861c800b081c3e787c9018201d43e5816f000a248433286390fa2093c17b81af02b203bc3c283b311f103be07781590f92081c002866512421f2c3e780c1018e18e43e8824f05ee1b7c1e3807502de11c449285cf05960ecc02182b30ad21e0a2e7c5cf01df081c00287cf0f9203040638639049e0bdc36f80ef08e21d8a2e7c7c9040e001449087cf018e18e412782f7035e1b7c1e38471097a15a449287bf0e0a010c165c3710f2505663e48207000a199449087cb0f9e030406386390fa20fb412782f7035e1b7c02e82cb058a05ec0b782830efa1eac01d876d0cee25643a484bd0e321b0c3d282250ad223ac3d486210c321c142e7883d0dfa05642c3c2870b0d1f263e58207004e06843e447d1805a0fc406346398c721f2a3e7c7cb02fe1f3a3e5c207000a1f2c3a382f704a518e60bd86388f9f027c12488c500b518e649087ce840f081c31c47cf8ada18723e6c40308a90e4e1c986ba8f97069c31c80270f911e6e1f0879a8f8304bc08f805a857f06fc15f45d18abe158c31d85d103fa2ab23ddc12f073202e23d3c47708ea0e5c1fa47a187d61e761cb847a8f270d441c884770222115a311c6b31532188a3c6c3f112cd1e2e04581770c451e1e2b486ca879b0ea404e83cc840f081c3ae477f82fa001a2fcc6d50d321d0435d821b0bf11de634a86d10e9a1c3a3bbc2a3055e1d023adc02d07de03223aac15d000d1d3e0da81b1094d1c06098830282cb086c0b282fc8cb71c2c52586b88c7b147c2a544d1862a160225ac75d01910d3e1a784e5096a270c39244b585ea0d3c272865a87a70e5c09283f108f50d3e1a783d311021daa1e9c34f1116098c392434f884625da17ac2630ed502f617a80bd04d61ac217ac76b069e1dac17a87c707a6078425a42f585ea1daa1e9c76b0d9a1d5443485710a7212d410d88210c7a1ecc1e9862f02660e74181852d0a5212dc268849e8c5f1b7c47d873087a718bc25a80bd07a60e7428f8a290e610f4e317821b096a02f438084bd08fe0f4c51483290a551c0625a87850e1215043e08ae50f5628c41f0861d11a20be423d8425090e13ea31ec3c7096a02f4405861c8c5f086c25a84bf10c20e5c14d852b0996127c47d83288c570f841df44b58e7e02f413086b0869f0ab451840bd817a1e141a785f30fc618ac25a885f0e1200b44c787c10c7a1a2c186848f09ba221c3e3434f817a1e14016834f061a18bc25a868b897e0e5c1a24681874a1602317c0bd0f0a18ae1f884b5907e0bd42ba876a869f12d4366862b0ed615cc1a787c68c57021c4f988f6896b18f43d5862f00ea20bc1da861d0f6610543e382f50ed6051c12e88cd0e7d0d5e26f84d70e9d02f631e87ab131e1f0405e876b05ea1f1c2b8821b02622264182899f0eaa0a0c15687090a722b9436642f5855e28c205ec98f0f8218f43d585730aea097417882f50f8e1cfc523886b14621b3438482a30eaa02f41ab862b09ae12d2315c7c10c56102c2a584e50d0205ec21f4681919a09443d980950ca518ae188832d002e23bc30985890c5512d6188832d0eee1a2c26a854b081610ac20d8a3306d612d400b862b875e0e843ea44b58bee17cc2d387e3101e137c0ab81c7029a050407140bd8ae61f1c18884b50d021c041d784d70bda17cc46487eb0b520c44345857504ba0f9c39f87b3017a0c9453f88eb00c2128448b80fd03ce18aa1d6c5ef107a0ebc1da83a3074a020c1d6874f829a1602380c31113661a061d087b30ce715d41f344b586221a2c205840f08260f9c3d9854b09aa24e430c85fb0bae097439f80bd064a05243298a7f12a2018425080fd03ce12d231ec9f313a118be4f9823a8bc3) (ReplayFast.packedGroup 6 0x13c4272851306b611142af428986c61a7c14482b30d2d0a263d784e506c61a7c144825d0d350a2614487db129a1a521b1c7af0a0a13941cb84bf0a5207bc560869b0cf600f43a143558f5e152a15cc34507ca006a159c32d086e005c2da86af05121a6c2ba83550d560acc18886a50f361982159c5b50d5e0a2434d857505661a541aa86ab086e0ae427284f106b6111420d83f90ac628dc455840885730ae42a58059083610ac000835b07b21a9a1aac867083610ac52c42b38b6a1abc2dd8289886e0cb416b8803123e215c27e85cb05120d6c22789370d4e0fdc40b886710e20c941aa86950d56016425086a50622055442e428989e228943ed87cf0d1e1a54352807d0566219c43885510d56016414e83110d32089414442b389e21f3c512868f0fb61a5403e86a506c613c44df81bd05060acc34c8059044a2b5c10d852d097a1aac18887848b97247c40184450bd60d6a2dac5730ae21a6c16b8563089a0dfc16b85610a1a011a21bc4ad065a215c34d85b5064e10dc56245b58aea16d210bc21700b116d6224876689df13bc02c45b383e208da2d8c5710e4510c61cb8430816f09ac34a825d12a602dc38545a987ce29822c9c3970f1d16462e5864f0ab5163e30d852d08ee111c1bf413b888a04ea2c1c26b0d55138613586a6898f01a401844c590f60632259c4810dcd09ee1cb827a8393011c0e4856288631f0405c430b844e0b1c4534309872e1382179c70500b1085610a805885e310c42f141e790e201620e4c44d0e8d05ce31d824c827712cc3e2406185660162025c26704b21a3c00286b8804b096431186b6802715b428d800d800a02f435882670e49002639187790e190006192800d0002055c18982f30d1a182c30a8023001209743f585b902f223ac25085b103ce15bc1788629039207442638024801b0c9400982f3092a182c30a861304ba09a413587eb0b7216b42c1800d11d6128409d858f02e615bc17881cb0ba628ea009c32502a2053402580130bfe16a412e826b0b05012e19285750c32187c41e85ad091e0cbc03084df04d60e342c9800c802705340a8832511d612840f3801300c2175c41e84c50ade097401285b502f1004e475814d02a2097419284a103ce004c0bc86750b660c2c184859100950f7626b84df07b919d619284a103ce004c0bc80110b660ea402583cf0b2303f411041e9875e0e941d1858083cb07a40f2458382f200342c885b289ef137c26b85ef06221dcc1d6449b851614ec40c8287028110361d1840d075d0ed618883b50bee17cc2d387e3101e23bc0ab814d09be071c0a080e4874f046c27b428d8e5a001436d41db929a288c34a41438b0617ea08cc733015f096438c4059815e1bc408c81db0dfa050c02c87068287050c146432b87e204c4064428d8de620cc37a41db8e060e9c37b828d03b61b3a146c3a70dee1b3c146839d0d161bbc37986f506561c1c23085690e12159c527432b8de61ee437a428d815e1bc434586ef074e1f9c37986f50dee022c33a83ed02620a34212841901720cac087837f0782298411d84e3093614b21d3c68b0dde1bcc37a86e50e060e5c3ef8693011604c407780b9074e1ab2381c68b0dde1c0c3e946e58d161bbc37986f50fd21c1c15786e48fd315c41f544b5811600a425a47c7880e042c22a47038de61bd415788170fb626fc20f87028eb7209425f852686370fac18d4703899a0caa37fc08b0eb51bce057825d0de11b3e05786f10fce19d636788670e061a2c37786cf065a122c33a88170aea1bd233ac3ed0f2a19d2367c7070d161bbc4e686b58ae20fb2345c0af12c90a3e096821f00e1076e21284190655016605786f100b2046612c86ee80b302bc37886cf00b21f1a035c3f10d15016614782ef045a01ac05786f10ae215a4384882500b2076c37982270a72046403f86ff0d25046635a898d02311bfe384870300d601d405786f10262227c380878d1332159c37b8a67082a0e7445b864707ce135437f852d0742285425b428f93ba01ae2b8806a80b30a0c0ed80590de6159c14789bd0d6901ae4b080af0de21f1c03581310fcf0984349406b8fce1f1c10d87e90dfe0e8403580af0de20964181830505a20a0c4cc8a010de51fa63e384490fce02bc378821b0b0a19ec13083030d26159c1f3839d01e11f9e05786f10d9f097c367406b8ad215c403587088fcb04c414c874280d71f7c34984d5015e1bc412c825f04ba1bbc36786f5104a076c098829b06061bcc2b382270a720e7403580f114ce0f9c31886fe8fbf02bc13086f08c4b0b5c312436d86da0d123ebc2ff0fae0bf23dbc7b705f90406080805a8faf04841bf46258e0224741bf4587895a0dfc087856483ef15c42c340af815e07da2c3ca09008d02be2c386ef015e0b5c38482d30ada15a433d8707055e1c5a2c3c587015d12e60c184b90c49023e1f5808e8fab161433d84768fa715c438347cf8862152a3e5c16f0946060a3e4c3e1077519d633a859682f3128425281e702f102be37a8263015d1f1e2b986f48f6b052c3b74661800e051c4394143828619820fbc24d028e1982057c6ef0dea02bc13486ce815f02bc37a818f0ade1c240fb861d0cc1161e13282670b0e1b3a372c54f115e15322c3c0050d250a361f686e481bb0a3429c84910c16185430785c90b72191413c81cf01ba))))) (q (q (q (ReplayFast.packedGroup 6 0x102c4a086e280d708c42de87e3125e1254016830d0ada01aa154c005068e1b6c141897881a3055414980d10db609644bc86d3044a18042f140d18526055400282590e5a25e42988ab115ca1d3439e409380ee0344132856f010a0aa436b80d9075608b412c87290bba0f1c2b6802d07e20d0c00d8093060d0aa60aa875904b2099430085dc81a301dc2b680130ade10f40aa80ad024a10bc1e987590622099412c85dd07421254300860b00ea26142fc82a901a21fe42a8443d8ade2b4a214c1250025014602880c286c708340308304869f11ec4ea80b88113022400942b18562004a17ac41b06c501de03b872504b200320acc429002502f63e080c90186009c3e1400d80ee1c9417a80bd0dda003439f40bd80ee09943924077817a1bb42d581590ed60abc03b834f11ca1eaa1a7c34f0e7e02f412f86ec869f0eac1a781590ed602f437685ab055e21221a7c0bd0dda0d3c2d5412b8256004a0acc0bd02b101de37886b0804b1b3c3eb4013887a004c36180250d6e01dc22886b304da1a3c04589b91111114603b843d004a1adc177881f12fe222203bc43d004a1adc00986c308a21b3425a86b30f161a3c13080770d7112d621e84510d9a09b412f868f0c4a1ae2228c4510f0d116602784b488a3004c21e80250d6e0abc38e443d8d7a224435e85750d7a004c36185730d9611642a5843d088a13ac1f6826b0d1d10f62a584e50d810df6228843c83ef06ec00341638a7e134424a40138cca004c35e825d00261af42b786cd02c61adc0fb82690d6507de35c80130d7a09ac347800702ba18720b1c01304c61af2009c0130d9615a400986cb0d9a15c4012837d1332058c0fb437d86fa07de34780130d9609b413086b30d72086c16b81f686fb004c36580250d6e1f9435d86250a721ae4113825f0d66086c380856706fa0e7425f80f10d7e0f9c362804b87422852012c26500961aca009c6fb0dfa1a3c13386b70df61acc01282ef12fe004c0b240258df6009237ec6b3000a009601286b88df70eac12f86b90df6099435b46fb85de25fc42446f780c20bcc3ae82d304060bf237ac4f306b51bce23d847708860fd2378c2670e4a02f413686ec8ddf086c25e8a29008d1b96108829a86f71b941dd434d86f60d32372c31f06a20e442f289b108f51b3e16681330f211ab614b8ae48d4b11c42964693852e18e2345c54d111a153a2e7c2990d161e2410f82cc852b137414a420782621a841bf87010b9e081a345c2ff0fe21e221b6c4e706b501c61b680708b8f09ac34f44c580fa1aba137c4c5035905160a2813f03b9000e042807f010601e413780030b8d0ee61dc836887630e9403c83b08cef1ca41358696853f0a7c11b4675884a0d6a2c1c5830ec91806188893a82c3058400341bf837e1802308c1bf0c2119860df867681e306fc07840598f7a0162109c21300b1019603280588403080402c4333866601620b1c16300b1105e20b80588cb328e402c464f8cb2016231dc1bf159d18b652b8058850b06fc1424629837e2b32311c83100b1187e4ae8058852306fc148407b80f601620ecc1d900b1180e45e80588bff21ac02c45f58df601622f5c1bf120d0e0e1c1805889f7209c02c4205840a0162101c20300b1010e0df804283af075c02c44e989d2016227cc1bf09f50af615e8058841b083402c416b837e05aa020c1bf008107760ee805889eb13e402c416d837e05b2160c1bf05810b0e0df82c289cf139c02c44f389ea016215bc4f300b107560ea8058854f0a9c02c429f853e01620adc15b00b105860b0805883a7074c02c421184220162158c2b100b10aae15b805883930aac02c40cd8bea2aca03bc2d714120722039c22b019a01dc1d480730c060f3a2f1c6210dc6230c36a45dd8e52188436b45d3811618aa2e5c1310b77267c02c44bb872e12ec29645b581ea1af41e987588a6b0e5c1f8842701161e8423989c7023e115a28dc03b0e310c262138308897310644b641718972205c2018a4102e216d43b386b089730abc31641718d560fdc34b82af0a9a135440b840309e601642da86b10abe13f40b88691153218d21e5c53507950fde1fb869b09722b5c34d85b50a361ac225cc4b90d6216d62b6807c89730fdc34d82d7144110de4e2805887ef15d403e4363888611d20dec443081211d409080d4810311d403785d080fb019c358856f0d3601f440b86951252019c358856f0d36086c03e88170d2a25340de830301020a263d284b8837b019c358856f0d360a240de40818d3e019c358856f0d3601f4438881710ce1a544a6821b00b21aac0aa81bd053a1a6415a868f0506195c34e8303058a1b7c02e808100ce1ac42b7869b00fa205c34a887100b2219c3558155101e2adc35284d50b2d0206112860b0c2a17242e08045010208c2144c21b02660be4144867a856705fc3a4428982fe18bc3a441bd8a9e01f603386b10ade1a6c3d784e500fa1f6c34a407d92521ebc27280670d6215bc34d821b05361a7c3d784e50986109c352842f0d1e102c03386b10ade1a6c32b869d0a9a06f451c8283055e1a6402c869500fa0ed423f86aa80cf0a2403387af117611844c940678a9613c4272835b088a0d8c3ea869b08e617743b388670512097434b82b30ac61a7c31d83eb07ca019c00d89ec86c713c4272835b088a1cba144c2890a96) (ReplayFast.packedGroup 6 0x1b940314033803201dc38a8077006215bc019870e80c7006403b856f125a1c3a024c42f0c3d00ce0498616806315bc3b2401f80ce130c272827700261934141829d00c2007c03e803108fe099c2cb81ef0fb6146c38886630e1a1c4c38f807f10de0ed2018c07d09ca1f6c515401f80ce0dac098806704ee1934030829d050613942cb8353003201dc01883e7003e0e5c024837f0a52141c02d80430c85007e00984e50fb602bc08c801f0e160d24558826509ca1f6c154870a803f02b427287db05de007c12c8712803f097c12c86630e22130c2a0800908fe089c163871f0622053c30586150c26183c2e485b9061600cc0c9801f02ae0ffc24d83890361007e11382c7061600cc0c983110a76074400f83ff0936018c0d8c41306bd007e18880830afe0ed400f84130361064e188853b0382137c24d81b10106007c2bf414f8622089c29d880f062623bc0a681c109be0c2c2e685f10b3e1034340411989ca1f6c08c40af8146287a018c0670c9a018414e84e50fb6165c0578005029e00c413287188063019c05783070c9a0a740308005029e13943ed82650e361c4c1928031012a245c0c98ab88063019c27285970fb609dc0578005060e0064103813100620dfc13a84710d4a0b4c2948909098100c6002804d0062210a183c13104ee13943ed859700320e5c1f8834f013e287a0a7c01900ee09dc00984e50b2e1f6c36886e10daa0214112806b08fe1b9a057c0ad0c9a018414e8277002613942cb87db003201dc0a780af0e161ccc0428ab1055311fc0358738815f006403b84e50fb6053c1778541015e096436880090e3607bc29d82270742285438940af89ca1f6c2cb80ae84f704c41824277885e0ad452841ef84360a6a033c067136a0d6c3b882af03de09b403e41b184e620640d8827683df10ac1c8801902620dd423b83e708ae1e4c087824f029f053c0b9c25f0e15053e0c7892e80cf26d43ed89b500320d6c1c880670da2086c2968529096e127c19481fb0e0201f41268a2280cf0d6c2158867136a28940098771053a079c1c880670dce1b540a7822502e624bc494859307da1b8404282a882e710ac1ba81310103099c03e40678032086c2968529096e127c194805504ce09d403e401980320204278858b02e6019c3ea85d50ac505ce04084f100321eb2040c01906a9019e040839500cd0206278806780ce00641ad844508360202033c01900ce11144da806708be152a033c06708d6157c28a854a80cf158c00c81ef009e09ec0b98477025e0e9c033830705be0cb61308676860f00640b9804d0a961fbc3fc427b83de0064135807d025e1ebc23b41ef80321ebc2e8847682e7106c215896c8033141400c855e827f171c3ac40698a121d7a00cc4e50b2e14141ec844d027e22ec29481ef0e42016c034801908be0dac00d847f09820da419f413f89ca11842a5413b85061d5c3368777076a1d92066c4e10ec1023638788930ed100f60468012801b003403d86d7055e1bac06686e10ad215c403b803d0db604fc13086d3123e04ec18c84d312f904fe36b869101162054064827b0df100f6196807b0dae0abc375856900ee15c4006813f0b0a19ec01e80b8827f01ec36b82af0dd615a403b8571001a11341bf840110ae01ec36b82af0dd615a403b800d0ae20dfc20080cd0dc21b4c13086910116205401e852b0a52298424c83c0801b01ec36b82af0dd6033437086b50d220d9c03d86d7019a1b8418382af0dd61ad40068173027e082c2c28467119d04fe42d898b07c219ec09f803d015208ec22683b70fa9003603d86d7060e08fc15786eb0ad2003416b898b10b606242c380468003001c0008484869b15cc36b40cd80f60332067c8870679033614186d7055e072415682990dd6004c36a8539019e01fc1a68947142618e42f684d50dce15a42b888c9131e033436d847d04c20c9436987b3122d033629c84bb08fa082c240818b13161b4c11380cc869b15c40b986e3069a0d9e13086d2869b112416b898b0aca07ec398821f008d033e36b82af0dd615c434886d7055e1bac40a80cf02e509d61bf8700819f0abc37582990daa0ab400981c907561894369837d06ce1b8c1d082270a721054141865d0db20b142b3805d0b3e14e42e6864504e609d42a381b1019e032c1a6436786ce0c0a01ec39d0ace0c0c28e803c86fb11241f380b908ea16141ce839106f90c1e2b886eb055e0c1a1c0c4f711dd0c8603a80871282103c00941738ad201da03dc17305de2b14339807b0dc20bbc56281730aea0fb203dc6e302e60bbc56289530ade01dc2ba857307e21bac36d807b06421b9c18880010ece0f4c22f8a6b0a950c8603b886708a6117c20d899312f9061600b84aa82e72a241778ac50c1205cc3718147119905ce30484b30cca0f1c00d895305de2b14298808b0dc22a241c086090ade01dc0b980750a22122c47f86db07360cfc1dc83210aea04bc1ba417380b606140b9453192a608ec544856f00ee0bbc5628511019215d43e082e51019144628881470c111446544895305de2b1412880b5158e1822275c4ad069d1346242816a896b144403b44518f461fd42cb43d38836205c36b856f01db03b403b43078aea1b5a111c22504460e4c369829d068d0a560aa829480d70a4c0aa823101a216fc2c4806b0ada00141f885930d8e)) (q (ReplayFast.packedGroup 6 0x186c00b8a2b1452029a010c01f08360e5c010844305490086001807d003e106c01188171456288c1cb80030046006410d84bf10c20a2415980208083007c20d88810045000e00f841b00462204009800f003e106c01181e710ce006403b8057000609641328041000a2ac439c80490e65010600986e70dc2088c0244003803e106c2a5801f0836008c0f3881700ae1c3414588670e3e164c389804107ce1c6c007851b0cc61c4417783fb09aa037c0a58151029a1b44001821b096e06a40be882280af008c14e8024809302140354041803e106c2a78023053a007c20d88670046079c40b800f0262164c17a8475088e0dfc1a8847b073a101c020805b064e006403b870105a607f40fc80490a361c3438d87130e1614ec1d0822704be285439d86d08093004c12c82650e661ce41a480d080830ad402080fa801f008c00f841b10ce003c2c983ed0f29003e007801f0836219c1a883e106122692007c023003e220c20d8817011e006403b801f0836008c40b87a3053a01f4133870d0a7628ac10d871b10ce1c7c331871114460a0c44180130b2e13540f387950e2602ec23888450092002c33d82c50dbe11dc02e8441001e123c30585c91192192c022855b0a6613f411084b71025003e00583fb00ae124430585c9050e003c33440578296053400784b703062512007c53b064a0b2400783d100e617f409280988093007c20d8023102e28ac10d8845008d00ce0da8098804700cc00c8077004615bc480870e8067006403b856f003201dc00f841b10ce02cc018805700461c3c3af876101020adc02485510066004c1538759010a0e4c188853b044a18c2040c0b30ebe008c387801900ee007c20d88670062024c04040b38166008c1f681b081770fb44ec80bb088e23f205dc3ed015102ce00c80770166008c05681888167008c00c801f0836219c03e80b30c3e214407f40b3803e03e4223807d00ae008c00c841b10ce02ec1cb834f0f8200cc15b80ff08a20efc16e80b3153e001a07fc27700ed00ce011801f0836219c2cb8032817701dc43380ba81f301f4011801900ee007c20d886708e60e5c05dc7950175015e00f844300ae01f405183e707b5015e07c8023803e106c1fc8a370046015c221840900da053c0c980ff014a042417a825507ca06120c9ca3701a9053e1ef80a501a901b6056832c80af008c0568143065a007c20d8023015a064c220806d0f4e27fc433801900ee00ec2b7876107f2004c03f80310a96135402b88f5029d064e036801f0836219c00c8077007615bc3b0802307f2004c03f8031015a015c130872903261e9c56289ff0cd21fcc0a7c759072e12fc334802104b6053a0c9c019003e106c43380770a961354011806d006200ec2b787610286111c1fc801300fe015c1ac81930bf622a404a866911ea1d641cb84bf04b614ac24f8852832717bc41e88dd09221ed43ac4143815a2b12036c023015a007c20d854f0a9613541fc8013086e006403b886700da0e5c3d083eb08e60efc2238233026a013c3bd856f158501b603b803100ee15bc03b80ad05061d5c3bb87610eb20984394806d0922182c2e488c90fd609b456286a90fda0c94250800b0a02155c2ac8221050e0ea4008406d954a18a2011c01f0836219c00c807d00460fb42e9853506f5008e03e801f0836152c26a83f9002628dc21b8057003201dc43380310ade00ec3ab866d0046063c0a1876100da052c0a683d50eb2000c25b877f0351000e329814911ea0914001414388860f9c204847501fe0352036c023003e106c2a787770506152c26a83f9002610dc02b83fb0ec2050c3ac8343003601b20a1c66d0eae037a036c4b7072e0d0c016852b095e06b2011c019003e106c2a7800d086e219c31487770cda1d5c141854b09aa0fe400983fb14da008c03684790dba1d8406f875907e211cc22084910c16232454088a8824b06d426440df87420c4424986150c2616e42c4882f150a0ebc041807901be073c067c1b3036a1602011c66d0eae0e141cb87590622124c30a86130b7216b42c483350046065c0e581d1036606d401b81e90b02037c1d28a2e80db11ec23b83f107ce11043ac87610922182c4648a7f0cc9015e00c8077003e106c433806d019e10dc51b854b0a9e135428b85230a4211ec23b8441088e110c390800d024a01f41f683f1006215bc01d81510ec21d6402b831104be07b4249872905d6182c464893f049d049600f841b019e153c036854b0a4611dc223872104da0032067c0cf01f302b40d840cf80da007c20d886700fa033c1f687a10bc1033e03e801900ee007c20d8867017700c42b7870f0ebe024c15b854a80db007c20d854f00da007c20d812507f202ec0c981348177007c20d81250a961484291851709aa10dc351801900ee219c3e0820903da003405d84730882110c4e680310ade00ec0a8876100ae033c19181431395015e3b083a1064e1d64258831100ad02ee05d856f049603e2092c6a3003201dc00f841b10ce06c43e08125040a07ac15f820707da09de018856f0e1e024c3af4207803e106c140840708e6148c2a541b18032062403b419381fe041420441898ade185c3874101849a093c0c48100829f015409a4119907a0e0200fc01900ee007c2b787f9015f19fc1aa40678cda1d5c42c848f00c7055c1ab40338066) (q (ReplayFast.packedGroup 6 0xc0c5807b04fa04c402486eb01da05cc368834701ea1b8420c815907da25f419184e7099e1c0413a80f70a460a0408580b881db04c41b7800306160034182837f0a460cb41f6831b1295012613e818b04be099418e865b000605cc197833506fe04c41b7804901da02e420187fd1296138c265808b0a5603bc1e0833b14c103b6001873d073a016c2b482248093102c0c5827d04be099418e865b00061cf40b985cb052e0cbc19a84d50b9e26ac2a386490b7219043f588c90e4e1cac333836f07da0fc41f3873312961cb439a83fb074215a4076822514fe0c9402d84a5079e01740c8819501fa012219ac0030e7a15a4115432f80061cf41b7870104ea145c291832d08be15a413b432d826202e4201810f0d06252a191c3470262000c10386df05aa0e7405c840305122974079832312950c760988003063a10641f683230e0209d4291809f01721a0c3be826286470fb409882070dbe0b541ce80b90512064c47088cd002e061c2ef431d868e04c41b78003063a100c22f894b01e6030c08780a304ea0a24103431d868e04c41b7800306461c8c196870104ea148c04f831c865b15a4103432386de000c2e5830b065a252a13ec07b03160dbc36b887514da0c8c27784e712da100c00187690ad203b414380770446120c21f85150f8208ec0a3827d01710c8e0c5807b0dae21d4536832f00061da42b4836f00060cb44b684cb064616ca197c0030ed20dbc20582ad02b2021c4b6806909c6132c27387650ad21da413d80770222079c11182850e82016c29c807d14321d62196c0030d9218ea191c27b03ce0b02185c13105421f5c182820b06160dfa18ec0b902260fb40758313880a252a0c5c18b036f0c4c0db8ac483170c7420183591252135420580030d5e1a541898ac50d2e008c02b86990506072429c863b0a8e19043f58329031611f424b82f78dbe0b4c17b839d051a14aa0c5c481049a093c23e816f0316129402a820b01520c8c23683d68653081c143431d86de2aba0dbca2b04da1b4c0068056817f12fc0db84f903b202fc27d431b8fae000c08185bb0f3e18ea189c25f04c21a42185c1110372021c4994173925e05cc3684107821e041a184c503095e241402d430782aa021446f829310010bee091830485eb12dc46b42ed80061da205ac81d02f607c442380b514f10bae0f5873a85cf0f8405983da85cb0fa400d42e386ea1e8418f4025804a0efa170c1e704f50b7e044815907790b663e38286802b00544d2429d853a0b6216ec3a1075d0b6e08683da85b301044b642d7888202cc53f87608573088c02d412981a611dc159896c81a704a41568476805712fc1cb805b0e420b5c01580d305710b5e39084bf01a61a22168c72115510b262738058858f081413d42c3840a016a15fc2670d35036606c82be85830364160413781b204da15ec0d9087104d606c813481ef0364161404381b2010a01fc0d9007d035606c80d4802703dc00942ab8556004a15dc2bd0025046e08d8012825304a400942b5885e004a159c42d00250ab620e801281d303a400940f381e6004a093c1270025048e0918012855310cc00942a78576004a152c2b500250a861568012810f021c00940398072004a14ec435002503ae075801285331554176428d8aaa0ca2144c55508ad01de2af8076850f158c03b427b8ac201da13bc56500ed098e226807684b7143c03b425585c201da119c2e300ed08ae16d8076844b0b6403b422385ca01da110c2e700ed0876227807684130b4403b420785ae01da102c50d00ed07b6282807683d712b403b41e98aba01da0f3c2df00ed074614583b480930a2c02441cb8a6e0ff206ec4dd01b906f628c84ea812f00143774073812e01ca068c40f01a106e61f8843083630724472419785ae0a22092c0b70249014e14c805283270fc4363418987e21eea0c2c21d11a505f620d881680f709a403d414f831e29b443a87d915890496387887504b21772084c0c5154903fe29485250e42130207dc7690ec21d943ac83a106220c94549832f0bae15144eb40f987da0f12073c3a7002503862228076814b029422583da806b038407380350281037e12687b7049d034e1c8882a81a301fc08b80e6816f098c05b405f80be0e2a05dc2a10025007e18d83eb08fe007c1ad40b3889201da057c21b04f5029e3b28099813215d400140998ae61efa049c56d0ad2000c3df408f86ee129c2bd81b5045625ca040c3110c6101f61f88029025e0322035c6df05ee0e7429640578e2e0d2c3eb404983a2072c01b874e8083108c00940258842004a011c2990049008612c82650519007e212831c8033106433a400f88320efa001c003003e106c024854e8007003c010800300820fd40118019009a0e74099834e8093010402b800300fa007c20d8023102e012436f8a2280af000c0078023003e106c1bf82fb088e1e9a024c041000601f400f841b0046205c024867b00ae0acc5154057800601f400f841b0046205c51140498606008a020c00300fa007c20d8023102e288c00f841b004601241ce84430812010414e80d314be016c0dc80068083012401180af0a46007c20d804108e206f2024c0490046008400f841b0006110c204804100fa205c51584b7002e288c02b814e8093008c010801f0836003c00186f30cf6110c204807d102e) (ReplayFast.packedGroup 6 0x4fc39c821f073a097c373892500860dcc1b8852903d211da129c27704c609d2125c477005e14a211ec01d0161067e0f5852b073a067a11ac2610e7215a404c8765040e093c2b880ad046a02cc13180a8846b0264194876481bf081c06f420385fa0bfc101867a843304cc4dd4213843204fa0ffc27b03da10fa0fdc08b101a08ea03ec07d00b507ce0f3824e83af088c12641d585220932080c223020105ae064816b112e088c4c041bd824a185a0d7c263050d068e09f8207073a1c2c23d83ed04c21a520d0c1310171067e09f84b4833b07ac03b41998b02050429f881882bb087c181410f840e09ea079c207060503c60ae8a8c80631b24078810f00061efc30c81990bae171401781ef0f06001439e813104360c0c05780ed0b96173c2d480f30ea61ea4018822706220e140cdcadb02d1043e00187bf0c32066401781ef000a043a0ccc003005e07bc3c1821b08d60f9c29482f50f6213f447340f180061efc01781ef0f06102c2f780f107da0f9c3d484ff0f6103c600187bf000a00bc0f780f1021f043c07985cb01d903c6098821b060603c408882da81e30014098821b060600bc0f7803108c20e7402d81fd0a4e1f7425b403184ea0dfc0988003005e02e429480b303fa016c14c821301e200c2087c13106fe0c0c00181930722043c191873c832700bc05c852908060a240f4410f847e04c41ce810f015625aa087c37f005e04c4181839d00b607f4293813f00060b343a9853b044e07e43d88327097a1cec3c182590e46298402587a881e704c4074821b0606000c002873d015e00bc0f787830916044411582cf021a1d4c06182270a7601d407980f714c21ea41ed80810f6103a6001840b0dd605440cd813104ca097c391873d033a0e5c1f8819301721ec40748111021e094c38086830186031c0b781ff0f5201d400e81990b6e2502074c40306fe0a24074419d8006066c375825f0e7a015c0a8848b08161e0c0ce83ed07ce1ea43d88311074207ca0cec131005e1a841bf8275064601ac4b484c1095223340de419b800606dc357419584a609d2062c67b044a03120c5c31113650426059876c819b02cc03b40c588c6033433d401f803e10641b7836d0006025e26684f88093097c37540318dd6097c39e402f805e144c28b804900060dbc2658097017e06a40fd8031018a059c0f540c58996144c28b8003017e06a40fd828d0911025e01785170996144c018804906de000c0ed80c50e02025c0f5856901d9025e0fe828d04de009c09f402f806200bc0ed804900060dbc26680c504361c040768109055a15a404b410982121ff204bc0af0006082409f80f7073a075c3b1402f80060dbc266802f012e172c36484f882cf051c0c640bf82ce13e44fa4097899a00c41b78003087a025c2018076805f1334018804906de000c036821b005e19ec237852b097a02fc27c81f9082d00be089821b000616ec27c84bd02ce00ba0b6c12b05420c120b2c15f0ae61fdc3b28ad90eb1057e5458768827f08ac112805a823f02dc4804113897e0e5c409410b819203041f380aa80db01b434d825d0d2d042612c889a81db1cf412c8722818b03b405b84b8812f1ff412e896c806301241b78003012e00c41b580fd02160842018c113000600c40628109012e01241b7813f09de138c1ad840508320ab407682370582047c27184ef097a145c0af81a90bd605fc140828d03cd04fe0248113000600c40628109012e0dbc26a8583099a0d6c27c8419042201a408f84fd0a2606a40bf87cb051a186441e828711de08843b7813e823f15a403b402f8a5606bc1ce802e822701240018031018a042455285690165042653d876881fb12dc0c181a8818b01240b28031012e031417c8003043603a41b780fd02f615a431b40fd843606a425e85690d5e18dc13387230b76121c27c40c584360c0c0238133024205fc3b7823c812f0124062821b012e03a61038303008e118c066c20504ed025e02480c502ca07541b78003099a13e424e847d097a059410d82f708da0c0c04b813308de0cf4317801a818b0dbc00180c508320d6c21e80310092138c26584e700ee117c059880b021205b2062c14b006201241b784d5000603b44fa816709f2160c1b584cb0922182c464843d00ee110423080b304c603141688251012a298c06640c5833e066c29540318092000c002803101da1d5407e4031806203a402480050006031405b8769016a02f42b4822281fb00c40748049000a0dbc205800300d203b407e806506d6042e23e84f881fb18841e380050006006c1a18605064a10f411180fd017a11043a2403181d20124310800506de102c001845f07da0fc403480ed07421814018843d01fb088c110805b0e42009c0d7851300ed00c6034814b13ea059c42784f90062132c03b40ed816e0232074c04901d20014001843d050d03a602480e90e4200141b7840308c2117c07580f1087503ae27386030ae625b2074c0490c4200142058055023e027c12585530fa22134302832501da056403480e90226110422f89b700ea02f2074c0eb01d203040ce881d046a02da076c09f023e0dbc00180ed08be0fb4189811281db012404f884d0aa6092c08f8055000a0dbc00180bd1236068c0d080fd01da044a07ec4051296207404580b681db015423082630a56132c146404986de)))) (q (q (ReplayFast.packedGroup 6 0xfb4341804d059a16a4055401b8392037a009c15902560fb404482df08f603bc1b08339063d003e150812b010e05b402882ff1266131c08540018006004c13580131222004c05b800107da003c0458257077e032400c87c108c6096c03b40018006004c03e801b00d2003c00083c70c4201ec0af40018126004c007807b0f62057c07d87c100021e0c1f8802d12361e0431b40018622000203dc573002501960f584b70a55006e049800f0036004a01ec12f0f31006e00d807c805713f43e5401b80d200ac310857300361e0c05b89f500ca27f447f402b8ae6057a00dc21107e20e5c03d829a8027000c01e80130036041c00980bb0036026c05a870f0b6600ac16040b58036185a01ec0130176006c04d800f012601a417682950e1e00f405280eb01e21d6201ec69b0ec21a4c29c8741005701bc4ec81f28027000c01581590176006c34d809b001e024c3b484dd04ce1c3c01e83c3047618ac1df80fb061a052c3b083eb01ce1d6454b801309262764305866915460942015c0030176003c01580b3042e03ec07380a500b60e7409440a584421ffa015c01b0d36099c38780690126026c3b484dd0176003c3b080a5097e0e5c05a80d70e420b443b7829b03da08140f5802b017d035e08d82630f4d02ee00d806c816b0ab4159802f12da07b4292401b801e006c1f680b50e52096405d870e819b096438740bb8036003c046c82913a1006e1768093013613742a08069001e006c31080a5011a0a54387882902d61dba046c02d07e210a406b891b011a207423d88d107320ae2052c3a1078e024c3ac83270622123c30588f10305006e00780bb014a0e5c1a1801b02d60c2416840a58166062405280b3019a08cc14340bb80d2026c0498759017603ae20a86ad0a5e03aa05dc0690eb21ca412c870f0126026c26e800f02021d841938109096e07ac258818113f201dc13d80bb04c60ba2084c653048a0522080c72904b21c3c043842900d2026c2a0800f01660f9c3a8847504aa102c142816481e320a43b740a58166033414381fd155a0ba408687d081370bb4007809b020227d44e8806d017a04241f080a5103a080433280f1066e18b205ec80b103902d605a80bc82031c3c04d800f023e185c05a83ed017b02f407dc17f03ad026e007809300d204040b0809b13ea024411d409b801e20940498069020205844fa84150a820f543ac8311053e27e43a082830a72191c26a8135002e026c19283c7074203ec1d78385041e17b204dc7610166026a0b0c70f023e06f404283c7104a05843ac832711fe060e0c182ea82c30e5c25f86e50a56139c279820512da038413381b90d3504060078101055627e2080c0690126003c387811f037a185c1d085b50622040426a8545075e17b4478813583d6193a080c311074223d44d9848f045e150c51e40d78852021c3c6400f801e0c4c007834c818713a44be407d84d615cc262400f84d2003a03dc02f0c060384239405980061c8a007ca6d00f621d4562805907da022c472800f0476296c04f80d702c201bc160842701f207ec436822300fa0c7a037c2e103ce0754140405994da2b14037805905d901be05983e70185016603d8069082a2b1453680930ec20e8402c89e30bf603ac3ac810107e201ba080c1b9040a0c72075c4dd031501be3b0844104c608e44548759012a093c124825080b3024c03d8069082a1d841d08541158a29b409a806f07e21d6418883af0bda23243f58059033a0c9442781910949016613180e108ca0b5c0f5805909e603aa037c093049a11cc23a806f070a0e5c3e080fb0201093613180e104721d641cb832306361f0211cc76107420c441d785ed11920b5c447413590ea01a420a8761074229b4562827d026a0fc422f8759033a23fc503884e826b21d403487610a8204d40ce8239028a1d6211cc39702d606e41028058828b23fc5038a3e826b098c070846108c60e0c4a5805903260dc410281eb028a0932083c0b305ce0f842f2821706b61064083847500de04d210bc1ed0199061e164821682d7015416d40c3919a23644b8881d0442061c124801680f7030c03d86d6818721d403d80c306161da2061c875158a10a4061806902b20fb417180f8818701ec11c8875158a021c536842906521d641f880c3013e05ac11d432980f621d4562808714da15ac3b083a1012608e426e81510622124c305823b11e21342191c3f10f3908e643a8ac50556021c11c431d844609da18dc20505920164279896c8627000c375430b856a0b1e153854e842f085c1ad423383fa08cc02d425584aa0b1a182c2f701e61d1c131832885ef081c47d867a85eb0d1c13a80f7013e21e216dc263037108d618181af835e1d1a0cfc21b096e067a053c30505fe08ac2fa40938126029a101c1750cf1024e11a873901261c7c1328202846b024c12c871e8407099c37380050d550266199834b0405024e04c8765046a1efc15786650126153416d86e7153219ba16dc2350f7e02643b282af01be097c39c42cf845604fc1bf85a280a304c41f880510655064e0c9847a859b0fbc22c42358ad208d212ec3e7089602840dc896a846b08d4355857104b90a66150812305230bfc182822b06fd097604c8765052204fc12e821f02d90a4604c87650e0209d410d86e704be243c39c425d81321d9409885cb040e) (q (ReplayFast.packedGroup 6 0x19b40158115012e1d8404d84df09ae116c04e814d02ae12341d682dd0bf617b41e688a90b92090c0cc409d8742089c20780930eae19b404e80c1012a22a42fd85db0bde166c1d683b10a7e0c5c2c081b302ea04f204ec3a1044e024c3ab866d103a0c8409c85ed0be6232418087e3079a216418b816281370e84113840f005a12fc4d9830d062a0c5c00a838f0136052c0a683d503561474291816f0a960af411d8403064209dc2f682c50b86172429e8247013a066204dc1150922182c309845b1192162445483211269025e01683e9018e20740508780804b00b404586ff07de271c46087f90049014602880068113080c2c0407d803201ec387802d0056047c03e8611009a10ea00dc01b00d100960c28136802b0d1417283408027004c03d8025002a1c3a012c02500f60afa012c013003201ec01282a713f1009603d8013012e0aa401580890a961fe427884e5004a06fa04bc069012600ac03d870f02aa00640c7800104b21ca42ee83c7012e1d6419383f3147e060a04bc01900f600b4028881c80fb00ac00c82210c2101460bd8a1b0f01009618f808907de009418c4033905208ea015c0010aea004c00c8001012610dc3878617086e1c3c15b8825031e01f439485dd078e00cc015805100d100ae09a896f010a17b447f87eb0eb200b425f875b005606b2019c2b70576154414e8041006501f621b80cc8033006436b807b8aea0002029c4f5018500660a18018807b15344e087f88073169c01a4019800215d400980010d3621d4536801900d2022c0a7823b0cca19ac028403383da09ec03b822108a90066049800100261a6c00c80330c5221d4536803d0afa00e4248815309aa15342a582830eee01f404984df081e0eac3ab866d0ec2014c11d8075103a0c8409c85ed0bee05042e488c90b4e2044072845b038622a4442827080a701ec1ac8482807300e433e403d802621d430985890cca00f42a5805300fb2364466822303bd014e1d580010ec20c8411d807b06b2014a03dc2bd06a6120a01ec0130e6e0a8c27285490ff2014c052821d0079014e00087610642120c11d40518a961e5c0f6827b00ee08843e6403983d609ec03b82210f9a028c32f881c8067004c21b8874803726442a54019802621d400ac97f058e29c42a64013800215d4474400180060002007c6590f5d0006000800f060a000400780130e7a005401c813104690056000800f00261cf4104813f0ea6086411380150032006c0598033007309843574033839204cc39e86870126009c1f3818902d211d402887830b8a102c08c87a8803704fc10c81c9002a1cf40998261098a28d400d839d02661d8c23b83710085006e0e4822b0e8e04fc09981e908ca025c2944019802603b200ac22b0e8e05b40764013801e000400c801305ee06bc07940138032003c0008093043600cc023870106060154102801b0256031413b846708d214a400986610072098400a872c8073024c34f801581d6005401d4013843614a413b80e1002500ce10d80530e02076a00cc093001e00041048207045604fc3a38133006600e403d84dd052e067c1ce824b08ee13f40f6840b005e07bc3fb85390a8e190432287eb0c1e128c248816f0296069c10c802701ee006401d80eb0d3e0984396407b8066000409f8133001e08ac3a38225040e067c1ce824b017211dc0f6802f03de16ec00c807b07ce076a03dc2190e8e01f40998027124a074c0b381a6807300cc000813f0266003c1158747073a092c23b80d303da0acc1ad4033800204fc099805d001e08ac3a3820704120b140498441016603840f48219050600e403d80f7033e0e740898529012e00cc04d84ed04c21cb44f88325001601cc3958667031e19bc243814702721ff40d385770af20d7400e85e70b5e0e3430681788137098439a403389ba017434e86570d2e1a64353869f0a72089c19289fb0396285c1e583a90c6a121c0a3835b034e0d7400e803302ae16042bc81b50bd209cc1c685d90b9900ce06e80330d19025e3a3892506e6010a03dc1e901c201ea03ec1330e8e0fd41ce819280f70004115813f073a061a01cc001001e081c115874702da288c000813f001e0864115874702da07a40598133040e0e740898529032600bc01c83ed1246068a01cc2b10e8e0fd44928039012d00f606a840880370814089400f801e02b40db401385921bd2007c001012601f400d800f098a1cf40988207060603a401e400f803601f40008093001e1a4434b820712521a5406f81e105061a6429c80b506060dfc13182770a3a09fc26d400f803601f400082ef0262003c369820705fe0c0c006807b0da2004c37080f5007b09d412982630a3a11da007c001003601f4049803d001e099404d824f013e09d204dc09b0e0209d412982630a3a0682007c03d0126006c0a880010262137403e8265001e0bfc18182a1032a09d40ae8253041605bc0b5825d03d61c4c3f6871a801f003c385403d8126006c03e8001040e029c116800f007a026e1f683f10a3603ac396401b80fa000404d869700362b5205ac67b01570814087409b8002026c05382150e01029e103817280fb000412f8691026201f40068290807b08ac1bf803c8137072409880a6810f10941ba403d826208ac01e813e80fb08fc0b9403d873a00f4059819280f7081c17a40518262) (ReplayFast.packedGroup 6 0x5401d83ed0116021c064802101d2164c18f80f88043022c12b40158002001c001856f05da002426285cf0ea614ec0988093002a03a4375859302a2009c024873d0a160084027804d073a087c1e3804708ee0b1422082890c76163c29484fd0952156c1288655012a176c454402780061e0c04986eb0002097c407873d0c1623243f5802114fe155c4734021898a000c3d8883707ce0b2c4b540158002000c2e787530a76024c00a80030062164c3c185cf0ea6001439e82270042012c3d840218062164c00b80030f060c442e78753000a1cf4113821b0e0202bc09883e708f611d41c2839d0896016c010860b0c26170c2d6819a804307e4188849502960cc411d401b8ad2000200ac1bb0c6d002600080070012000c3be4009800215a400480010ad2001c000856f05da0994001801a8013001c13384c4800f15b4000c0010ae2002400a8021000e07244ba402583922832010c009086d005600380150e46004c391826500371bac00280ec802b00243118006801b0ac410682fa801319940008009001a00542b8826d0d5d00560068009000e00540004019941a1baa00ac5710dd6005400c873c802b15c400a401984c2245200ac20713cd00360068009000e000404982af01be0054136825f0d2d005615780df002a05c41b387db09ca0abc06f88171532086c17e813f044a0634482826114a61cb401c803a802b1f6c27282af137e205c020897d04361a1417e8127027d00360048001001a16c42b8801384ce1aba006c009001a09941368694801b001c004800d0da21a54511820711a207fa006c26707ee248a004c093000e00040048013001a00a414c400d802600045348007000a024c0098009001a000414c85cf002a15c434387750e7a1d4c00c803b011605dc2b88636802b15c43c14013800e002415782cf05fa1fc417f4009800e000400485b104ca29a42d8800504b22922004c0070012063c00d4009800e1504049800d015a0bbc00080130042005436886630e220024002870b00321c6426c802d0056001c1788043004a086c002813f044a0be40138a35051e09bc1db863c805b0bc400683e30f2a2b7200cc2270516103c1888119006e18642eb803509be135c0e880790106018c2c080cf101e05d42cc4015800e096400a80190da500560498001000e00340098021002a0964002873305e200b426a830f0c6500b600380050e9a2ac40498001001a004c010801504b21ccc1498155092218542e0823100ea00ae00382f1000a1a2c012822b027e0be4013863e804b167446282c304f50086010871280270a94009834702e500560aa840f060e14cc427400d804a001c00080930056003400a80298b9e097c00c873d005a1c9a00ac817055e037c12f89a708060b3c17f82fd04ee0474374400d802a00045348015000e009400683470da6173c36a865d0db200ac04988170fb626fc20584d509ca25f4201841f0dc208dc0a5808907421b8c1f4828700ee04fc28985170a2a04b40148070805b0a2c208865080570a640034025800e005400dc173003302ac103875d02ba243c02d4015800e00b4002821b097e09bc43d82050cde149a009c123054a0bfc10982fa800f01ec04980010056004c00a87590ae21da400384d5004a1a6c01c801a800f01ec049802b002600543ac8025000215c43b480190d3600e40348117000e02f403640078c2e1c3c34d803d0c2a163403680a50e4200cc03a81f1000e05ec42381a7012a08f201ec03d0546123c18682610e5202940038487108e1e5c06a854b077609043fc4039943a0c442fb85f30b4e1f8c407848f038e071406840258032000403d8015031e02b42b88769004a12d425b81eb00ee044439080650a4e0d941cf87f9004e100c33887290fc2096451b8778804b0064000807b002600ac0128069007a023438780d904b21ca43a581e705b201ba012c019031e01ec00a8759002600ac0008093075600944fc80390e5217741e383f3028900e63bb82830eae024c336840f0232175c30c8311044e00d426f84d70276020c03c803700c6019c2c082030c1500de1d1840d0a7e25ea01ac311081e23bc4d9860b0c2a184c307852f07460e942e485b90b12237c0418037019e09e4139803501b6032c0f2814d039a017c0474037806e0e1c1af4035839e036c13c40258e1e049404288ff023d005603d80150d36099c3878019006a009405e4035802a01b2012c01900f6029407840158cca01ec00088e9003200b402880130002006403d807d004a01a420789f90eee0a0c04987570cda00ac394809b012e1d8401c84df09ae00540a68157038e12340a082dd0b4a038a00ac01900fa024c000802b002601ec336875713f20a0c3bb802500d21ca404d80970ec200e426a854b09ae137c1d08227081e00b425f80150bda17dc2f983010b4e1f8c29f885906f20c5c101857b00f200d200ac4d709be089c20783b112820b74041830d002a0e141c782bd07f60f742c08627036605d450b85950b8a186430384a308ba212c1e4824680730e84113840f13660c54044814b029a08ec03a83210bda17dc29e8038811326cc18b8315044e124430586130a7a0c042c4853f0762022204bc02d097e025c04e8103020a0a1a04ec721026e013c137409b80f600644fc87770e52089c03480130002103c049802d0eae))) (q (ReplayFast.packedGroup 4 0x2e3918061084e27044c18550800700042b48003001200042b782ed0dd6085400583ed026200c4006808708ea0c0c23d8111073a016c0fc81f5007e18dc0ad81a90a3e0772005c0030012009400987228013006c0038015015a06dc0048007000215bc17681f7000e000c000856f05da0024005803b00220054056801704c21cf400e801f024219ec0548844803f00240038057043605b4001800106061b7c16a82d3073a064c00f828908ee00bc21283b700d6010c0d2823a803f00041ac863b051a03fa00ec00307c21db43178443026618dc043848713110046003800300020e5c08981ef003e0fac31d84cb0f4211cc18c81210f920a22005c007001200042b782ed0006086c00a800b04c21cf44f480fc8017001c000856f05da002410d816d002a01fc00180230ea614ec41a818f0eea1a1c04982610e7a00743c1800b004218bc36f87b1008e0c9404083b303c601cc11480108043024c188805d009e0134099839d008e0b14013848f0042135c220827f03a1009e00080930c16184c2e48589008a14cc51740218126000429d848f092a135426f84d7029a070407f814109fa1644138401d843605b403f81ef097e065c26a8047060601544228841022a1dbc04a801d029602c42d08490802b001c000856f05da002404984c50262) (q (ReplayFast.packedGroup 3 0xbb40008569000604ac00482b1000a02640b9836301d90016000800d000215a40048003000a0ad400a40058006002415580188007006c001800504da1312001c01b002200240098003001e00560e4817d0aa217fc02940038dd6004c004801103b2001400180908027006c00284c504ce0162002c0110012172c0008569000a063c008800902e6099437b8722800b004400080090ad20054002825900250016098800505e61baa00ac1310da20d8c391401382621b4c1b1873c80230004006c56f00360bb2001c0010ad2000c005c0010ade0bb2001c0010ad20024001800d04ca06c4005400d800215a4262826d0005) (ReplayFast.packedGroup 1 0x6c9000e00042b4800b000a099400480030562097c04c865a800b00042b480010ade))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h28 h58 h60 h64 h66 h73 h113 h120
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u59 := (R u64 (R u60 (R u28 Z3059 28) 60) 64)
  have u52 := (R u64 (R u60 (R u28 Z3070 28) 60) 64)
  have u44 := (R u64 (R u60 (R u28 Z3071 28) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1209,(R u37 Z2294 37),Z3722⟩,⟨Z457,(R (R Z1499 u89 89) u125 125),(R u121 (R u113 Z2523 113) 121),Z3926⟩,⟨(R u71 Z736 71),(R Z1656 u128 128),Z2824,Z4010⟩,⟨Z950,(R u101 (R u71 Z1999 71) 101),Z3328,Z4109⟩⟩,⟨⟨Z156,Z1229,Z2362,Z3792⟩,⟨Z526,Z1532,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3949⟩,⟨Z794,(R (R Z1763 u66 66) u97 97),(R u120 Z2898 120),Z4029⟩,⟨Z1002,(R u57 Z2067 57),Z3436,Z4132⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u28 Z1346 28),Z2382,Z3873⟩,⟨(R Z593 u92 92),Z1550,(R Z2697 u124 124),Z3970⟩,⟨(R u65 Z843 65),Z1867,Z3158,Z4050⟩,⟨Z1083,(R (R Z2167 u105 105) u122 122),Z3570,Z4157⟩⟩,⟨⟨(R u7 Z341 7),(R u60 (R u28 Z1404 28) 60),Z2463,Z3902⟩,⟨Z675,Z1594,Z2773,Z3990⟩,⟨Z895,(R u101 Z1932 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4071⟩,⟨Z1128,Z2250,Z3665,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u120 Z1215 120),(R (R Z2325 u105 105) u125 125),Z3763⟩,⟨Z479,Z1505,(R u113 (R Z2537 u97 97) 113),Z3936⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1672 1) 37),(R u120 Z2837 120),Z4016⟩,⟨Z961,Z2024,Z3337,Z4115⟩⟩,⟨⟨Z185,(R u57 Z1253 57),Z2368,Z3821⟩,⟨(R Z541 u73 73),Z1536,Z2627,Z3953⟩,⟨Z799,(R Z1814 u97 97),(R (R u120 Z2909 120) u128 128),Z4035⟩,⟨(R Z1018 u92 92),(R u57 Z2080 57),Z3477,Z4138⟩⟩,⟨⟨(R u7 Z316 7),Z1384,Z2414,Z3879⟩,⟨(R Z598 u92 92),Z1568,(R Z2722 u49 49),Z3975⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1879 37),Z3204,Z4056⟩,⟨Z1097,Z2188,Z3589,Z1097⟩⟩,⟨⟨(R u71 Z366 71),(R u60 (R u28 Z1412 28) 60),Z2470,Z3906⟩,⟨Z685,Z1600,Z2788,Z3994⟩,⟨Z908,(R u101 Z1936 101),(R u64 (R u60 Z3265 60) 64),Z4077⟩,⟨(R u7 Z1149 7),Z2258,Z3690,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z1221 120),Z2345,Z3780⟩,⟨(R (R Z488 u66 66) u73 73),Z1515,(R (R (R Z2563 u49 49) u52 52) u58 58),Z3940⟩,⟨(R u71 Z751 71),Z1726,Z2858,Z4020⟩,⟨(R u28 Z972 28),(R u120 Z2051 120),Z3357,Z4119⟩⟩,⟨⟨(R Z190 u66 66),(R Z1313 u58 58),Z2372,Z3833⟩,⟨(R Z568 u44 44),Z1540,(R Z2645 u123 123),Z3959⟩,⟨Z803,(R (R Z1842 u44 44) u52 52),(R u57 Z2925 57),Z4040⟩,⟨Z1025,(R (R Z2140 u44 44) u58 58),Z3501,Z4145⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2424,Z3883⟩,⟨Z635,Z1583,(R u113 (R u101 Z2738 101) 113),Z3981⟩,⟨Z877,(R u101 Z1891 101),(R (R Z3208 u125 125) u128 128),Z4060⟩,⟨Z1102,(R (R Z2195 u44 44) u59 59),Z3613,Z1102⟩⟩,⟨⟨Z386,Z1468,Z2479,Z3916⟩,⟨Z696,(R u64 (R u28 Z1619 28) 64),(R u120 Z2793 120),Z4000⟩,⟨Z926,(R u101 Z1940 101),(R u64 (R u60 Z3276 60) 64),Z4089⟩,⟨(R u71 Z1165 71),Z2267,Z3710,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1225,Z2356,Z3786⟩,⟨Z500,Z1527,Z2579,Z3944⟩,⟨Z787,Z1749,(R u120 Z2891 120),Z4025⟩,⟨(R Z993 u52 52),Z2055,Z3385,Z4128⟩⟩,⟨⟨Z288,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2377,Z3854⟩,⟨Z577,Z1544,Z2683,Z3963⟩,⟨Z811,Z1857,(R u57 Z3112 57),Z4044⟩,⟨Z1060,Z2161,Z3534,Z4151⟩⟩,⟨⟨(R u71 Z332 71),(R u60 (R u28 Z1398 28) 60),Z2435,Z3896⟩,⟨Z652,Z1588,Z2762,Z3985⟩,⟨Z884,(R u101 Z1901 101),(R u64 Z3220 64),Z4067⟩,⟨Z1123,(R Z2218 u105 105),Z3654,Z1123⟩⟩,⟨⟨Z447,Z1472,(R Z2486 u128 128),Z3922⟩,⟨Z701,Z1635,Z2799,Z4006⟩,⟨Z938,(R u37 (R u7 Z1973 7) 37),Z3319,Z4103⟩,⟨(R u71 Z1172 71),(R Z2275 u124 124),Z3716,(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1210,(R u101 Z2304 101),Z3724⟩,⟨Z458,Z1500,(R u121 (R u113 Z2525 113) 121),Z3927⟩,⟨(R u71 Z739 71),(R (R Z1657 u92 92) u128 128),(R Z2830 u56 56),Z4011⟩,⟨Z952,(R u101 (R u71 Z2000 71) 101),Z3331,Z4112⟩⟩,⟨⟨Z157,(R u57 Z1239 57),Z2365,Z3805⟩,⟨Z529,Z1533,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3950⟩,⟨Z796,Z1765,(R u120 Z2901 120),Z4032⟩,⟨Z1006,(R u57 Z2070 57),Z3439,Z4133⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u28 Z1347 28),Z2409,Z3875⟩,⟨(R Z595 u92 92),Z1551,Z2700,Z3971⟩,⟨(R u113 (R u65 Z847 65) 113),Z1869,(R u64 Z3161 64),Z4053⟩,⟨Z1086,(R (R Z2168 u105 105) u122 122),Z3572,Z4160⟩⟩,⟨⟨(R u7 Z344 7),(R u60 (R u28 Z1407 28) 60),Z2465,Z3903⟩,⟨Z676,Z1595,(R u120 Z2780 120),Z3991⟩,⟨Z899,(R u101 Z1933 101),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4072⟩,⟨Z1129,Z2253,Z3670,Z1129⟩⟩⟩,⟨⟨⟨Z61,(R u120 Z1217 120),Z2329,Z3775⟩,⟨Z482,Z1508,Z2541,Z3937⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1677 1) 37),(R u120 Z2839 120),Z4017⟩,⟨Z966,Z2029,Z3338,Z4116⟩⟩,⟨⟨Z186,(R u57 Z1254 57),Z2369,Z3824⟩,⟨(R Z545 u73 73),Z1537,(R u113 Z2633 113),Z3954⟩,⟨Z800,(R Z1817 u97 97),(R (R u120 Z2910 120) u128 128),Z4036⟩,⟨(R Z1020 u92 92),Z2117,Z3479,Z4139⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1388 u89 89) u92 92),Z2415,Z3880⟩,⟨Z602,Z1580,(R u101 Z2729 101),Z3978⟩,⟨Z864,(R u37 Z1880 37),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4057⟩,⟨Z1098,(R (R Z2191 u44 44) u59 59),Z3591,Z1098⟩⟩,⟨⟨(R u71 Z367 71),(R u60 (R u28 Z1413 28) 60),Z2472,Z3908⟩,⟨Z688,Z1603,(R u120 Z2790 120),Z3997⟩,⟨(R Z913 u66 66),(R u101 Z1937 101),(R u64 Z3268 64),Z4078⟩,⟨(R u71 Z1158 71),Z2260,Z3696,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1222,Z2347,Z3782⟩,⟨(R (R Z491 u66 66) u73 73),Z1517,(R (R Z2564 u49 49) u52 52),Z3941⟩,⟨Z754,Z1728,(R u120 Z2886 120),Z4022⟩,⟨Z973,Z2052,Z3359,Z4120⟩⟩,⟨⟨Z261,Z1331,Z2374,Z3835⟩,⟨Z573,Z1541,Z2677,Z3960⟩,⟨Z804,(R (R Z1843 u44 44) u52 52),(R u57 Z2928 57),Z4041⟩,⟨Z1028,(R (R Z2141 u44 44) u58 58),Z3505,Z4146⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1392 u92 92) u123 123),Z2427,Z3884⟩,⟨Z641,Z1584,(R u101 Z2742 101),Z3982⟩,⟨Z880,(R u101 Z1892 101),(R (R Z3209 u122 122) u125 125),Z4063⟩,⟨Z1119,Z2201,Z3620,Z1119⟩⟩,⟨⟨Z410,Z1469,(R Z2482 u128 128),Z3919⟩,⟨Z697,(R u64 (R u28 Z1624 28) 64),(R u120 Z2794 120),Z4001⟩,⟨Z930,(R u101 Z1941 101),(R u64 (R u60 Z3277 60) 64),Z4091⟩,⟨(R u71 Z1167 71),(R Z2270 u124 124),Z3712,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z1226 120),Z2358,Z3787⟩,⟨Z503,Z1528,Z2583,Z3945⟩,⟨Z788,Z1752,(R u120 Z2892 120),Z4026⟩,⟨Z997,(R u120 Z2056 120),Z3388,Z4129⟩⟩,⟨⟨Z289,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2378,Z3861⟩,⟨Z579,Z1545,(R u120 Z2685 120),Z3964⟩,⟨(R u1 Z823 1),Z1860,(R u57 Z3118 57),Z4045⟩,⟨(R Z1072 u69 69),(R (R Z2164 u105 105) u122 122),Z3566,Z4152⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u28 Z1399 28),(R u64 Z2445 64),Z3898⟩,⟨Z657,Z1589,Z2770,Z3987⟩,⟨Z891,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z3237 u59 59),Z4068⟩,⟨Z1124,(R (R Z2219 u105 105) u123 123),Z3656,Z1124⟩⟩,⟨⟨Z451,(R (R Z1495 u89 89) u125 125),(R Z2487 u128 128),Z3923⟩,⟨Z702,Z1646,Z2804,Z4007⟩,⟨Z945,(R u37 (R u7 Z1974 7) 37),Z3321,Z4104⟩,⟨(R u71 Z1174 71),Z2276,Z3718,(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z1212 120),(R u101 Z2311 101),Z3756⟩,⟨Z459,Z1502,(R u121 (R u113 Z2529 113) 121),Z3930⟩,⟨(R u71 Z740 71),(R (R Z1658 u92 92) u128 128),(R u120 Z2834 120),Z4012⟩,⟨Z954,Z2011,Z3333,Z4113⟩⟩,⟨⟨Z162,(R u57 Z1242 57),Z2366,Z3818⟩,⟨Z538,Z1534,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3951⟩,⟨Z797,Z1773,(R (R u120 Z2906 120) u128 128),Z4033⟩,⟨Z1012,(R u57 Z2074 57),Z3454,Z4134⟩⟩,⟨⟨(R u7 Z306 7),(R u28 Z1349 28),Z2411,Z3876⟩,⟨(R Z596 u92 92),Z1553,(R u37 Z2703 37),Z3972⟩,⟨(R u65 Z849 65),Z1870,(R u64 Z3172 64),Z4054⟩,⟨Z1094,(R Z2169 u122 122),Z3574,Z4161⟩⟩,⟨⟨(R u71 Z362 71),(R u60 (R u28 Z1409 28) 60),Z2466,Z3904⟩,⟨Z677,Z1597,(R u120 Z2781 120),Z3992⟩,⟨Z901,(R u101 Z1934 101),(R (R Z3262 u123 123) u128 128),Z4073⟩,⟨(R u7 Z1146 7),Z2254,Z3674,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1219,Z2336,Z3776⟩,⟨Z485,Z1509,Z2560,Z3938⟩,⟨(R u71 Z748 71),Z1712,(R u120 Z2841 120),Z4018⟩,⟨Z969,(R Z2035 u56 56),Z3339,Z4117⟩⟩,⟨⟨Z187,Z1288,Z2370,Z3825⟩,⟨Z546,Z1538,(R u113 Z2636 113),Z3955⟩,⟨Z801,Z1818,(R (R u120 Z2911 120) u128 128),Z4038⟩,⟨(R Z1021 u92 92),Z2126,Z3485,Z4140⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2418,Z3881⟩,⟨Z605,Z1581,(R u113 (R u101 Z2732 101) 113),Z3979⟩,⟨Z871,(R u37 (R Z1888 u5 5) 37),(R (R (R Z3206 u122 122) u125 125) u128 128),Z4058⟩,⟨Z1100,(R (R Z2193 u44 44) u59 59),Z3593,Z1100⟩⟩,⟨⟨(R u71 Z368 71),(R u60 (R u28 Z1414 28) 60),Z2474,Z3909⟩,⟨Z689,Z1605,(R u120 Z2791 120),Z3998⟩,⟨(R Z915 u66 66),(R u101 Z1938 101),(R u64 (R u60 Z3270 60) 64),Z4085⟩,⟨(R u71 Z1161 71),Z2262,Z3707,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z1223 120),Z2348,Z3783⟩,⟨Z493,Z1519,(R (R (R Z2565 u49 49) u52 52) u58 58),Z3942⟩,⟨Z758,Z1729,(R u120 Z2888 120),Z4023⟩,⟨(R u28 Z975 28),(R u120 Z2053 120),Z3382,Z4121⟩⟩,⟨⟨Z264,(R (R Z1335 u89 89) u92 92),Z2375,Z3837⟩,⟨Z574,Z1542,(R u120 Z2679 120),Z3961⟩,⟨Z805,(R (R Z1844 u44 44) u52 52),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z4042⟩,⟨Z1032,(R (R Z2143 u44 44) u58 58),Z3506,Z4147⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1393 u89 89) u123 123),Z2430,Z3885⟩,⟨(R (R Z646 u69 69) u73 73),Z1585,Z2753,Z3983⟩,⟨Z882,(R u101 Z1895 101),Z3211,Z4064⟩,⟨Z1120,Z2203,Z3652,Z1120⟩⟩,⟨⟨Z440,Z1470,(R Z2484 u128 128),Z3920⟩,⟨Z698,(R u64 (R u28 Z1625 28) 64),(R u120 Z2795 120),Z4002⟩,⟨Z932,(R u37 (R u7 Z1962 7) 37),(R u64 (R u60 Z3283 60) 64),Z4099⟩,⟨(R u71 Z1169 71),(R Z2273 u124 124),Z3713,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨Z141,(R u120 Z1227 120),Z2359,Z3789⟩,⟨Z509,Z1530,Z2586,Z3946⟩,⟨Z790,Z1755,(R u120 Z2895 120),Z4027⟩,⟨Z999,(R u120 Z2057 120),Z3390,Z4130⟩⟩,⟨⟨Z293,(R (R Z1339 u89 89) u122 122),Z2380,Z3866⟩,⟨Z581,Z1546,(R u120 Z2686 120),Z3965⟩,⟨(R Z833 u49 49),Z1865,(R u57 Z3123 57),Z4048⟩,⟨(R Z1075 u69 69),(R Z2165 u105 105),Z3568,Z4153⟩⟩,⟨⟨Z334,(R u60 (R u28 Z1401 28) 60),(R Z2457 u44 44),Z3899⟩,⟨Z661,Z1590,Z2771,Z3988⟩,⟨Z892,Z1905,Z3257,Z4069⟩,⟨Z1125,(R (R Z2220 u105 105) u123 123),Z3658,Z1125⟩⟩,⟨⟨Z452,(R (R Z1496 u89 89) u125 125),(R u121 (R u113 Z2516 113) 121),Z3924⟩,⟨(R u7 Z723 7),(R (R Z1654 u92 92) u128 128),Z2806,Z4008⟩,⟨Z947,(R u101 (R u71 Z1988 71) 101),Z3322,Z4105⟩,⟨(R u71 Z1175 71),(R u37 Z2281 37),Z3719,(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1213,(R u101 Z2317 101),Z3759⟩,⟨Z478,Z1504,(R u121 (R u113 Z2532 113) 121),Z3935⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1666 1) 37),(R u120 Z2836 120),Z4015⟩,⟨Z958,Z2022,Z3336,Z4114⟩⟩,⟨⟨Z184,(R u57 Z1248 57),Z2367,Z3820⟩,⟨(R Z540 u73 73),Z1535,(R (R Z2619 u52 52) u59 59),Z3952⟩,⟨Z798,(R Z1813 u97 97),(R (R u120 Z2907 120) u128 128),Z4034⟩,⟨(R Z1017 u92 92),(R u57 Z2076 57),Z3458,Z4135⟩⟩,⟨⟨(R u7 Z315 7),(R Z1367 u59 59),Z2412,Z3877⟩,⟨(R Z597 u92 92),Z1566,(R u37 Z2710 37),Z3973⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1873 37),(R Z3183 u58 58),Z4055⟩,⟨Z1095,Z2170,Z3586,Z4167⟩⟩,⟨⟨(R u71 Z365 71),(R u60 (R u28 Z1410 28) 60),Z2468,Z3905⟩,⟨Z678,Z1598,(R u120 Z2783 120),Z3993⟩,⟨Z905,(R u101 Z1935 101),(R (R Z3263 u123 123) u125 125),Z4074⟩,⟨(R u7 Z1148 7),Z2256,Z3689,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1220,Z2342,Z3778⟩,⟨(R (R Z487 u66 66) u73 73),Z1510,(R (R (R Z2562 u49 49) u52 52) u58 58),Z3939⟩,⟨(R u71 Z749 71),Z1724,Z2847,Z4019⟩,⟨Z970,(R u120 Z2049 120),Z3351,Z4118⟩⟩,⟨⟨(R Z189 u66 66),(R u28 Z1291 28),Z2371,Z3830⟩,⟨(R u28 Z554 28),Z1539,Z2639,Z3958⟩,⟨Z802,(R (R Z1839 u44 44) u52 52),(R u57 Z2924 57),Z4039⟩,⟨(R Z1022 u92 92),(R (R Z2138 u44 44) u58 58),Z3500,Z4142⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2420,Z3882⟩,⟨Z609,Z1582,(R u101 Z2736 101),Z3980⟩,⟨Z875,(R u101 Z1889 101),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4059⟩,⟨Z1101,(R (R Z2194 u44 44) u59 59),Z3596,Z1101⟩⟩,⟨⟨(R u71 Z369 71),(R u28 Z1415 28),Z2476,Z3910⟩,⟨Z695,Z1606,(R u120 Z2792 120),Z3999⟩,⟨Z917,(R u101 Z1939 101),(R u64 (R u60 Z3271 60) 64),Z4087⟩,⟨(R u71 Z1163 71),Z2264,Z3708,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z1224 120),Z2349,Z3784⟩,⟨Z497,Z1520,(R u113 Z2568 113),Z3943⟩,⟨Z771,Z1732,(R u120 Z2889 120),Z4024⟩,⟨(R u28 Z987 28),(R u120 Z2054 120),Z3384,Z4123⟩⟩,⟨⟨Z267,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2376,Z3840⟩,⟨Z576,Z1543,(R u120 Z2680 120),Z3962⟩,⟨Z808,Z1854,(R u57 Z3111 57),Z4043⟩,⟨Z1054,Z2156,Z3514,Z4148⟩⟩,⟨⟨(R u71 Z331 71),(R u28 Z1395 28),Z2434,Z3895⟩,⟨(R (R Z647 u69 69) u73 73),Z1586,Z2760,Z3984⟩,⟨Z883,(R u101 Z1896 101),(R u64 Z3219 64),Z4065⟩,⟨Z1122,(R (R Z2217 u105 105) u123 123),Z3653,Z1122⟩⟩,⟨⟨Z441,Z1471,(R Z2485 u128 128),Z3921⟩,⟨Z700,Z1634,Z2796,Z4005⟩,⟨Z935,(R u37 (R u7 Z1971 7) 37),Z3317,Z4101⟩,⟨(R u71 Z1171 71),(R Z2274 u124 124),Z3715,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨Z154,(R u120 Z1228 120),Z2361,Z3791⟩,⟨Z525,Z1531,Z2594,Z3948⟩,⟨Z791,(R (R Z1761 u66 66) u97 97),(R u120 Z2897 120),Z4028⟩,⟨Z1000,Z2059,Z3410,Z4131⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1341,Z2381,Z3868⟩,⟨Z583,Z1547,(R u120 Z2692 120),Z3968⟩,⟨(R u65 Z840 65),Z1866,(R u57 Z3124 57),Z4049⟩,⟨Z1076,(R (R Z2166 u105 105) u122 122),Z3569,Z4156⟩⟩,⟨⟨(R u7 Z340 7),(R u60 (R u28 Z1403 28) 60),Z2462,Z3900⟩,⟨Z670,Z1592,Z2772,Z3989⟩,⟨Z894,Z1931,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4070⟩,⟨Z1126,(R (R Z2222 u105 105) u123 123),Z3663,Z1126⟩⟩,⟨⟨Z453,(R (R Z1498 u89 89) u125 125),(R u121 (R u113 Z2519 113) 121),Z3925⟩,⟨(R u71 Z733 71),(R (R Z1655 u92 92) u128 128),Z2817,Z4009⟩,⟨Z948,(R u101 (R u71 Z1997 71) 101),Z3325,Z4107⟩,⟨Z1182,(R u37 Z2285 37),Z3721,Z1182⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
