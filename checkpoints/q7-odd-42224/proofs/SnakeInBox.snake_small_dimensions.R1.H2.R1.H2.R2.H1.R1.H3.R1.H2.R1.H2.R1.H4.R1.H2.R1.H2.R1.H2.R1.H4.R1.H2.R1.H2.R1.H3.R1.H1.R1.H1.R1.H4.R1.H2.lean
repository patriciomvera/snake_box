import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2459595 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10469531676) (lf 155653) (lf 155653)) (lf 8707709976289488486540) (lf 132506252353741) (lf 1007667)) (node (node (lf 5435957257) (lf 126456320278586) (lf 5435957257) (lf 5435957257)) (lf 4362510361) (lf 68725987057693) (lf 3187075)) (node (node (lf 121506572230805) (lf 139653010145376) (lf 121506572230805) (lf 121506572230805)) (lf 11732417495893935505438) (lf 108203214782563847118798918) (lf 3326269)) (node (lf 125906229436549) (lf 48933703852101) (lf 132507057873125) (lf 3457393))) (node (node (node (lf 13221568645) (lf 11274838056) (lf 13221568645) (lf 13221568645)) (lf 16040452267) (lf 51132995510293) (lf 206716105719896)) (node (node (lf 5570207763) (lf 13422362691) (lf 5570207763) (lf 5570207763)) (lf 94905178124557991190806554) (lf 9298167940976811344076) (lf 3326217)) (node (lf 53328528793629) (lf 4362575921) (lf 62129454243881) (lf 3162443)) (node (lf 3288670245) (lf 876623) (lf 62129856929895) (lf 3375485))) (node (node (node (lf 79791760605864921497911300) (lf 13087637548) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 91882494649641645491159056) (lf 5973385289) (lf 17249050861)) (node (node (lf 99516339626117) (lf 13422420040) (lf 99516339626117) (lf 99516339626117)) (lf 35738221977645) (lf 12986944728738600517712) (lf 3522845)) (node (lf 2886000675) (lf 565315) (lf 132506789404841) (lf 3424597)) (node (lf 96218878664867) (lf 5167947789) (lf 8855513644349823500462) (lf 11543085063))) (node (node (node (lf 112711552868493) (lf 12080242740) (lf 112711552868493) (lf 112711552868493)) (lf 132504104607889) (lf 14967087323) (lf 140754602934462)) (node (node (lf 10404224882845128286226) (lf 16107044943) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100906021045) (lf 6913040483) (lf 3326251)) (node (lf 55528357404677) (lf 112713432342661) (lf 62129722712165) (lf 3391845)) (node (lf 59927477755949) (lf 909391) (lf 141303419347177) (lf 1597464)))) (node (node (node (node (lf 1597573) (lf 13892812828) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 132506252353681) (lf 13651140118577370775602)) (node (node (lf 9731940489) (lf 12885450816) (lf 9731940489) (lf 9731940489)) (lf 434201) (lf 123709890978005) (lf 3285391)) (node (node (lf 6936696433977169445004) (lf 139653278580836) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12953575599) (lf 130857454854342) (lf 3547567)) (node (lf 56627600613411) (lf 99135754527527676485877768) (lf 139104127639725) (lf 3391859))) (node (node (node (lf 13221666949) (lf 13892911144) (lf 13221666949) (lf 13221666949)) (lf 8781505959783715651750) (lf 12544200348022960848916) (lf 8389615675)) (node (node (lf 46730922074131) (lf 1695939) (lf 46730922074131) (lf 46730922074131)) (lf 855787295844155546) (lf 9298167940976408625308) (lf 3244303)) (node (lf 53328528777233) (lf 106115691421857) (lf 62129454227529) (lf 3293515)) (node (lf 792726454291169416) (lf 1794253) (lf 69826572574767) (lf 3473789))) (node (node (node (lf 110512261177481) (lf 116559775957036) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783081) (lf 53332287234073) (lf 2089087)) (node (node (lf 116558702747780) (lf 125357748158536) (lf 116558702747780) (lf 116558702747780)) (lf 68723839311901) (lf 123710025212113) (lf 3178789)) (node (lf 11476983971) (lf 1614019) (lf 128108474212521) (lf 3359067)) (node (lf 129204227498147) (lf 14832771277) (lf 62129856946257) (lf 15033171975))) (node (node (node (lf 647185) (lf 125356405981236) (lf 647185) (lf 647185)) (lf 3959840803) (lf 1810525) (lf 141304359002337)) (node (node (lf 12483526811) (lf 17046683727) (lf 12483526811) (lf 12483526811)) (lf 139101174472885) (lf 1876069) (lf 3309873)) (node (lf 125905424130211) (lf 8412670172896167502018) (lf 59930565189677) (lf 3539301)) (node (lf 90673421184014633310388236) (lf 1958095) (lf 9445818464107210014928) (lf 14227767320)))) (node (node (node (node (lf 4630618117) (lf 126454307012636) (lf 4630618117) (lf 4630618117)) (lf 4228243495) (lf 5704933395) (lf 1876181)) (node (node (lf 10805715081) (lf 13893107776) (lf 10805715081) (lf 10805715081)) (lf 1531963) (lf 139103053766813) (lf 3416479)) (node (node (lf 8117414157133615890572) (lf 138554572243056) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 17114325179) (lf 130857387475110) (lf 3211591)) (node (lf 127004935774371) (lf 7969930299079227113608) (lf 139104396091565) (lf 3408249))) (node (node (node (lf 319495) (lf 126455112319016) (lf 319495) (lf 319495)) (lf 35737416605713) (lf 1827033) (lf 8255266875)) (node (node (lf 29139004497941) (lf 15301640259) (lf 29139004497941) (lf 29139004497941)) (lf 35738222026797) (lf 12913153249393756454942) (lf 3440913)) (node (lf 106113677893777) (lf 141300197728433) (lf 57731139051561) (lf 3211601)) (node (lf 1044931881915941000) (lf 1794243) (lf 140203907735787) (lf 3383707))) (node (node (node (lf 24740957921293) (lf 131952938975276) (lf 24740957921293) (lf 24740957921293)) (lf 97318390276241) (lf 14564368585) (lf 14093884496544902398014)) (node (node (lf 1677893641) (lf 14227767375) (lf 1677893641) (lf 1677893641)) (lf 68723570745373) (lf 123709890896033) (lf 3211559)) (node (lf 29140078338083) (lf 55530505183301) (lf 1925227) (lf 3318163)) (node (lf 1053937981860438178) (lf 15906480325) (lf 13577312605488510992432) (lf 17046683655))) (node (node (node (lf 9961593105864873607174) (lf 139650057355316) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557072917) (lf 68725718605909) (lf 141304358772929)) (node (node (lf 18143888236565) (lf 126458065109076) (lf 18143888236565) (lf 18143888236565)) (lf 103915996946589) (lf 59930162274341) (lf 3473717)) (node (lf 99517413531813) (lf 1630279) (lf 62129722662957) (lf 3359083)) (node (lf 130304812884139) (lf 62128917192777) (lf 9445818464106941382832) (lf 16107044888)))) (node (node (node (node (lf 78582687194285503361908741) (lf 94569274638376) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12819243183) (lf 51132995625029) (lf 974951)) (node (node (lf 14027071633) (lf 126456722931776) (lf 14027071633) (lf 14027071633)) (lf 94905178124558541550665770) (lf 139103322218653) (lf 3547567)) (node (lf 6375858207) (lf 1581121) (lf 57731273498697) (lf 3375433)) (node (lf 15503515811) (lf 8560262142083443753096) (lf 9298240007368016167116) (lf 3506553))) (node (node (node (lf 40133852209157) (lf 98967589650476) (lf 40133852209157) (lf 40133852209157)) (lf 62125695639569) (lf 1777753) (lf 1711436586065690684)) (node (node (lf 29139004465157) (lf 16107724912) (lf 29139004465157) (lf 29139004465157)) (lf 68723570860085) (lf 17114603743) (lf 3522841)) (node (lf 123156108116112) (lf 1153027620231151776) (lf 132506789404901) (lf 3342673)) (node (lf 58827831877675) (lf 5436448837) (lf 140203907735727) (lf 3506559))) (node (node (node (lf 9887797121271134789636) (lf 105565196386356) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132503030833297) (lf 1794139) (lf 141304358887615)) (node (node (lf 32437673631771) (lf 15301640271) (lf 32437673631771) (lf 32437673631771)) (lf 106115557187741) (lf 8302034753247350751392) (lf 3408169)) (node (lf 55528894308389) (lf 55531042021381) (lf 15906726059) (lf 3440993)) (node (lf 33538393350187) (lf 1695823) (lf 141303419363565) (lf 12080021528))) (node (node (node (lf 13825851536) (lf 13893058618) (lf 13825851536) (lf 13825851536)) (lf 103366241058964) (lf 68725987057749) (lf 141303419248833)) (node (node (lf 85837127663780156267462668) (lf 125359358771296) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 69823350956079) (lf 13134568226422339960868) (lf 3391803)) (node (lf 125906229469349) (lf 1035941177416278210) (lf 68726792429645) (lf 3285391)) (node (lf 130304812884109) (lf 101553310987325458780586000) (lf 974931) (lf 94568469331996))))) (node (node (node (node (node (lf 286739) (lf 13087506460) (lf 286739) (lf 286739)) (lf 8707709974640019669132) (lf 132506252353737) (lf 811091)) (node (node (lf 5436088337) (lf 131953878499386) (lf 5436088337) (lf 5436088337)) (lf 532533) (lf 68725718556749) (lf 3195139)) (node (node (lf 88521223348365) (lf 126459138850916) (lf 88521223348365) (lf 88521223348365)) (lf 12953575611) (lf 108203214782563847118798886) (lf 3277119)) (node (lf 8412526037914533249156) (lf 57729796874309) (lf 139104396091627) (lf 3482023))) (node (node (node (lf 10000375941) (lf 13087604776) (lf 10000375941) (lf 10000375941)) (lf 12819226791) (lf 12544200349672429731908) (lf 8523849851)) (node (node (lf 5570256915) (lf 13423370312) (lf 5570256915) (lf 5570256915)) (lf 105015911211163) (lf 8265136760400524181660) (lf 3178765)) (node (lf 53328528793625) (lf 4362575905) (lf 7047274569) (lf 3195211)) (node (lf 89464347790445215167578120) (lf 12175328519692063703106) (lf 69826572574827) (lf 3391869))) (node (node (node (lf 92918464454789) (lf 109962706092076) (lf 92918464454789) (lf 92918464454789)) (lf 97318524526761) (lf 48933972287513) (lf 16980484317)) (node (node (lf 117108525670533) (lf 13893173320) (lf 117108525670533) (lf 117108525670533)) (lf 68723839311925) (lf 12986944728738600517664) (lf 3178785)) (node (lf 87650737709102135901454371) (lf 581699) (lf 128108608430249) (lf 3473749)) (node (lf 102816082665643) (lf 7315628109) (lf 9372026984762097385646) (lf 12080021511))) (node (node (node (lf 95118293049477) (lf 13893009460) (lf 95118293049477) (lf 95118293049477)) (lf 8855234388183685070992) (lf 14832853147) (lf 1153061708313116862)) (node (node (lf 10404368998033204142098) (lf 16107823216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399599773) (lf 7181475939) (lf 3457325)) (node (lf 88253503491431971867082756) (lf 117111478853765) (lf 68727060930667) (lf 3424613)) (node (lf 59927477723173) (lf 1712335) (lf 141303419347153) (lf 13422362648)))) (node (node (node (node (lf 1597603) (lf 116558702215196) (lf 1597603) (lf 1597603)) (lf 7449485359) (lf 8265082710607389065360) (lf 2072805)) (node (node (lf 10805715085) (lf 13087801408) (lf 10805715085) (lf 10805715085)) (lf 532521) (lf 139103322218715) (lf 3293443)) (node (node (lf 8117414157133615939732) (lf 131956831289446) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 17114341567) (lf 130857454854310) (lf 3178821)) (node (lf 10846892702916925472774) (lf 99135754527527676485861384) (lf 139104396091621) (lf 3424627))) (node (node (node (lf 13221798021) (lf 116559507521576) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 12544200349672429617172) (lf 8523833451)) (node (node (lf 46731190509587) (lf 14227767363) (lf 46731190509587) (lf 46731190509587)) (lf 103366643761306) (lf 1826911) (lf 3260687)) (node (lf 53330676293661) (lf 141300197744829) (lf 62129454227497) (lf 3342667)) (node (lf 1044931881915957412) (lf 1925325) (lf 69826438324327) (lf 3506557))) (node (node (node (lf 92368641532036) (lf 123156845821996) (lf 92368641532036) (lf 92368641532036)) (lf 132503030849705) (lf 6510288921) (lf 69826438225983)) (node (node (lf 116560313417877) (lf 131954818023496) (lf 116560313417877) (lf 116560313417877)) (lf 33538661785629) (lf 141302345490653) (lf 3227941)) (node (lf 93469629776035) (lf 1630403) (lf 132506789159081) (lf 3211615)) (node (lf 129205167038635) (lf 15906513101) (lf 62129856913489) (lf 15301640199))) (node (node (node (lf 253959) (lf 126455917625396) (lf 253959) (lf 253959)) (lf 3959840787) (lf 53332555817045) (lf 141304359002305)) (node (node (lf 14631010459) (lf 17047347326) (lf 14631010459) (lf 14631010459)) (lf 106115557073053) (lf 59930162520133) (lf 3326257)) (node (lf 99517413499043) (lf 7822338331541218279556) (lf 68726792478765) (lf 3359079)) (node (lf 90673421238059478307602444) (lf 1712209) (lf 9445818464107210014896) (lf 15033171992)))) (node (node (node (node (lf 2483200005) (lf 131951865233436) (lf 2483200005) (lf 2483200005)) (lf 7449468967) (lf 12470404363979179180050) (lf 1876149)) (node (node (lf 11879456905) (lf 116561118134336) (lf 11879456905) (lf 11879456905)) (lf 34638710399027) (lf 123709890928797) (lf 3449251)) (node (node (lf 4228128799) (lf 139654083887216) (lf 4228128799) (lf 4228128799)) (lf 140200551866543) (lf 1908841) (lf 3227975)) (node (lf 11745435815) (lf 8560226109437932765320) (lf 132507057627309) (lf 3424633))) (node (node (node (lf 581639) (lf 131952670539816) (lf 581639) (lf 581639)) (lf 62126769446957) (lf 1777863) (lf 8255135803)) (node (node (lf 46731190542357) (lf 15302418532) (lf 46731190542357) (lf 46731190542357)) (lf 68723839311931) (lf 12913288357382577569822) (lf 3408153)) (node (lf 123705863938193) (lf 141300197728417) (lf 7584161865) (lf 3244369)) (node (lf 1400875) (lf 1925339) (lf 132507192090799) (lf 3408255))) (node (node (node (lf 24740957888517) (lf 138550008840236) (lf 24740957888517) (lf 24740957888517)) (lf 132503030833321) (lf 15101272265) (lf 14093884496544365527102)) (node (node (lf 2214797321) (lf 14228774996) (lf 2214797321) (lf 2214797321)) (lf 95507501207548606221221916) (lf 141302345474209) (lf 3227943)) (node (lf 55528357404707) (lf 55531042054213) (lf 7449960491) (lf 3342687)) (node (lf 1053944579064430763) (lf 13758931085) (lf 13577312605488242360368) (lf 10469212184))) (node (node (node (lf 1433745) (lf 105565599039546) (lf 1433745) (lf 1433745)) (lf 33538661720085) (lf 51133398294557) (lf 141304224686305)) (node (node (lf 51131384569883) (lf 131955623329876) (lf 51131384569883) (lf 51131384569883)) (lf 9298010295745849426076) (lf 13134568226422340206660) (lf 3506485)) (node (lf 95119098552453) (lf 12027628456416746422278) (lf 68727060930637) (lf 3391851)) (node (lf 130303739125901) (lf 53331750363153) (lf 9445818463007429755056) (lf 16912449560)))) (node (node (node (node (lf 9463472261) (lf 98967321215016) (lf 9463472261) (lf 9463472261)) (lf 16040468655) (lf 46734814781461) (lf 8523800679)) (node (node (lf 14027202705) (lf 131954281152576) (lf 14027202705) (lf 14027202705)) (lf 94905178124558541550665754) (lf 121510330736797) (lf 3178761)) (node (lf 1318945) (lf 4362592317) (lf 57731273498665) (lf 3408201)) (node (lf 15503581351) (lf 647245) (lf 9298240007368015970476) (lf 3539321))) (node (node (node (lf 40133852274697) (lf 102266124582956) (lf 40133852274697) (lf 40133852274697)) (lf 91880723694654925561987088) (lf 53332287332425) (lf 1711436586065559612)) (node (node (lf 46731190509573) (lf 16912449603) (lf 46731190509573) (lf 46731190509573)) (lf 33539064438813) (lf 17114587355) (lf 3195163)) (node (lf 1335331) (lf 9445602264933595480224) (lf 128108608659657) (lf 3227987)) (node (lf 10994520702001000833058) (lf 5436448781) (lf 131407411994799) (lf 196615))) (node (node (node (lf 86321394720901) (lf 12080144436) (lf 86321394720901) (lf 86321394720901)) (lf 106114751733905) (lf 6376104027) (lf 140203773386943)) (node (node (lf 32437539397651) (lf 15302516836) (lf 32437539397651) (lf 32437539397651)) (lf 139101174472891) (lf 9445746397716005126304) (lf 3522857)) (node (lf 55528088969221) (lf 97926090784102505085681668) (lf 16040943787) (lf 3490145)) (node (lf 59926403964965) (lf 663631) (lf 132507192107217) (lf 12482723864))) (node (node (node (lf 1187857) (lf 116560715481146) (lf 1187857) (lf 1187857)) (lf 1564839) (lf 53332555767837) (lf 1157564759124345056)) (node (node (lf 85837127663781805736230924) (lf 126458870415456) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823350956063) (lf 15369543845) (lf 3522875)) (node (lf 125905424130181) (lf 1646665) (lf 68726792429613) (lf 3375473)) (node (lf 6936768500368374268044) (lf 101553901283135817486237712) (lf 974899) (lf 98966515908636))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109961632350236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8707709976289488437388) (lf 123709085524113) (lf 811059)) (node (node (lf 5436219409) (lf 138550948364346) (lf 5436219409) (lf 5436219409)) (lf 3557105689) (lf 51132995575837) (lf 3227907)) (node (node (lf 121508719763613) (lf 131956697071716) (lf 121508719763613) (lf 121508719763613)) (lf 106115691405487) (lf 108203214755541699262988326) (lf 3350935)) (node (lf 8412526040113556504708) (lf 99135754527527676485877828) (lf 132507057873069) (lf 3506545))) (node (node (node (lf 13221601413) (lf 109962437656616) (lf 13221601413) (lf 13221601413)) (lf 16040452263) (lf 12544200349672429731860) (lf 8389615723)) (node (node (lf 1220629) (lf 1695811) (lf 1220629) (lf 1220629)) (lf 104466222637226) (lf 9298167940976811344028) (lf 3162383)) (node (lf 53328528777241) (lf 11806208975238779502624) (lf 7047274537) (lf 3244363)) (node (lf 128104447402149) (lf 1695949) (lf 69826572574823) (lf 3416479))) (node (node (node (lf 110510650499205) (lf 11543371820) (lf 110510650499205) (lf 110510650499205)) (lf 106114751783085) (lf 5973385241) (lf 16980353213)) (node (node (lf 117110136348821) (lf 116561655005256) (lf 117110136348821) (lf 117110136348821)) (lf 35738221912093) (lf 12986944728738332016672) (lf 3326241)) (node (lf 11208532131) (lf 680003) (lf 132506789388489) (lf 3490133)) (node (lf 129204361732267) (lf 100344827939109294114897932) (lf 9372022478413690945710) (lf 12885426183))) (node (node (node (lf 112711552966797) (lf 116560312827956) (lf 112711552966797) (lf 112711552966797)) (lf 8855301943827497320592) (lf 14967070875) (lf 140203706269886)) (node (node (lf 10404369013426501148690) (lf 16912449615) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115557138605) (lf 6778806307) (lf 3522861)) (node (lf 95119098552483) (lf 125907571875973) (lf 62129722712109) (lf 3457381)) (node (lf 59926403915789) (lf 1695943) (lf 132507057660081) (lf 647192)))) (node (node (node (node (lf 13020446852) (lf 123155772080156) (lf 13020446852) (lf 13020446852)) (lf 4228243499) (lf 8855378520966094717072) (lf 2072789)) (node (node (lf 11879456909) (lf 109964048269376) (lf 11879456909) (lf 11879456909)) (lf 532505) (lf 123709890977949) (lf 3326211)) (node (node (lf 8117414157133615939724) (lf 138553901154406) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 140200686117039) (lf 127558852591782) (lf 3195205)) (node (lf 10847144907794593103878) (lf 119310502125705) (lf 132507057823917) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 123156577386536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62125695688749) (lf 990910679573102740) (lf 8523833435)) (node (node (lf 46732801122323) (lf 14228676692) (lf 46732801122323) (lf 46732801122323)) (lf 104466155389082) (lf 69825498701915) (lf 3293455)) (node (lf 53328528744465) (lf 141300197744817) (lf 7047258185) (lf 3457357)) (node (lf 1044928033423917192) (lf 1794255) (lf 69826438291503) (lf 3539325))) (node (node (node (lf 109960827576452) (lf 125355869110316) (lf 109960827576452) (lf 109960827576452)) (lf 132504104607919) (lf 5973286937) (lf 14093884496544902529118)) (node (node (lf 116560313360516) (lf 138551887888456) (lf 116560313360516) (lf 116560313360516)) (lf 68723570810925) (lf 123710025212065) (lf 3309861)) (node (lf 1351717) (lf 1613893) (lf 1080992019110461640) (lf 3244383)) (node (lf 129205167055019) (lf 14027432077) (lf 62129856716849) (lf 15435874311))) (node (node (node (lf 647199) (lf 131953475846196) (lf 647199) (lf 647199)) (lf 1482805) (lf 68725987057755) (lf 141304358904033)) (node (node (lf 14631256219) (lf 123159530176596) (lf 14631256219) (lf 14631256219)) (lf 139101174472877) (lf 55531981545509) (lf 3391797)) (node (lf 125905692565667) (lf 8412670170696942895236) (lf 68727060930661) (lf 3408231)) (node (lf 130304007577771) (lf 53331750395977) (lf 8892402629997261095088) (lf 15301640216)))) (node (node (node (node (lf 4630683653) (lf 138548935098396) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 1744981) (lf 1745077)) (node (node (lf 14026940553) (lf 123158187999296) (lf 14026940553) (lf 14026940553)) (lf 34638710399019) (lf 139103322218701) (lf 3514795)) (node (node (lf 6375612447) (lf 139654889193596) (lf 6375612447) (lf 6375612447)) (lf 17114325167) (lf 62129454243941) (lf 3293511)) (node (lf 15503532199) (lf 8560262138234951729288) (lf 130307497500845) (lf 3449251))) (node (node (node (lf 1122313) (lf 138549740404776) (lf 1122313) (lf 1122313)) (lf 62125695672337) (lf 1827015) (lf 2072701)) (node (node (lf 46730922074117) (lf 15435874371) (lf 46730922074117) (lf 46730922074117)) (lf 33539064504365) (lf 15101321435) (lf 3473689)) (node (lf 123708011454621) (lf 869299194305052832) (lf 7584161833) (lf 3260753)) (node (lf 32438747504683) (lf 1053962173398220994) (lf 140203907735783) (lf 3441023))) (node (node (node (lf 42334217805837) (lf 139649520484396) (lf 42334217805837) (lf 42334217805837)) (lf 106114751766673) (lf 123709622493385) (lf 14093884494345342271550)) (node (node (lf 10330573015638421438472) (lf 15033172047) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 106115557187765) (lf 141302345441441) (lf 3309863)) (node (lf 55528894275619) (lf 55530236715013) (lf 109412288176133265261609002) (lf 3375457)) (node (lf 1053944579064422562) (lf 15906611405) (lf 13577312604388730732592) (lf 11274616856))) (node (node (node (lf 1695889) (lf 13087752250) (lf 1695889) (lf 1695889)) (lf 11363464594523139899412) (lf 68725718605853) (lf 141304224686273)) (node (node (lf 85835946946058649289785356) (lf 138552693194836) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1564735) (lf 13134568226422340206628) (lf 3522869)) (node (lf 125905692598437) (lf 12027736546106338197510) (lf 68727060930605) (lf 3441003)) (node (lf 97318390243469) (lf 62127843385361) (lf 1007735) (lf 17046683672)))) (node (node (node (node (lf 10000343173) (lf 102265856147496) (lf 10000343173) (lf 10000343173)) (lf 11745452199) (lf 51133264076869) (lf 974937)) (node (node (lf 7674638256168252833928) (lf 138551351017536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 94905178124558541550600218) (lf 139103053717661) (lf 3211529)) (node (lf 18144022470681) (lf 4362592305) (lf 7584161895) (lf 3457353)) (node (lf 1035923583082487970) (lf 745549) (lf 9298226494919463764140) (lf 3187075))) (node (node (node (lf 79790579942186610048679940) (lf 105564659515436) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 91882494649641645491191848) (lf 6510288981) (lf 14020088513050138345532)) (node (node (lf 46732801187861) (lf 16913031292) (lf 46732801187861) (lf 46732801187861)) (lf 68723570860077) (lf 1144037465621479630) (lf 3244315)) (node (lf 2617548835) (lf 1153027620231053472) (lf 128108608659625) (lf 3277139)) (node (lf 10994736874783114616866) (lf 6241755205) (lf 140203773452463) (lf 10469212167))) (node (node (node (lf 95117487743109) (lf 13087703092) (lf 95117487743109) (lf 95117487743109)) (lf 132504104607913) (lf 6107586587) (lf 140754603065566)) (node (node (lf 50031738724379) (lf 15435874383) (lf 50031738724379) (lf 50031738724379)) (lf 103916399665325) (lf 9445746397715736690848) (lf 3195179)) (node (lf 29140078338053) (lf 97926681079912863791333380) (lf 130857723322538) (lf 3514795)) (node (lf 33538393350181) (lf 647239) (lf 132507192107185) (lf 12885426200))) (node (node (node (lf 5435957261) (lf 123157785346106) (lf 5435957261) (lf 5435957261)) (lf 1556646) (lf 68725987057741) (lf 1157564759124213952)) (node (node (lf 88521223397517) (lf 131956428636256) (lf 88521223397517) (lf 88521223397517)) (lf 69823216705583) (lf 1062977070777794724) (lf 3244349)) (node (lf 99517413499013) (lf 44535120453701) (lf 59930162339885) (lf 3408241)) (node (lf 8707709976289488486564) (lf 123709085556937) (lf 1007715) (lf 102265050841116))))) (node (node (node (node (node (lf 1335429) (lf 10469629980) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 132505178546321) (lf 679987)) (node (node (lf 82209907429036952849055752) (lf 139650460008506) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 434217) (lf 68725718556701) (lf 3252619)) (node (node (lf 121508719730829) (lf 138553766936676) (lf 121508719730829) (lf 121508719730829)) (lf 140200686117051) (lf 131407277777063) (lf 3522881)) (node (lf 1368103) (lf 99135754527523827993837576) (lf 130307900350637) (lf 3359091))) (node (node (node (lf 11074183301) (lf 11274936360) (lf 11074183301) (lf 11074183301)) (lf 16040583343) (lf 12544182333624451366932) (lf 8389615707)) (node (node (lf 15944596496403) (lf 1597519) (lf 15944596496403) (lf 15944596496403)) (lf 104466222637210) (lf 9298154428528259072156) (lf 3211535)) (node (lf 35736342732817) (lf 106115691421873) (lf 7584161893) (lf 3260747)) (node (lf 97318121808009) (lf 1679555) (lf 62129856897071) (lf 3441021))) (node (node (node (lf 110512261111941) (lf 13892943916) (lf 110512261111941) (lf 110512261111941)) (lf 132503030849709) (lf 6510288969) (lf 1153060608667254972)) (node (node (lf 117110136283269) (lf 123158724870216) (lf 117110136283269) (lf 117110136283269)) (lf 68723839311917) (lf 12986944727638820388896) (lf 3359011)) (node (lf 11476967587) (lf 811075) (lf 132506789388457) (lf 3539285)) (node (lf 102815948431523) (lf 14027432133) (lf 1974385) (lf 13422362631))) (node (node (node (lf 918828892453732493) (lf 123157382692916) (lf 918828892453732493) (lf 918828892453732493)) (lf 3959857203) (lf 122060556427418) (lf 141304359002353)) (node (node (lf 120409073885339) (lf 16913129596) (lf 120409073885339) (lf 120409073885339)) (lf 106115557138589) (lf 7181492323) (lf 3178801)) (node (lf 99517145063587) (lf 125908377247941) (lf 68726792478821) (lf 3506533)) (node (lf 90673421238059478307651620) (lf 1827023) (lf 132506789224625) (lf 1695768)))) (node (node (node (node (lf 4630585349) (lf 125354795368476) (lf 4630585349) (lf 4630585349)) (lf 7449468971) (lf 6107603027) (lf 2072757)) (node (node (lf 14026940557) (lf 12885549120) (lf 14026940557) (lf 14026940557)) (lf 335897) (lf 121510733455517) (lf 3350935)) (node (node (lf 8117414155484147122316) (lf 139653412798566) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12819325103) (lf 1071984270166769830) (lf 3227973)) (node (lf 11342766243) (lf 8560262142083443769540) (lf 139104396091597) (lf 3375481))) (node (node (node (lf 73735) (lf 125355600674856) (lf 73735) (lf 73735)) (lf 62125695672361) (lf 14967054535) (lf 8523833403)) (node (node (lf 15944596496389) (lf 15033983072) (lf 15944596496389) (lf 15944596496389)) (lf 1548349) (lf 69825498701855) (lf 3326223)) (node (lf 87045020344130017658339344) (lf 141300197744801) (lf 7047258153) (lf 3178833)) (node (lf 1044931881915957384) (lf 1925327) (lf 132507192090855) (lf 3359103))) (node (node (node (lf 1155085) (lf 126455380754476) (lf 1155085) (lf 1155085)) (lf 106114751766697) (lf 15101272277) (lf 14093884496544902529086)) (node (node (lf 2214797333) (lf 139651399532616) (lf 2214797333) (lf 2214797333)) (lf 68723570810909) (lf 123710025113761) (lf 3326245)) (node (lf 55528088969251) (lf 46734412161093) (lf 1049465172316979368) (lf 3277151)) (node (lf 129205167022243) (lf 14832738501) (lf 13577312605488510992464) (lf 16912449543))) (node (node (node (lf 647215) (lf 138550545711156) (lf 647215) (lf 647215)) (lf 4094074901) (lf 53332555816989) (lf 141304358904001)) (node (node (lf 1286173) (lf 125358553464916) (lf 1286173) (lf 1286173)) (lf 139101174472861) (lf 57731139018789) (lf 3424565)) (node (lf 125906229436579) (lf 8412670172895966150788) (lf 62129722662989) (lf 3457383)) (node (lf 130303739125925) (lf 62128917192781) (lf 9445818464107209818288) (lf 15435874328)))) (node (node (node (node (lf 4630814725) (lf 139648446742556) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 48933972369477) (lf 1040503)) (node (node (lf 11879587985) (lf 125357211287616) (lf 11879587985) (lf 11879587985)) (lf 94902964506261946789871642) (lf 123709890863261) (lf 3522821)) (node (lf 6375596059) (lf 1144019871287689390) (lf 7047274597) (lf 3342663)) (node (lf 11745419427) (lf 8560262142083443769480) (lf 139104127393965) (lf 3473785))) (node (node (node (lf 13745036271621) (lf 139649252048936) (lf 13745036271621) (lf 13745036271621)) (lf 62126769446953) (lf 14899937478) (lf 1711436586065690716)) (node (node (lf 46732801155093) (lf 15436636262) (lf 46732801155093) (lf 46732801155093)) (lf 33539064504349) (lf 140202833862875) (lf 3490073)) (node (lf 123708011454609) (lf 1153027620231151792) (lf 7047028777) (lf 3293521)) (node (lf 32438613270563) (lf 1679437) (lf 132507192058031) (lf 3473791))) (node (node (node (lf 9887797112474236461060) (lf 102266661453876) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 132504104607917) (lf 123159866671304) (lf 115457101795695841518534718)) (node (node (lf 1269787) (lf 15034081376) (lf 1269787) (lf 1269787)) (lf 106115557187757) (lf 9445746397716005191888) (lf 3326247)) (node (lf 55528357437477) (lf 55531042086981) (lf 16040960235) (lf 3408225)) (node (lf 1417261) (lf 14832738445) (lf 132507192107241) (lf 11543085080))) (node (node (node (lf 1695919) (lf 109963645616186) (lf 1695919) (lf 1695919)) (lf 12685058197) (lf 53332555767885) (lf 141304224555201)) (node (node (lf 85837127663781805736280084) (lf 139652204838996) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823350956091) (lf 13134550210374361710628) (lf 3359035)) (node (lf 99517145063557) (lf 15503794375) (lf 62129722466349) (lf 3457387)) (node (lf 130304812884133) (lf 62128917192721) (lf 974947) (lf 92369446043676)))) (node (node (node (node (lf 11074084997) (lf 105564391079976) (lf 11074084997) (lf 11074084997)) (lf 12819226795) (lf 48933972254741) (lf 860249)) (node (node (lf 1812111379) (lf 139650862661696) (lf 1812111379) (lf 1812111379)) (lf 94905178115550791936065562) (lf 139103053652125) (lf 3227913)) (node (lf 35736342749213) (lf 4362592289) (lf 62129454243913) (lf 3490121)) (node (lf 1384489) (lf 745551) (lf 1957999) (lf 3219847))) (node (node (node (lf 79791760533807327459983364) (lf 11543273516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 91882494582086001678942224) (lf 53332287332377) (lf 1711436585126035516)) (node (node (lf 46732801122309) (lf 17047249022) (lf 46732801122309) (lf 46732801122309)) (lf 68723570860061) (lf 1843297) (lf 3277083)) (node (lf 2885984291) (lf 1153027620096835744) (lf 132506789404873) (lf 3391829)) (node (lf 10994736881380318601250) (lf 7315497029) (lf 9372026984762366017742) (lf 11274616839))) (node (node (node (lf 95118293082253) (lf 109963242962996) (lf 95118293082253) (lf 95118293082253)) (lf 132503030800529) (lf 104576584825608357357961242) (lf 140754603065534)) (node (node (lf 32437673615379) (lf 15436734566) (lf 32437673615379) (lf 32437673615379)) (lf 103916399665309) (lf 9445746396616225063072) (lf 3309867)) (node (lf 55528894341157) (lf 117111747322053) (lf 1941613) (lf 3375461)) (node (lf 59926672416805) (lf 778319) (lf 132507192074417) (lf 548888))) (node (node (node (lf 3288473609) (lf 125356808634426) (lf 3288473609) (lf 3288473609)) (lf 4362510377) (lf 53332555702301) (lf 3162371)) (node (node (lf 86322065875085) (lf 138553498501216) (lf 86322065875085) (lf 86322065875085)) (lf 69823216705567) (lf 1892455) (lf 3277117)) (node (lf 125906229502117) (lf 40136939708425) (lf 68726792233005) (lf 3441009)) (node (lf 8707655931444491223180) (lf 132505178579145) (lf 1007699) (lf 105563585773596))))))
set_option maxRecDepth 524288 in
private def p2459595 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4145398635082a1abc0eb859b0ec5235623084368ec70a1c16685750c7e1e8c3d287910f4e1e543b187d5131e29843e4c19513ce1fb2357c37b059a15d431f87a30f4a1e443be87a10f621ebc4fb86af087a188428e87ee8d5f15d43e488d5120223ec31186ae93ef185c4fb4a73820a0a2425f837b08d20b342ba863f0f461e943be87a10f621ebc3fa87bb0fca188c14387d50d5e25443f746af8c2e169428e864d0c9e173c2e88119010a08b403886af0e0a1d4c39c84b1073a0fe24a8c54306ee2542538c3cf07920e3a4a9c59f12a529be1bb843694db0c2403c4a6b869a0e3a082c10514d30a244f4c2870fa90416082828913d21f743f3830b0cc2133419e8a6784b62622532c27b0351298e18a807893d319c43ee46ef87561bba1d3c3e907c617c2082c3a7050e18d420a84a505121f7433787d504ba0c2c19e8105066d0e9e31a841503ae166c1d38469095210f41438289059a1fc43ea85750c7e1e8c3d387a50f2a1e443a08763131e29843f689e90a2614f431086190fdd298629384f50bee18824f4c43d14be108c1a689e909f9297e2fc86210a3a14cc3f78a510fc5263e3d387950e8210f40a6815f14ae1fb428984fd069a09c421547458e8a263c31f4a5d8f261e443ca87a50f4e1cfc52dc63b14b317fc2114a578f4e1e543a087a30f4a1e4431082710bf2109252ac25b00f1294e2bd857512090e9e1d383b10941166e1ea859b07661282254c2890fd5129625483a90949277602389dc94a306544f34a4f86221982526c165038e07ea525c1650322071c0a54a4984be291e02481ae948b099c15c82749487188c328467f8f3a19fc002470f8f1a1c3a520c5270c4128fe3c987950efd1a7e3c6869e947b16d4284404b812200740254a3b812228e600e804c946f18a451ac4810c751cae39583a294670ae44cf46b98abe15ec35c4a3185ce09e2517c30304f928b63b284f4945711e42124a2986ee1422513c5ff0849281e1a98a06944b0fc41c54a238c7a28864e48424943f18e450ec95d0ba9286e19a8a1984aa091403c4921847624840384a178eca13ca4cec125098d1d964ce87648d6f263c35b4a158ada18e235cc20510a91a6634c86b88d4f1a9c0384a1389c21402498c93104e92846076810c941f01c4397879d0d4928360ca827c941718843b089d088670e4c21983989413282441b47258e4a0e8a504c28f0fe9247645f891c940f13842794a0586a614a427c4a03817a280623d89fa93ff15c427a49fd89ee180c21349fb88760d4c21549f985ea09f24fbc619121d27d605b842693e70a243fa49f18a9617ca393c18f04f91a261d186890e4d27be0c3850493db019410249eb843a05240ea49e982f6260a4f3c3770a7614324f2c53d0355278e27a85fd0c711c861f783f70746015c390879d0d45278618182a68e07118c07546ab8d561de438149df8a4e15b431089250c7127760bd81ac93b7025c03c424b849601e24ecc5b5032a142a4ebc5b5132d275621a839093a7098412680788437025c10d80788d031a0439083a293a3138427a49cf87ee17524e6c6230c7124fe13382b904ea24fc31c4655870e02041c246538caa17d432949cb8c5e0a624e4c7a7138f1e543a049bd849e26f24e2c079137f070c4df49c3838601e24e0c5a50b9d1c8e39183a2937f0c3c15242b1856222124d2c8a9134926f60b281a89377071c15549a5924615244d249b9860a01e24d5c2a713560aaa4dbc9590f4126d61868078936711e426349b185861fca4d7c1c703f90b0616082c310a526b61298175036126ae10f8078935305c412981b0934f18641bb87ee934b0e941f183e506de0e42348c69113471e4431049a18c4615ec31c499f8c5218ea371c1eb0dc618e24cec7830f51266e127817103612666270851709ed265e185865e932b0d241a58394932724c427b4991867e0cd4185867a931f1d743d5498d843201e24c5c249032606ba491c3e307ca0e5a360c6990d811b8e3d487830dc51d8649187609313092403c49878efa26163d28760930705a4006498185a20aec442497f872e0e541e3836e92fb11ec21e842a8d771e7c35d495f898e257c39f497b849e05c40d4497992f2093c129889a92f320f412e88508dbb1e7c36e4977925a1e42456c8ad001925d63ca876292e721d4006497184ba17aa4b7c8690a8a21b24b6c60f12d7185447a496984ba17c24b3c9590ea9259603883a30d4e1e7c391475b8eba1d6a4b1c4c312c31e8c4afc7a50ead257649d877c92b71dec4acc7b10f5d255e3ca879292ab14f42854953895619324a8c1950a19253e24b848d0769253634c86f49297121c31d47878f0e182234dc07100821a943ce869a9293017c10249478e2e1a3e038868f0d5d251624084c2928704c403c4941826e01e249fc6930f4d1a5634a8744927b0814100814703a924ee3d287a292731d7c49bc7b10ed524d62a3825f036202542f94933800a01c4341879f0d4d1a1e00286858d0e1a12498c6f1125f1e0c3b247078d321c1a496c7a50e7d24ae00283a30d0a1e3439246ef8766129a349c6930ddd24a63148638924f102412f85f0924b1e8c491c7a50f211bb63d286ec92431a943ce86e6923f05c40bf854e923b059c0bb800c923715040ca81ae92330fbc23f84c6922f245c481851d1209245e29385171215) (q (ReplayFast.packedGroup 6 0x1ab63c186ac878b1e0c1e2472d8f061e02394c7830edd1c763c1871c8d631ec4358445f8f62117a0a1c7b1028518263c586088d8f1e2430445558eea1552358c7710aa91ab63bb85548d531dcc2aa445f8e92117a209c73b08251a9639e8412878b1cb41e243a38e520e8a0a1c6c70285021e358808680e31ab403846978d4a01c2345c6a900e1006634b8018800b1a2c002468d8d1a0012390c3db0e411a6e4ca897e805f00bc34d476b8a96292237bc51713a11bd62a389ac831b00c40c6418b8062062a209c34508250fee1ed83fa86bb0d041ae44b387be12ca258c3df09610d6e1a0835a808300bc020403f805e00fa01ec02f00790dd6019837486e700cc1b943f987b60fe2355c3110cc9086e1f4821a8b8b0f9c4ed436b86920daa206c3e30819102e1f1840a8b830fa42e044bd87ce12f21b4c34906d10db61a4836c8b7f0fa42df45c387d2170a2a9c3e90b890de61a583788203040438144ef87ce0f8c55042a39526075c15186ab151e0a242778441087a187430f87e714d21f4c4e187db0fc6121c05e8aa504ce28cc4f987a10f5a1ec438486f70ed61ebc37a8a45029a154c17a833d0cf229fc3f845538c520a6414d8a430c9e154c09f820f01b203741ef81bd09622a1c3704a5f861619bc19e47938b4a1d06270850289df0a245478aa9090e02f439f87930c42144c53487db14661eb43d387090f2a1bd43a08a45084a10ac0a684ef069a1fb452f8a910fe11e4e2fa85f9127d1cfe3c987910f2a1e943d3873f1557289c31d4aa985121f4a552c30b0ce20cf2355ca9305ae0c0c19a42a39526041420a826d05d60a2419a87e705462a92180c6ab06012a96175830914da017c0868111019a03b4003802707662a92553c46501d91a0e3418004954b07540fd4aa3808606a2151c2eb054626e2550c4d911ad29de2978535120908e62e785d50b4608e44b24a75839207f237dc797125e13e206bca3301ae1eb414d87090df529be3d886f6931b025c4c64a578c0a13d2151c05f0546044401380cc9283297431049278a4618823c3c7b10f0d21d60e382a48f4707240a546bd817e1a1607180050d0a1af21e4c9590f1d0a8e171810d054607ea082c1050792129a269c4ab086d129e14487d68793105431a83c9094e2a4c50c84d28ddf0f541eb820089a7249c31a8415094e1bbc252846914de19242698a8f10ea0a2414387a10f461eb43d387d30fb61f543d887a50e121e5405e82670ed61e4437a874104ea053453a833d1282064c0d481ab0a26295c2208a770fc529d614482870faa185c4938635082a129c25284690cf21fc453a84410c3e1f8c53fca7712a206c40d487ef0a92061c2d2850309c21fb2269c9270c6a105425282d709a529be4938635082a12944f98671067a133433044d3866a134c19b492794d20c0c18582f50c6a105425386ef094a11a443a87a10f461e9c3d887a50f2a1ebc3c8874113e6188c30b864f1486167c2558a6d124e29d421c8441088a1f8c3f885a514de1fba53ac6170c420a243e987f1017a149c2128a5f0fd9249e09b86790812249c26e8513087218824c1c5b90bdd24fe510863a87930f24549893f049e091412a8079050e20a249fc2eb026a0cd4175813508d20bd41448a7504ce18a415c8a330f421ec437b829b0532035c0d989830c52042410081fb014a157c0a6893e94eb0c0c3ed498380be1f9c53645e385c612860e582a488c7249431b43c995260f2412a82450c6a105453f807887930a1c1448a9305d618d420a8a7f13860f2419a813114ea1f521e4c635082a0a24231828705d629fc185830914da04c402f833f0cf60f2404e87db0faa1fd415c804913050f261e485e309420ecc49e446385d60c0c2318334953f0c2c4804a9d82b2241254dc6190a3a188254cc243152f094403c4a95812600b2123c259048e01e2549c2890fb92a462c684fc951f0b3c15c87fc951b03ac1534a8b849e0cfa544c41b0845118e0988462950f1c143a946c380e204bc352879d0d852a162c6817509f92a0e492863a90eb11a45198875110e0b3c540c6230c75129e1d283ad094d1aae355807088c712941758462938710f422287ea88c7118c4e183d50941270e53f846309420f5c4e1820088c7118c1534a7f874a0eb4250436f86920dba4a7c2f5067521d643a894f0ff929ee29f85b50be129e608d833a8ec703bc253441b8c06106c27b459b888a1f72082c289020a166c3ee87630fea27a416689e713071f8c23486230c76185c3d187a50f22188428985230a5a09743f087ef0fda065448d81ab003e260a535c3e907ca143a348c6910f45263e1b88a6a8ec7263c3b182cd08d21e4c3ca87a70c76188c3fa4763859a075c3fa8a7913d2100c33c84690c4618ec3d087b10f5e1f9c3f0863504da152c12e85f10ec6167c24684630c9e0bd419e833712820bcc11082ac94f31f9c20a86350fd610f414386210faa144c53d825d094a01e40988a49080e09ec53c4a7d809229b413e4a7b861229dc4c54a79866a041c53b898b013a01e253bc04914eb01e4539c19304f91d8e2f885f307aa155c1da459b85121fc4082828908d2166c3b189e788821f8a3b1c763131f185c3fa4763859a15d431f87a30f4a1e4431085330fc51abe17a859f0c9d166e1448a730b3610f43f5459b851229cc3f584690512) (ReplayFast.packedGroup 6 0x7d43f887e70c721eb43d387a90dca271c39684ed06620cac17382e50fa61f5c243822f143e17441f5804f087211044e187e30ce21fd413e85a50fde06640cd877700f2011404e802503e5013e1f581f50fe208bc3f38621153617e430b87ef04fa108c3fa819903360d34338877700f21fac1f887e3134e01141c9809d0a76013c56f87ec89db18e43d4872d0f4e25d44e387a112b207d43f887e709da10e422089c30c3a1f8c33887f50dae0cd413e8a1b0456085c50f85d104c60fac2d280930fde07cc0cc8349005200ac13c44ed83ea1fc431085f70bf2185c3fa867109da1fac51580a50eee09e40c0c14d030213d43f641a1800207d43f886130fda15b40d041f58cf219bc4e187f50c2e18820d0c2af00020af43eb82bf0fa61f9c0fa8ae30c261fb431486350b8e13b43fa867b0c2e188421c84410fc606843d98a1b0daf0bd45368651080a12ac26c41a188821f8c30b8629130a24ec36b863709c206843f7877b06ee066413e82f511151b5e4c2893b09e6107431b44ed8ce20c2c4e1827d153606643f740018c521e4449d80010c7218ec23c87eb0cf21fc41fac56d164d00063f382af057a0afc3eb87d30c261fb40fa80a515c604ec0b580010abe15b43f882570473252419a4001855e0af415f86130fda1f4c3cb872d0f2224ec4c2879b0db61e3c4ac87e50f761f7c314863708f211c424187eb0cf219c43f887f5163e068430b8acd0e561b8400041a1888210743f184f309f213840a681a10fde09e42e8837715c6167c0cc851080031cac49680010d1a037e4c2892d06b2056c4fe40018d021c2c39586d712b22b34537800104d6104406f84270f0e08e44b2808501020fd42e8835d0b4a13b40c681a281bf09ac17f80df05412c7e3c8893b0f1e256431485630c6e11e43f586710fea185c58f8b278c261fb20fac1f502212c96207842283eb017c53681f4964711344624b218b46193a58fc4e30b461aa414a864e963b0b9c17287f896372034060878083eb28c40fa83349633120c2b9863682df06040bf816f0e792c5e1ed83df09812c561a2834108452bbe2728aee9627236445887cb12c92c1658287d5106a0a24588c60f10352c3e2d08500929325245364b0d85ce2c2e4e9833e96130c2c19c4b0786e61412582caeb16070a3c3f94b018c26241a565cabd159615bc3864aff861609f2507c26b0d0d084e2e885d50426283c1fc4afd91ce002c004877895f70a3c3f44af989561942451c8d311452bde53487d895eb16442cb88e300160024006458b90da162c4344af3830e140a578c8390b2e162445b4aef829e13d2576c28f0fb52bae147828715d3183c3ec4ae781de0322094c129098d04be09784c692ff17544bf83f70d4d2b9614587dc95c703043bb4ae188d6130a56fc15703d52b761ed83e10ba51e2639586810d1a1c2c134878906b92b6e1f7847709812b6620780dd08e62b4c22f4ad795a612c256ac3450682109a569c40f08b61092568c40f08d612b422f4113822604543284acf87c20f7c3264ab78c5e12bc55b497f8baa17441f7897e959b18bc17e85a90c9d2b2e55e84f906ae1c32564c0fb0856013c1a6802c958b20a45624ac78ade1c92562c00900161d22561c2f713a92b062558abf8b4a186c326473587f21cd436a40cd819a044255ec56109c613d255dc40f08d6109255cc5a30ac2174255bc2ff0ca12ad625d865c92b7256c2e848a38012228a559c59f0cbd2ac650c833e916722444594aaf8a22237a453c009114d2ab617c82fb0d152a96270851b09e91cbe1fd86810e5d2a864c2871a951f1da427b48b790c622da543c15709e929fe2ab85c09493261c2e84a45887e02cc23d84249467001c06449d58c5e25ca4e8c35309ed271623584770e5526b61f983ed117926563ad84c692ff168c38649738c361694327494789c21412499c53106a627f2454c009115122fe17685910c8d22f625684af12c922e62088424916f002c00487729167002c0048774915f0fbc4b246e18dc206f2454c00b12e5229e005876e9147002c456488b92b218bc327885d8b3e1442420c1b51265208e11785d490070f744a383748fc30b8c02f81fa8f630b8c4a447af91ae112c3f347a59186111c46b479f8f3a1fac22688c68f3b112c22387e28f2b0c4415641f393aa13620f7c1f303de00b23c6c31105491e2e021809c8f1313943c3478391a6071c0e580091159060e10081fb0b0a1634005800903050ed617189c486f30f941bc437587ba0dd21b9c3dd06e50dd61a1837486e70d0c1b9400b80160ed2004c0090769003645c800c8f0322bc0064779917a00323bbc7e100191dd6445800c8ee721740064771916e00323b7c80300191d76459800c8ea322fc00647499046003239ec84100191cee451800c8e6f22a40064705914e00321d8c3b100190d2e1a5800c86930d24006468d8e0a1a32380c7050e011bae38286ea8dc31c1437046d78e0a1b5a367c7050d9d1b1638286c48d431c1435043a38ea20e8a038c75100e100163a880048e6b1d4439b47158ea21c52391c7790e69104e3c684128da71e3436946cb8f1a1b2a389c78d0e251c363cf87228d071e7c34147098f3e1c3234bc79d0d2d006638480188db71c2436d46e58e121b92304c7950c111b1e3d286c68d531e9435446f98f4a1be238fc75d0e3d))) (q (ReplayFast.packedGroup 6 0x14cc1f8837b0c2e112c1478adf097e105422b86210f221e6449689850e3e1d6c06884ff06f2033c26984c4819f0fc422585330c2e18843cb872d051e2b7c14688590f2224b44c287990e3e1d6c06885a50ba608ac4e0878f12b2218c3e1885b10c2046c091812501a6033c09687fb07162aec52a834f10ae2b344ea896505ea159458f833481a321ac0ca83f110b621840d6837106ea1c44606886906a611241c5847708d6034438685611709303629e850c835b0e241c2803506a621a429e81ac95bf0a2440d444988922b7c2634c0b8aea241a604c98b03260924604801f03553026039804d13150c3e0c9830f04f9301e0618772980b0bbc24f864698070bb441c4c0182be2ffe2b88bac97fb096c02181b092bf049423d895f17f702cc5004bf9855e258a5fbc1b90d612fd60bb878093a3146427089d097e728343f74bf186a20d544954adf86a6034c0678ade97df188c3264bed8be62e9c2f84beb901e03043ae4be98622197a2aac5a10372155256fcadf13f52f9e0b381770ef124c62b8815f12622eb25f2c63d0f4e271c4ba8b2897c70b340af827497c317d431c4a5b925a24ec52d4bdf87e211244b04bdd82ce05dc0064961824a12044b084c684cb06ac5cb826497b7064c18a827c97b315b45988bae97af06ac00f81ae97ab0944021817303610d96023836507252e6621f826717312f4e5e9886f056a214a5e9c2b9057a20e25e8c57513992e6605b8479173106b61a581ac94ab0c0c13e819314aa2ee25e7c61b0b4a15b428a8b6d0ba20bd43bd827d126e061c5d2495386ee28a44a98436979b011c0bd81b096db188c2b68b6c979709e45e4c16702ee1dda5e3c56d16691d1605984870e8a10925e2c0b3090e24fa5e1c17704f12f0618f8962977f0b1c4d04bbd87a20dba5ddc893046621225b4c56d16d22eba5dcc2d912860cd253eca7d035d2e665cc8274976f00d406a4bb587d613025d9c303066d2ec6185827d067a064c4a14baf8ada2eb6270851509e92eae49b87938c361e4a5d4c3e907ce197235bc6b701a92e9e2ab8552974b138428a850297470e941f183e517360e3a5d0c04903612e7e4db8a4294af295c13a4b9d973a0a0640f82810fa92e7613f82850fb92e6e010836e97331bcc34986950f4e2aaa5cbc1ab012606b25cac0eb05552e4e05e80b10fd12a5e10c8a96946b188c51a434b82f605a41a5850c914f202445340818a8602025c8c887057e205a5c7c21f0446052a5c6c2bb053529d62c28a749717289c31b4b898cde0c2c19b4b878c4a159c31c4b85884e2e0e30184f288df11bc25684c297030fc426041f589c607d25bfc2890fb528b651689a0928311041a9848712812df623784ad09812dee2d889968cff19fc385835a96f31d8427a42078416081c2814b77840a07ec2c281d496eb16bc5144b7384ba06aa4f6c25313d902061bb850e80ff01fc04085d484370c2c19c821b066d28f629c8a3c96cf2d9c31c4b71936e193a5b7c6890e9e12ca5b6c51512b52dae41d857b10fd2da63b289cc8d6b24bc35a49678ca2259c261414f8ace053c4954b398ada2ce2341c0a9016a1a0a4adc9730b4a256a550c4f315420e125b3c5fd09e52d260988a6d1691287650e863e96cb13cc5b1c5fd0c6d2bce13e859f15e52d862b186250c712d7e2d485a312c9258e4b1863a8a3f0fc428f89c096bb15640ea4b5b824a251256fcadf07152d664ac864c92c3258431f4b578c6e25842604b558a2a186c2d28a128f2714543c94b538bee17f4231c4630c412d463b2863e969f0e441a684f2969b11e431f4b4b8bd2086c2f94b4994320cda5a3c3f1098917362e688af0c56193a5a2c4ab0989015e34b86a300ad2d0e1c28501126e1c62563c561158d261e4c384f2968318b432648af87ee22ba552c15915492cfe2b885d093132cfc5368989066d2cfe098825b067d2cf60598487144214ea59dc21d02920742125c25f04952ce652484f293f3061c4fc45b38ad216ca34ec35b0e121a7259bc2e70ff92cd64e6895d92ba1742599cb2b0af62cc649787a90c712cbe31c895d0b9d25260598487129214ea596c25705ca0cfa595c57b150d05fe0bf8a90965313cc3018422943f15d41178a1e963f1fec1758838961b2044060877095db10fc23c89490c6d2b7e38e8742823b036408e80f693fb271c4ba84f909e605343018279014a109a4d3c43f14550006000808c929724ec31d49498f4e271c2154001800214bc1478b2691170a3c57248018b3e1932000c00115d91b8620884268b67138c54341818b6617ba000c001011b0a3c57b4001960a000414787e90fce2b9404684390882270c26f87e3080a01e4536827d042e0cf2046c7e70fd2222c04687f103021e4449d853b161a1f4a0c0c7e70c42185c40087f4811b1f9c314808d0aea1b843eb408d8fce18e43d389c712ea255c3108a9b0bee17e430b87ef0fea2c24185827d05ce0cf40cc819b0fa61ddc03c8487011a024c5118423014a0d340c0802c91171f9c15782bd15621f5a400c9d314bd1b861728ab08daf030445646c784d21394363461d84d61044363453b8c520afc4a544ed89c613ca198c5b10cb907d639284e50d0d07ce3de880112c900060008aec83431c943898372813b14fc027c1990a150006582828f0fd22bdc5728629000207d43f881a107ea) (q (ReplayFast.packedGroup 6 0xbd410181c70fc205b45268589046e22625e6cb9d1376002c2c282e310ea0c0c44d4b9d9376002c2c282e30fc2071c54b887502da080c1458589063218d40e38b9d029a05ac3c68596973b0bd40e381fb04561e342c34b6996d209fc4348b6d10e12da6481815910d508de3c68236953b029454546f18de21a4c49787a713c5292e08288928b13292c5268b9d038e06640a5816b1496162440d4a4d85c60c0c43a45c3887210da2c4ca2f16d10a1649b895916aa2afc1b884d285031e342e1420385020a2c101816b02ca0a04141881a84070a0417189bb038e1f84101858905162a5c41a428185020b8c4dd81c70fc2227454b881f0b12080c0b58b6885030b8c4dd81c70fc22864526820103f605ac2c4828510dd060e3f0818314960a0430a8a9d06062da6145828710b12a760c1819904f90a0630a881b0502185440d82e3038e07ec0a28283145e207a140ca190501060e171818310e92a5e54c8a4c906f08040fd855f029a13d20c1c7e105c6060c54b8a4c830718543f082e30c1a060c4dd81c702da20dc0a681fb045628644ad8a9d0502206a54ec2f5050e21a4437886b16da0c44438495b90662a7443648378c2a1f84171860d030626ec0e3816d12b6157c1008a19106e0b8c4dd81c70fc205b430a855f040228645b48869105e09fc44b4b6985c6071c3f0855f040228642b68b691069256e306830312b52e8e5d1886d04fe226a5d1c23710d609fc44c4237846e2e8a4adc31105ea165c5b4895b1747227c13f887096d30a2c44e495b8b2e242c41b8237050e21aa41bcb9d10d908de311897312b61ecc11b8985175e225a2cbc81b105e20d4419883710622da440f4587905e20cc41b8b6d106105b60b685870405060e0e382e3054a1f844dd82470b2e060a2c3c58717451f8602f83b48b2f071c0b287e1171e01e22c4c5970b12002a0c1c2010b26060a5d1c59500152da61618b6892172e8c48589030a422412485c51b0a56242a5d1c82f106614544184b758ada13e25afc02b069126ee17180e71375037e05a80de949302a445c47218b4a29220f4c72103d12d260e081fa879717c41e585ea963f145c3104b1d836a0a72587c479087a118a57ec52d15eb0d4c2208b8495bf11e421546e38af6055c3714add8b06191a56cc06304092b464ab8620842b194410a864c839b0c140e682a4954715ec1a98be4951724b449d8b8a94fb0bd414c405b8262016c0884a5184fa052c10f8316850b20d414287f2946f164c2c28afc8b9b039c233434387b61732109c031042506861a181a08f130d043c4421395ba084a503c34117e126b61ef89ac92bf0bac5a448bd87c22d7a457c3db115d18ce3198ad8900f0f7c45e41a187be0682221c44312bd19fe1a0867e83e7201c0f9434b8a7a0d2a4f6c2bf146d09462c989ec819f094406749dd8a32281a491cba312450d962a48364938315245e649bf8c5a2b42401c033100526561478ade917f14fc5ba48a9963a2c7a36bc0c50dad21762c48af48e2b19d445f46d590f222a22b0c40f08221a342b0419d829206722b0c7170e560dcc587442783860a921f7c3eb132908e621a84310721081e175823881030a24040413d84b62e82091c25b154503461a98426819f05cc5514081851e2b7c430885b10c60a34225861710b2033c42f8081027a048c43280d110d2149c60185710ade158431088390f1e1e44127893712b224b41f781a116aa081a1f7c8630c9a194c2ff862f05ea291442b83350ff626fc4a141a1895a0682068c12310ca020430b844b097e1924528886b0a3a1b5454d81870f1e1e4449b892d0a06180c52287fb0c16034209ec85f0102185c22587c310b6218409e886914a221ac28e8a9b0f1e1e5c49b89590e5a1b542e785d1030e0fbc1fb85030bfa139c326864f041222f236ac6d50a92218c3b9872702d22e5c53646d58a92277209ec85f0102185c43185270c421e5c39685d1045604f4103c86b032a150c53e413d8a4e185c31087970e5a17443c889850f1e24dc2708ba50a021bdc103813d03161b5438a83728103167c2d2886b032a02021a7c93b0c6d048e22584bf069e1fec3068122889315c411685d08247185c25f85c70c9221bc33d862302460abc16882bf1072215c1c4c24f17650d3e30b88630b8e1924306886f0cf6188c4c482af0247277c069c61110d103462e3867b10de03bc43184490aea20e458f8b48819f0a3442c844b051e2b7c25f8649019e2194068811b02460494069812d0ff60d3c1c4860d0893171c437867b0aea20e458f8a8a871314cc1f889c10efe255c54d434f90c61f0c52a88570a660fc430b86210f1e1e644ac871f159a200c1c440d18a66185c22587c310b62184068885d0c2221a43108c03069e0dc42244c038ada15c4601886e90bb14cc1f886170896218c25f85c70c921834437867b0c421e643ad84c7090226243fd444987e21e643cb871f0eb61cb41c48385098e13142e7803b077a12b42578b5e869f21ac0ca853307e2185c31087970e5a21742e740d18a660fc454d85a50c2e1e3c3cc879712b21d6c39684c7098a27042e983c3095a12bc11580d1069e21bc2ba8481163d0d3e3e1885b10c20b6c176885710722b3411a856512c9034625f80d10ff612040d6c60d10dd034643185c70c92295442b89d505ea0cdc306867a819f) (ReplayFast.packedGroup 6 0x50650c80758fce0a2403a88628253168c35640ff87ee04a203ac0750c1e239a03ac07511d6080444883e707d20eb203ac3e5046e03fc1f1814106ca1f9c0f688d3088a01d42e386490c6a086433d82011122114c11489a511be00d454d879b0d320dfc08d813501aa02cc40441418fce07b4469844501fe01d42e386490c6a086433d84bf0c2e188c45283d9118614cc310878f0f221e5c49b895912761cb458c828109aa0e9c238822911be16944b98abf023212c43a586dd0e1a2d842b184e70ba21ac42818209052a07640a081ba874f03fc31180750402224411b86370aea211c12782a3074d0a060f6837f01fe08dc1f283e90502142446f437f91a603fc03a85c70c9218d410c867b097e08042778105074d0a0603a85a50c2e1f9c0f688d3088a14cc3108791125a1e6c34c878f126e171c3248635043219ec1008891023604d440480b3090e10ac21280d50c060dfc28040ff81fe0a021c4c24f054503fe46d80ff0402224403a85270ada171c3248635043219ec25f86170c4618843c8892d130a24ec30a863711a611a42438809026a13bc2c48a31014a2e141a984531185086610c88630b2601d41c488d7075e185c31185978ada149c58743898432218c100889107120b9c2c987e7088a08dc30b862300ea0f8c1f38135067e136c1278469108e15d431b87a712ae1884309852711b50e262c987e7088a086443186170c4601d4404838913be0eba1c4c201112208dc15782bf05a221e41c488468b27234c0f6c1ed0c2a218a0f6c07504da07b43f3808111ad162611b81670b25161e4fc8972800b00143668162875f184c46d422984520ebc41445098a7a14221d7c1950a7a29aa1d6c30b0cc90e962ba863885870d4c2b6842303a7272431b414389ca050a03ac07511c60f8c1f481d30bda1f9c147828d1052097444841ed87ca0f9c227843683a7080403a88e307c60fa444882291052151c2a0854b04ba236c46f88c30bde186433786790cea23ac46b81ed11ce1e4449689851276086443181d30c2a234c23c835313f62664154c0a50407053413c41f182e62b620eac173004608120e9c2af05ca2684423414782e209e207fc3e507ce170a03ac22900e901de33781d480eb238c0e983ad10ba28dc41480770b1a236c2af80750bc2094c0d58171050101d62c388df0a2e186412983e307d217c40f8854b00ea18e43d3895701fd01d603a82af028e218c0b88279147206a20a3c2af075a0ebc1d282b90586080c36a407791c6074c2c688db1052157c03b8147050107c6311858883ab0c2c331414784a60fa41f185f10a96230c2a088df028e1e444c289dd0c2a234a0a3c25307d20f8c2f8851303aa03fe1f283e701fb170c31040779052238c0e9858d075a217451b80770bc203f443180ff0f22075446d819511be145c3108615028d03f6471882903aa074c2c688db01fa065446f85170c420a0c3d786791121075630c85be81ff24ec129855f075a0ebc1d2817101fe21e431486370c720abc15f82b3114e224433c827911ae031423c88d281ff05c41d682dd03f603fc07581d481ff0b740b881d501fe09e20eac2dd055503f63c8893b130a238c0e9858d11b60eb442e8a371052094c03b855f075e0e940ea88eb139a0abc15c82c3059e1b5444888a7032a0c0c46f83350552138428b80fd106d07563c8893b075a0ebc1f383a507d219bc44882c30b2e18e20e9c82911c6074c0ea83af074a19d42ce8219074d074e47183af074a080444881f103a616722dfc19511bd165e31486ab0da9164e0bb873680ef074c03b4589975223aa2c3c54114d5074e10c860f10c501de47183af00ee074c59d8a2f03a90e9e309886283e3151c12e83a683db230c3d2892683a7074c47188e70abe07b42c688db03e20e9c0ea866f0cf223ac46b86230c36145c58788d30c2a0a06431821985121f9a0f8c8e300ee17840f881ed17660756100889083a7238c03b83af074a237c0e9859d03da07c40ea85e10a8220a41458203976622420eac3e507d214220e9c3af0b1a14e459d8a6a828f234c21c84411246230a03bc1b307ca01dc1d783e910f207540e98007028e05240f681f104022244557858d0406218c10c8237905208a614787e684332dcc13c897b0a96178451d8b2c8407239c15c826711b618a42af820310522a943af8a6f14fa09f2101c075035206ac2a5804c84030a343f34183861e01e2066c5890199056653b8832819b0b8c0e387e10432056406682f510e905b63908bac82b3091c2c98200819b0b8c3f081c7152e1e3410c83ab040626ec0b685bf019a05640b581fb045608a411b41598c6a0b8c0ac85970306157c100822b04530a2c44b8899113e2db444d415985c605344ad81fb045608dc5b481588307242c31a8ba30b2d033618181c705c61f8450c81fb02d6051410c86ef0306001c1148943019908de11582470b0d086617189bb038e1f840058875046e08042ae824704321624140423785c61f8454b8b9d046e293440f42378fc2071c171823702d607ec50c81c7137608dc0b5814b05c61f840fd822b173a2f340b68203112e1e340cc889f179e226211bc2e30fc2071c4dd8b9d179a2f940b68159046d2f9617189bb038e1f840b6852b149a225a0acc2e3029a07ec50c889702b2216211bcbcd173a157c17189bb10ea)))) (q (q (ReplayFast.packedGroup 6 0x18c42aa49bb85722e62000c19f0001256e16e895a92cf12fc4b349a985ca051a4c7c5350fa91f2629987c89313277c42647c98fde1f243f14947890615e431b432386461fe21a0c55f0bd105b61a0834709e501c6290816c80730a34038401980a6058401c8019151d25062a5824b08ba064c0d5445d8a96092c5d080788853063c0d5441f838e29421e4cb8308510c861198b3e85ef25cc1e48a9a8463053433e8bff17b9049e162812704620c9211bc4410c4101c614187d913720a0c3ec828b0faa0bdc03887ef032a08dc3f8854108b908de0ca89890c46110429986210f1e1e444ac892d130a193c2cf89550fda15b44ef835309f22e1415782a880e30a0c3ec828b0faa01c419087f10c261fb428b82370fc6114c2a5840308ba061c0c783ef13521f5c163857b083d0fbe0238776846f145c324831908820d4c3108791130a24ec4ee8999177e157c0a687d7046e1f4c1648940846f0bc411b827907de2b8a22ec24b179206aa20fc4e1139a1e843d3893712ea14144c784f28643188c14187d905ee25cc3d9893b0c261fb45b6856d0642273218fc4710c750c762d28515178d0c6e59d82fb87662a3217bc2f705061f6217bc2f7137105b60ab857102d90be64d0857b0eca1bda01fc03f03450bde18d862305ee1f6c18e89bb05be1f4c243863b0f4e255c4ba89c70f5a1b043d0893705ea0a2c3ea82f90c2609f43f681950af61fbc28b84e10c42107c27942f985161f543f287bb06360c7c17d82f905ee0bd407d80f700a601540288aad0d4e1c3c38986bb01ca1094214861f08820d741b9827d030e06544a387ee81cb117420880e493770bdc3ed81d706360bd44dd814d05161f540bc87ed134215ec3d389750dee2fca4ddc279051609f415382a50faa063c59d8ae3076603aa18ec31d1373183c3f949b585161f5218ec2f7063a1f6c16e87d68cfb19f44d2c17102ce05dc39e467d903205f433e431d85ea0bdc18d831d0fb61f5c14587d502e2184c13c827d061e1c9c3f6819515c626943bb87ef0fa601e44a08bd5179e1f8c2a587f091ff183c47f407180e226c614687ea80e30c642ca8071135d25764d8881480e301c430788b9851a1fca038c3190b2a01c44d74025804a0daa038c28d08f2188c038814d13860a2c3ea861302561fb4587862109e21e4452e8753925a0abc4ae842a80e3192418c80708cfb05ac3a4423f8b1a17ca038c7530b2a26bc038831b051a1fcc23c823e80e30a3403887f308f20b1c11fc9c305162a043ea87a712ae1884095c613134a1fb2038c28d0cfa1fcc3eb847913860a2c11f87d5095a12bc0b8807102561f4c178827915c603341f7c18f14a101c63ea84790c461f5c3dd87df0fca0fbc3ed82b315021e843d687ab12b21c1c3ad864f00e20c921f7c17108f20b7413c8613014a1fb44d286210f320fbc45c49a58a2e269245cc4790c461e3c3c88959151622e4327855f0ada1f8c2cf87f10a9617a24d8c0c10ef126be14687d89357092c0d4444387e2110a4d3c0c100191ec629888288ea70a3439ccae90b2b0a0c54942598d1e201c39c8594846f08dc12c87b081eb014407a44b18ea612c24d2c52d131b1fbc4c4c9510fc50f0e31684ad0ca10d161a28341115627d43ef43bd877a0f0c27c49678896270c3f4495f80ba00b24aec0a504f1252e28b8a12917310f4296882880e3131c10580708dc302b437046e990a60acc41d46538ca6194431688bc868702b445c432382d61dba11fc623047e0c6c5e0423f8c46290c4b387b30646252a038c08500e20d0c374823e92b705ac4d7469b8d3600ac1ca492782b6249a4a1c623163222f20ecc7430bfa0762493c35909ed248e426835310851c7638e87969217130c453c8a70c4123ee0d9814a8a37138428d8b2a91d712b457048e78d2218ea471c165075e06a246fc1930351236e0b38bf491af059c0bb877491a7145c34848c382ce05dc45648a78eb61e62452cad10f6922461238204833b0a9413e821d033921e62c788b690c714bc310485d855e09e2423c063115920a61a98985125a2a244fd46ad832a059c5284655803e00ac1c943878512186435687ee807b0e1c32a803c8d5b20a414382890faa0a0c35687dc906f002400587769053185c4f9480985820cf23f3c56d10991f86125891a8b27164c2f487af813617aa3d2c1990a191e364ae86388e9717e41a9843b08451cde4d887dc8e43111459146ef8a8216d428746d58cd6086a366c2ef07ed1ab60ca8afe8d571aac482852d11951aae29985271191170e29b852f119116561fd84c08693002c1a444fd8cde275a1b3c3670b2a13f22dfc5b50a7e17a20e9c47903a5164e1bf865f0b7201e22c4c379086d086e10d899687cf0f9c1f1450991f2277447d41838b6a142a03ac0750305033603a80cc840f01d4103450380ea2ee2277c07513b5135603a8a5487ef01d44c443e980ea2ec21f3c07512bd0f9603a894287c701d4558424b80ea092a1ecc07514350ed603a8b0a801301d400443af80ea2a62005c07500150eb603a8a6c874f01d44c6437f80ea298a1b2c0751369091e03a8246858301d44e9428180ea26aa11bc075076908a603a89b880f301d403c421985822274166883c84030d2c4f241ed80ea299a0ecc92f09e5074e0e989a6835f025404d81ae837717dc2b8852b150d) (q (ReplayFast.packedGroup 6 0x254c0a2434b86960512514ca29028922fe45f8144947b28f40a2409d813a0512027c04f028929ee53d814493cb27940a2419b833605120c8c191028906660cc814486ef0ddc0a245b78b6e0512283c507028916f62de81448b5f16bc0a245bb8b7605120cac195028915062a081448a7b14f40a245438a8605122a7c4ff0a9d14fe29f81448a2314440a2450f8a1e0512285c50b028914362868144922f13fc48b45b58b6a05122a9c4ff0aa5153627f854c86f313fc1bc491b9236051229cc5390289247e27f891e85870d4c21d8479058607660ec842294d709742a385f2881b11c453543cd879a103253cc12d098d295624388e694670a3451c4a1b8a6608da3b2c76514291e5652a8794933f18a41d2486b844e154a3f7c2cd17a105160a2886b05121fba4cbc30b0cd619824c8c3030549243e23c899e921b0bac1278990815f11dc057490388f215b45c548f183da0cd2090c47b0241237619f833904aa08a245ac62714352296335899691330eb419a488186061c9a427c339067e09841144831880e01cc2a585f1174e29f2408c2db176505a60c78168853f099c14f45e78cde095c17585e68f9b15d441145e786760f942dc85eb0bde198c25585e6874b0af41d245e787d6179c53c84c482430484261477188f6267213bc1ed067d05163f787cd028a1fbc5df88990f9a09f4136890d0c26183c30a872703261dc44088277161a0304011858911020afc5e0458980f207b419a81370e4e278415282fb01d629540e883a90b122a3410248118f9a2264393826d121a28c413c8811055e0b545e088808f9b09b448689030fde185447884451132237445a87cd05ea0c0c18583ad1102243c03d8ab115a620c44528a3104f226a440882af109e2cf429d89491782181c3d08359027629bc06c48a591322b4c41881ed156209b4486830b121e0c0c440862913ee0bd43f7861511e211145198b0d178e063c25581ab0ca2144c4524a3395a620c4558889906062204136890d0c2a03bc15f8a3317812f1e13b889915a620c40f68ab1075a184c30a8811161a0fdc0c781ab035201242c486790a992b4e558826d121a2264185890f0606220431489f7075a0bd448187ef0c2a23c422288dd116a1f3429788630f1e1e444ac892d1276037c521853b128e20445188131014a2c340008ad3027611a4524831f12552ac63f78ab1177d05160a2877102ee2efa5e0c6290c2a23c424387ef088a226459e85f911ce144c5e0889904fa064c3b88bfd00f12f061d68bfd0ee12efe147883096cf0b1c2bd8b669563059c0bb877091332ac444c4bb992ea2ec24f1c93b130a055c4f14bb18ada14a42794bad924a18fa5d4cb5309e904a631781b902512e8e1c382670c5e1e1a5d0c17b17f92106240843281b318bc14d89cb01b2036c420434986c60d225cec86f057e1fea499c55902950f062be81eb078213e23d8c4870c6e1eac0598695085514c62da8be883e3157c0f844218a62037c4c2892d0f6224cc054842096df024c039840717d9264e4c9827494cf1ffc15f8116928b0b7c3ff4625942e18da219c57505a218fa18fc6250ace18da08bc125087e121c059888f11122aac3ab84c7128a10cc3a389c70d821e9c53380fb146a0c7c31d8117077618945b74433816610fc243842b024a2aac3ab84c7069a29142fc83eb0f221acc3108513070610cc446470f8e1e1cca219c0d5006a10ca555c92d12762aaa5ccc2a50442197a5c1c4070be12db651c8b6b85062da630a87d896c303343eb4305860a109a17fc2ff0536045c3284b3f947e18820efc1df0ba50f4e17883d2839f073c1524b2595262162107c2fd0532083c3274b238a82060a585c3a907661672580c44b10c5161e49b89590b0e1e4a571c48111cd2b860c788e2847f151c11f49d98a82276256cc897113a20f4439857b1251278e2bd89e285630ac444e883d057a21ca568c621124a2b3e31d863f0c522daa558c28d0fdd2abe5528aad903e0a3c3ee4aa5851a26d254cc1790a8e06c2541ca83153505160a2827c948311145204a97851a227405280b314622052448c89110bd2a3e2b688ee912315b45ef46ef832a1bba0b4c16903551b1e119832118161742210c47708d61084448435d8d8e0d72546c45d0b312a1e087808b0215162622b8588921b2434307886a9207240c309886a87930f24580886e8e9b1d3406a4a7d880e27c23b0c76113b929b620380788b83008c064455b927a017c03c42218ab608842e04a6b881e1092533c47b01ed298e12385ee94ab1194075472381821d4235fc7230d7d29462ad8b3a863f189c18f4a4d959e188c472489183ea13da0dbc269036e272a10fc21f00f1053e51b81f509ee053c27946e9829a26621e9c06302fa2242158c6e9058e0ac2012c3d3004928e601c87e8946f11c4592435f8a9617c201cc61700710d261af8348945b16ac327457f8c4628522b5c57f0ad61caa50dc471081e24fa50cc15f13f1284e0c38792883f107c0a549f98af628b24fac0c30eed276e30a87e893af148c28b88c8806300cc018850493a715e4279474d8e9a1a7c020456f8cfa09e21e4c60b0c1e21a2057c3570ade0f2200cc0af003101c61178070905310ec41445558aca155212ccb1704b115862fc856080330d5400c4231833e08c2404c66f101107d61a381f48aab) (ReplayFast.packedGroup 6 0x23441ef83db0bea0e1c30b886111d22fd423c8b57102219bc47086130ada23625d3cba717e62fd630b88e90ce220425f9ca9f11a20e841cf839b00de01b4034871d16272eec5894bc7953e2344336867911d200e44474bbb8e1e184c4304ba7921a239454f88d110ce1d543ac895912ae2c5c4138ba7046e293450d852311d227644704ba7953e234448688e510ce1d5c49684790e1e21841d0839f073601bc03680690e962dde3098b12930f2434472856d130e2d225aec53f14512cfe2938b3f16912d662da8a288a03145c2804b49921a23941f083db0ada149c2e743498a7e0d225a1c24b0be12c6e02480788693100c22a84b506ee22fc1a4838e8a0313842804b17851e1f92382c617097223a2198c3310e092c1e1bc843695b316d455a8704956310241b24a9f8e1e18544304a8d86ee1142543c4b906612a1620185f28e3b11041ee83db0a5a0d4c1c2871d046d28661da8137058224961d68336921b1c3c307886091ff04dc03c82c10b6e17c247cc2bb174d083e317820e85ff18bc17f48ed85622b621c4c319071119ee1668a188c4b19bc31245cd891e173226ec547150912fe25f867a88af12fc22b4139897e04e2251c4bf0945102e25f840a897b12fc25e44a5897e1292084c4dd0211136626c810889b7136c08444d789ae042226fc4df021104de09b8108896b12d4084448d891a0422245c48b021112262448108889f113c084445388a60422268c4d1021110262048108899f133c0844405880a0422201c4030211133626681088993132408444b7896e042225cc4b90211132e2658108880310040844497892e042224ac49502110ff61fe81088cdb19b4084449389260422099c1330211126624c81088cf319e408446738ce60422334c669021119c63388108826b04d408446778cee042222ac45502111c1600580090e0922561bb850c90cf11e458b451987c20f741ed84e10a320d4c5a148118fca0a34447480d96b21e3a3f5c8d10f0311143f2470f85121f92280c3dd07c21402254cbbb11e506260e0807881bf24b42128603081a10ac49d831f06a6037c38681890e222c1a084cbf30952204431a8781101a1fac4768289051a219c44a817105e228c4387824f07ee06ac084890d0bc2081a476c7eb0f020a241468867112a063c38747818fd603bc2548289051a219c44a817105ca26a400388ed003a1e02476c81109521fac1448867051a225430a82e502e203bc0038613135218d44bd88db832a064c127827b0192075401181fb0b122d72463c08b16ed212e12782e5066d1e7e1728171000d1c3e2548b1b1351042617583e502062d2206bc267057218a4088810908d2035a140ca87050114261888ab083ff27ac0ff44a991fe1fac5fa88db0952219c408884b0c2623e42bd870f11da1e7c49285090dee231c4f2c14d1281249625488670c2623e446d85170c321fac38788ed088a26144d148db8f3e12a44338bf30a82065446d8b729203059c0c8854116e523f60c88a8c90fb066457f470f8952185443343b987720d6c38783f88f3f1e7c254886711b62fca416c5f50bfa2de4310479f902212a443388fd109615d43f5892505a20a3c146882d112a270c3cf86190c2a23b422284870e8a17fc473479f902206545068a2f06160eb443e81ed12022e5c31489e50c2e150c47c879f13bd270e289851d032a28345cb83ac924b24942548867101a2c6c25488670fd60a345188894924b23f449288c70f3e2f1c41689c30952219c5e3882d11b614cc408884b0aea1fac07782d1051a225400382d510fa18a431c87a712ae2a6c31081910c2e2a7c13e49258952219c3f5892511b62fd2492c92517e72f1c4164925924a270e40684a910ce1fac4088635051a22540c782e707ee2bfc33d49258fd62494147882d051a22540c7813d075a09f2492cbf311f223f4077884b10220b4449284a910ce270c30a88ec924b12a443388110fd60a3444a828f105a150c30c89df000e18a44924007800e09e430a80c897eb0a3c4164bf38952184c433492585aa21f21d2c629074a249450d431b863626425f8c86313c61e425f6c2cd0a2e138450c4539832a1dac1d68a0c830714e40c14be58b6a197a5e8c2b912512f3e2c387a0979b121c5514bc7851e1faa4d8c5b50cb923fe4d88894902312a447f886684930b6c4088303067209242774bc18b5e1572100c19504012efe2a0867504ba160c2d785ea974f06dc06c4a13941a284c13e45938b6a15042c94b9983c607742e84b95856e09d2370c199009e1abe357827c817f1b8405f81f497170b3c51a4b6f8672085c2774b23838e03345ca4b0d932205245174ad385121fc206cc2bb01b1037e49680df081a29244954a8f951e23ca435c4af0226130a228c451086d1a4e14687768c7b08bc2e846258b720c343314529890e02f4167852904ea1bcc34986950f4e289c31e45298c02181c51142c388f214a41a9856d058617fc301862489ff13fc435483189fe20c22c4c4ff0b1114c627f8b6e844313fc11041458a620512558c4ff173127664ec8144951b2c8c0a241838306051253fc4ff14fd1bbe3778144833b13fc0ce46ad8d5a05124aac9550289283650681448a1313fc28447e18fc205124fbc4ff13ed16fe2df814489fb13f40a247a58f4a0512100c201028925464a8814492a7))) (q (q (ReplayFast.packedGroup 6 0xac210414f8056053a2b5c02b0ad51586015892a83eb00ac0fa430180560c022adc02b0d85153601585608a3300ac49045018056281a27bc02b1389015e0158056883f00ac4bf43ff805625921f0c02b0f110f7e0158aca874700ac1d143dd80561a021edc02b0d110f4e015870c878f00ac39543bf80561a3a1d0c02b0d4d0e7e0158696873700ac392436f80561a2a017c02b005d02360cf808c86db1c844f34369832a2552128ca69103508c609b83ac840f002c40d41c99126062614687e880170a3c3ec40099166002c004869282ff0a243f1416b850e20aa095c405072102be0668207066a0eb402f81fb039208c2002caaf015e01bc002855f01821dd40b582f10c1e184c44e88970ada25e410281fd00be0622002c0af0fba01bc0608775014a183c0bf889d025603344398629088a067c09d88890f8a09b42938251153600143c8425185e204ac27485c7019a05ac0c887a30296070403c83af15c2156c02f8091046316641d483d5142104ae0668873113a18a4222819f12f2226c0958613112e094444f86170d5a04ec44487c504da08c400289a284a30bc40b58a7504a222cc06688730c5223f430c8231161e12dc5ed818f0cba06ac2eb855a800b138430c892d130a1bdc5c2861d002e0012118c51702ff184c44b412b913a18a4095889f11fa19b430c8aed161e0d34289851702fe225a095c16b0c92063c20f40af80de0a344dc80af0abe0a340608777019a1f6c05289b50c520acc146841514721fd431c87a7138e25d4393861306fe04ac3f68ae115ea01243f140af815e0ebc55240af851a03043bb80cd02d60bc40fe81c10392156a037c7d7051a20f2036c2bf11cd003618581ed0c260032034c43d08f21cfc310400d805601bc034827d030e063c5ed8619087a01b433586210f1e1e4449b892d130a24ec0578479162a08c448284e1063e01e428287f1001a2f745fe854d06f60dcc3888369081a2a2c21583bf0e190da605280b31462204a1a0c63f029a2172118c47912762614496843d04621fb43ae817706822aac54582af0abe294c13c81d510990d0605280b31462203a118c479087a08c4481856d014a217431f40af805601bc034827d030e063c5ed8619087a22ec3f98911120e01e45d284e104621de42d08505152e2ff455d854d06f60dcc38880af0e1901b621e884b0cc20cf419b83e90956046c15782e905aa01b440a847b121501be0348bdb0c3219bc12e8b8914be212c1f482af05d20b5408d807901222a6403687f317ce241c4298815152e117423d88cd17f61d1c3a186c1125e03ec4ee81e513a101b621e847915a101a6289851d0a2e09f40c78bdb00f2096c0348a5f01222a640d881770eb901a64828ba1001900ae034806d00de0e6c1cf83a1153e2344015870f0c3221841a0843d114e145c5bb4341805618644868341097223a452687b70e5200ac3878861074201a4037839b073e01b430c850116ed0d061a088c1074201a4037839b073e01b454f88d100561864220851916250d062298759162e209c3f2828d111e09bc198c079075a29ca137c405026e04220f9c167031e1c9c1d681ed009206a20d3c2e5043500ae54f88d1121a23945dd88d9005623845a485270f0a1d6c0d38b3f10ce17dc382898706a60dbc46041a7953e1faa015cbbb0eb22a7c468802b087210f422088c106ee14fc2018781072e2e6c1e783d11696137a015cbbb11b22a7c468890d07ba0f6c0f988c10a5a0d4c1c2871912b200ac4748617149900ae5dd88d903e6230454f88d106a6069c015826f080216d43ac84b9156a0cc20f9c1a70eb22a7c468890d11ca0f7c1f083ff0806219c3aa895916b22fbc45f8ad911d1069e5dd88d9153e234448688e5034e07cc1a0836911822d5c297882706da23a452687b9071e1d6c433436d8eb2092c53d436997e60d060f98bbb11b21d6454f88d107ba0f6c2fb861716b223a446085b50a5a0d4c1a08aa083e7150458b8826834f00ac5dd88d9121a239454f88d107420e7c1cd806f00da01a41ee83db069a09bc0d385130a7e1504460836906da209c38784f7070a0f4443081570e36211449683d303e6121c21580b30fc909be48688e5153e234423c88670eae24b452d842b055e09bc052827910c1069e5dd8a9f034e0da45cd845306ee0e5a1b7c37708a610da0d3cbbb11b21d6454f88d1079e0f442f485f30b6a16dc47486170e3a230422985c480572eec46c8759153e234448688e507be0f840a684f711821dfc4708ba70a7e00ac1b78bbd079e0f1c2df85e90be623a42db86230c2e19343dc87b50eb6255c5ba886710c60ddc2298827034e1a6a5bac759153e234421c843d0b8b137c2e284d68eff24344728a9f11a22d242b685270efa1dfc4c2893b12ae2dd427a8a61083a2d8a5d3cbbb11b2053427b88c10f022d645ab852f17e92d6629f861716b223a23c0c53f153e234421e878096af229c408c4031021229e48688e5153e23444538866902314fc1c7c37708a60e3a3c0c37708a6100c1c744f7953e23441ee83db088214b41a983850e36261427b85f70e391d6654f88d10f020e841cf839b00de01b40348b570eb22f1c4708b3f16251d66408890d16ae2a7c46888e510ce1d544ac8a4d11d21d644ab8621174e230433788e1153614d45fac951104d2d5e48688e5153e) (ReplayFast.packedGroup 6 0x95402e820481bb111c29688e68113064444a40078fea0a343fa889f000e185417388f70c1e184c1fb84d5122a242422288870c52037451880a50e4607cc393818f0662233c196832f03520d4c29680890d722bb44fe86790f4e02bc20d40dd913e001c26a88870fea185447b84450c2624243078915029a05c442a857b02021e9c4e3897512ae0c7437b8a61119e14e44894007913e183c48a80070606283416a86130c2a220413e8193123a1d442c4802304f1001e44f8817110e2e4422f862901ba244c33c800708ea121430988cf10aa24242968bcd08e5121633c825d0a9614e420186590be2155c27f8a730aa511d623a87f481bb1fd406e8475888a11ce30a88f681bb18a42398855133e1e9c4ab89750f4229bc2ba87d11536184c506890905ea149c4ef8a610bf617dc0a98b8d053213cc4a880dd01b606e428088ce88e71fd430a8613135223dc48480a5090e11142b689df0bf2288a22fc6290fea117c30a861311ee242421f8b3d0bf2277a22fc9130c521fd4225845f119e11cc0ca8541123a2dca239c9f70a462b8a22fc7f5089609742a5853913ee2b8c28b8909138205a43a844279536254220dc10110a90fa64c2892d0a4e15b45c243c18cf22cb21dac3eb0b922d3a1a0c34117510b862be856905c10e06220852d06a613cc57a84f909da180c27280130156108c3468473090a0f1a190c48708550c7631484410a5a0d4c2bd82bd15ea13e45e680a5029a28c440b40d98a82036205dc92d130a108c215840f082202ec20d82e182a6158216ec92d130a2ca2131c13300f10626311862111ce2b8c3c784690812256457c84da819b11a426d40978c26072406680970fd20a3c41581950a82230c5b940d98b5e065428540cd8fd20a3c47785170c32025c41580cd01b206244498a5f07d22e245ed860f10160abc16a807911ea21ec09b862907690366415824b012d033641580d9118a025c066821784be20c2066c8f701b22314477851709c2025c06688490312224c1d6869b13ca0abc17489f911e9040615e892881b3072447785170c32025c06c88f712da23bc28b8619019a212431181010f22188422687e8820315ec4c2893b0a3618e441582af05a20fdc40540d98fd20b042268b8914be0abc16a82e905ce21ec47a880b0c522b8c25c81370c4a01e202bc95914de0af4311857102ae08bc2958a1f16661b8c0dd85b315de0f0427c8b350c0a180c03e8acd00220bfc45e805701b21a7423a864b08bd025e16e887b019a0b84080830317660ce404b81ed04c6085c13e410191261a2c44982e105ba21ec08083110a122832170c2dd10f623bc06682af05c20b7c16a88f5112612a4145882b063a0c44080431d91e6283418e88f717d21984110879485bb23cc47780cd10920b741908689045e055c15785270ae20b9c174880b11ea18a44cf86e313c62ccc50f87a700a2014c3c885f712ea218c27c838112ce0ee21f3c1ed06790c8647983e710560b744778527019a21241908427133e1e9c4ab89670c42062430b86a71125109e47a82e903910c8629380cd1092283430c89670c421e3c3c8879712b224ec396899f11ea0ba44498ac306422acc47b43e790560b7415788f311de03344248571084e072417488f50c52267c3d087a712ae283454d86d704560cf409b87e900f22f6c1f346d78a4e1e3418e859f11ee1a5e25c8662884f0b7447781c9055e23cc066884905d223d4314899f0f420c2c47b8617084e277a16ec69703922bec16e46ad8d5a0d9216ec2dd10561b0e1d686ad826e09da353c30b11ed1a7606d80dd0ac10b7616e869b83da0cda34bc7e90d2e202c146889307ee069a34bc9670fd203bc14688930d2e185c47b8b0906160cdc04b81388d2f23cc4778527019a212431087911276267c4b6469382e206542a08253035512f612989f0843f08140fe808b043d0ed64b38ae2819b033430788f485bb2bec41540cd8c2603320d3c28f105503360d388ef076a23cc0c48893019a21ec25e82bf05ba202a25ec8f70c2e033443d86290afe277c3d084278fd20f9e47b828f0e4220ac2c3895087530ea41d98598876b0ed447b81a7834e07221dac0cd084e03bc57d882b07ce001e129817105ca0ed44258007075a0c24463442790160b741f3ca3311250b7617883e6854f0ddc46a40cd819a224c18182dd02820cda066c101149e033415381011125033606682dd13c10f3e09b8078819b0a9c06681010606224a080ca3311ed033623284bd019a0b740808079079e224c16e81470d150f3e0a081370675040616e8426819b040406680ea854f2fa432d82dd10ea0a9c0be88ac854f0b741538465054a072c45181c300f2018443a80eb115a033436b8693079e2a52349c2dd019a0f54456817d04091a3e16083368cb3152c54245e389721982277c5f30cb217b2140c2d703df237419b81370451033606682e30dae0a0434788ad02fa018c2f184ef040a07ec1e881c303de024403c44ef874e109c27745e385c6228c3c185e3074e07ea347c0cd108e0442345c28b10550a0607382808d130a2c449438f880614fc229837708a20e3c26f839714e22e6a228c67911fd0d261bb834908a11a062558a8c80831a7402040df81021f62015c02b01bd171601588f8817f00ac05f45bf80562b1a06cc02b01b11686015872e8843)) (q (ReplayFast.packedGroup 6 0x21642228865089a217c2258439107607bc436856d0e1e0b443fd805b039f25444ca405b826a124c15786170b4a1edc326897309560bd42e684d907fa22dc0e7805b0ee51ede3d987b7130a1cb40ee85d08e1f21bc436856d08961114432844d10be20ec146899512a213842d2870f0f661edc4c2872d010b1bdc27985d10b9e005c04283b88e1f21b40158859049e21bc311864912e60bd4187870e83df0abc33c87590ff60b0416881ef005520ee28b83490a4e21b210ac21501060e8241cca91005520c623c8636904f02d405481f490332ee43d3425784ae00aa3fcc58310f10b5e16b802a8fd711a426f413f827e058a3f3cc070ff51f961bf827c860b0b5c18242598106085412c41918c6e189c0c8454d85da00aa254c4e106a60d5c2a64485901e190440a848515521fea242c629033e12a424282bd0055121655487fb090a1f4c4ef84450c2a202a320caa90c1e1fea0f8c319033e00ac1f2824f03e10ec636a8007063727cc438419d8606278413e819304920674440807904b60cd4075831b01160ec40b9864104091f5e2bd81008fa3113c3f441e1895a2d020eec1e103ba1bda3e0c46b08451ee64ed87d88f5f08440c5479f8c1e216a3cac57d0ad224b42968353162a02ea0dbc2bb0c5e2e340db869c81f30d4c220842b0e8e1d0c360892f13a227740b081530afa079434e80f88f131ebc20547858f361e444a6898514ad1e0e0bf885e8eff08d44e741cd8a4e07323b7c675012e1d56432873d85121fa20cec19d060623c2392c31d10f507360af84f881872aec2b0405b8926030c02d81cd00f109be22984b90bc609bc1b2472389022672347c66d150d15fe18f86370af20f1a0a7c6030822274c0a744a78a5a117c414879087cb17443aa85ce80df20b44ef402b8fae01bc01584a710720a3c33e409d8cf21a3a037c7250efd00ae3bf806f00560bd41858303075a215441d86170c5e027415783270656129c41c88a90c1e214c29d848711ce1e844ac864f0b3e0f9442889c30a6a20621f2c5130be2101c04a8843036214dc40c409d80560274391806f06162154181883b075a04dc3eb81310ff20f94428877f08f602cc309884d051e15fc40c43e58c5e185c040860f10a6184c15f8988813b01bc015830b10aa0c0c41d862f0c2e0eb403d82f50efe20fc3e083e5013a0cfc13b82c11032214429a86210f1e1e444ac893b0ca2193c55b84ad12861dbc429409d80de00ac1858855060620ec3178617075a01ec17a877f107e1f043c1867510a6129c23c883904f2184c052884d0afe2064297886300d22c3c3c78791057e159c2bc8959125a1fe4328864f08560304403859f12461cf42d6809c8aff01bc18588550c2e1dfc4a088430afe25dc4fd4783897e1dbe307872287cb01bc015830b10aa0c0c41d862f0c2e1dfc20a83e50cee19e442984a710a220e413c8613014a21344ef856d0a4e0afc31087f90f2203041f48a8b0e7a248c23481f3000220621f2c06f00560c2c42a8303107618bc30b83ad05ea1dfc19f82770582026c40c88510a6a18843c7879112b2194425584db08d21c8c307827910a6184c05287e7151500ae0158722843b2dbc19b419d93220f9410e8a2e80571dfc20a806f107e1f0430788530ede09e430980a504fa21343c187f901821f5c39e87270332065c40c86190a4a06741f28863107600043c787910c5211a449b893b128e00aa3c1c06f0c1e214c3b78279014a184c426877f090e1e0c42a86230c2e03bc13e87d7063620ec15f894913be0a3c4918851128220623c1c77f00de086c338866f10a215b42938a8b0f2218842fa85f903a61f5a3b7c7d70f0628343b747838efe01bc13688a90c1e214c16a883b0c52121c1578a8310a20b0430c806f0c1e214c16a883b0c521dfc13688a9090e0abc14788e71032144c29181b1108601241984781942a0a143d0457f8fae1134310852d0afd1dfe25388390c2a21223b7c28f103118060ca85430c011d9633c86588eb319e409a84930c951d5604285188ea32f6c0f687188c4b19bc31283cf09b51d3e3378b7a8e83061c3a0819486fb13842d28b5509e60df42e7473f833214fc44a40898a860222397c66d0bc51cae256862d11d60854041886b0ab51c9622287d68e47129c41c471d80f60eb22bfc6131099015e15e857f0f421eb43d386e512ea015a38cc6710e311c6e33c8719879e0cf2388c3ad0656085a387c335066e12fc1e7470d889e10da15ac2b502be264a382c5f10be6155c27f46d785d2142235bc1250d6e28d2300c3ad03da291a1e8c2530cf214040fb85f2853b12dc24584da852f053437b41ff852e180414e406187560f4403081fe8d731454270856d0c521d9427942438486237a353c2210cc91a2613386888d1b099c5ca468b890e2aaa344c2b51261192e22a85fb8806137a2e4c7d905721fca290c7db0fa62d844fa450b84ba0cd2260c615105506e60dc82d5128906e659b88728107020c26141b5837206d41ff408381061302284c6770d861a6a280c25d0a0219e419b45018cf21b0a254c7f70c2a1e7c172860f0c2626a40b8876f049e007446d81a8890b185c30c881708eb0c2c506447387b61d3a22fc4470c41106e33c8970863b065451742558c32148427081570ae22de44314191863e2bbc31b85fd09e6249c1ab856080bb) (ReplayFast.packedGroup 6 0x6743ed860f0fb21eec3ef87f50762265c17682ef095600ac3e98adb04e205740a8828508f62aec1a185608517183c3ec819d0fb6010c14584750fe90a2e0c1862f032a053402586210f1e1e644ac871f04de1fb40af802b049e06ac0d48543006a1f8c1a98a24807f063401f4217828a182c3f6870f0fba19d430687e90086012c12e86cd0fa611ec14582770daa0cdc1d6821701221f8c253814d14c90a2e38787dd0cea1b343e9819d0fb6182c3f6860d0fd2010c4b3804b05d20bb43ec802b017a057c34686f30dda1a543c88a030fc62c7c29c427f850e1f6213ac5711045085e33a82170a71067616d819c84931ab434d40438492183c02142498cd219dc3fa821b96da1f72021c7d90b2a29a402187f10c161fb4293860d0fd20e1c28486cd04920abc17687d30fb600ac5c9857102be1a243c28a0d046e18043f141838a662632021c60f0fb2010c5344089880614fc228404380ee1fd45b687dd04ba19cc0c18089067a010c05cc7110c01022603b87f516da091c3ee40438fc601dc3fa8b6d0fba022438a86730c1e182c3ec821b04ba00ac3f6815f03060b6c3ed82ef0fa60abc3dd87df09b6137c19e82f5075a01ec05c8275085e246c0ca85410f4a010c0c281aa84eb01dc3fa8b6d0fba022430787d90e2a00ac30587ed02be27443e840b984ce1d7c3b48a6f129a171405c8274848f04dc198421b88120cc20c1c0770fea2db43ee8501028b183c57b408995d227a403b87f516da1f74322850080ef051433980770b1e160c41b84b70c1e195c32e85db0c4a165203bc6730c161fb4044840300ed022633980890c1e1f642f9824b14d10226339860b0972197433085df0bae183c04440fd832a150c5cb408986161fb4044865900ef01dc3f140898fba1f6413f87d480ef01dc04487f280ef060c02580770a460dec1bc80fd0f2224ec10d831106160a2c3ed421b8306111c02580770a460dec1bc80fd0f321d6c3c8893b0436157c2bd802b048e1f6c4f687d30bce0a2e3ee82b3121e1fa430a85950fb1091e02580770a460dec1bc80fd0f1e24dc27082468437012c291837b06f203f43c8893b130a1e3c49b84e113ba1fa410d87db048f2bcc5f4421b97a22da20c1c1830bc506ee25c8624830702243f9804b00ee148c1bd837901fa1e4449d831106161f6c3ee8629056618e42af828303061f6207ec1bb01f9060e1bf840909d21e3c3c88937127618ec31c84690af600ac1238a6309de167c32d854f123e1d0426d8091135502260448738828b122c24a868f106d02264cb874f011212ec41b408980ee148c2c78c050c1e18343e987d90fd22e4c044860b0e2a191c3f6802b05b613841a987db04ce0ad2044c645043501de0a287db00ee1fcc314804b09fa2f944d887dd056602242af86390f4e255c0dd87ed04f6060a0ddc52d08be12e2044c593155d01de2da88a50fba16d455a80890b0601da044c5931369012e1c387d9009626e203bc58f106d012e30c86170fea012c3f885b50bea02243f48b5d0fc6110414587dd061609f43378077101206ec255821d023611e45fc428b8c32012c3f886170fea276455241bb8cda1a5a044c38716d1012e30b87f5070e1f6404487e3009612e40dd87f313b60e1c3ec82c3164d06ee1c38ae880970e1c3ec89b900960e1c3ec89db0c2e1fd418887db06161f74159837f01121f8c1c387d90c3217dc2fa828b0faa06541cb853d0fda28541a988188097185c3fa8665070e1f6430c8a0d0faa02243f186170fea14dc2fa859f0b7a141c1f8828b0fba265c03c87f307ea1df449d804b005615d431b84790f71012e1c387d90c32185c3fa887d0eee28343ea853705ca05f41ec8279009606ea1fac3f50b9d1bbe22087e88a0f185c3fa8619141a1f54330867115c90e5e5e48b96811318643c086ef0336185c3fa80890faa14dc3e487b703360ddc229827b00f2199402284050a0e0e5a3e4c6190f021bbc0cd86170fea02243ea853709721ede03c804503770e1c3ec85f90bea183c30a86130fe61fa44b387ed08f215b431b87a7138e25d4515842303762ea4052834d005605344af47818c32185c3fa80890eee21f455746ef8c32185c3fa808915fe2aba044c377032a02242a187e5035e2e5c32a87768a6f186429b87f10a4e1f244c745378c2e1fd430c85b50dde0ddc3f1852d0a6e1fb41b487d48ddf185c3fa8619147a1bbc3f6852f0fa91d6649d892d06ae29644a347458c221fb2387c3190e7116362c6802a8df30b444f1420b8baa082c2e746af935e216232bc9af132e21622e6c619129516ee40686208aab1be43d9865689cf0a343f6417582ea00aa239c2d10e8910362ba85d0852f22bc2e7428589ce1552137c369032a1aba0f7c61711a626820e7c8690a5a217a069c40d08e62b5a02dc44510ca1834226885f08960a3442c805b10e20216338826e80b7111443280d300b621bc1468859089a217c2258439010a073c43682c103de157c3b2828f103507be4e689950f4e25044ba8296839f188c3c04085889a073c42f405b90de188c1468859088a2194226885f089610e4157805b10ae2e745e984930eb204d4308886d10d215b40428377086e12d4076810d0216017c0328c0700f222dc0cc85bb0a2102162d2828509c2149c3af877b0109016e222886501a60abc4378623051a))))) (q (q (q (ReplayFast.packedGroup 6 0x1fec2bd80c904f205f419140c995521fec20a80c904ae10542e08204801b1f4c40b85bd15521fec006859c8b7b0a2c2d3c7d30b3b0a3c3fb4593851e1f4a26ec4dd0ffd0f0612b83370bc20f022c8c4b509b5162612e854718121c6a071c0e30d760e82114c229026e213a294c57b0a511616146801a8aef0a343f140a181421a9229bc6790e0a1c6a283c0af106513be28b8527094205c2055c4110156109226ec28d0fa503260be80c8897b0a34533416f82de269441744a986b212a20f0c4e7112d001629d80050ffd00ae0f0802a87a30f440154243848600aa030c0610055075e0eb8bd285030a0401544b7897a00aa02ec05d00551286349802a843f087c0154475964600aa1d7c3af00551146425802a860b0c14015443583ae2c2a217c1d7159d101e570802a87ef1e8c015423f847e00aa158c1d705610fd60eb88ec828f051c01543ef89ba00aa1f2c1d714a108660eb821886cf0d9c01543e3935200aa0eac1d50055033e067802a87b329d401543c197aa00aa132c1d704c90e760eb8b3a872f0f8c0154395965a00aa1c4c3d9005505060a0802a86ff1c5401542a3854600aa1b9c4a100550dbe4de802a86c71bd4015435d933600aa1a1c97b0055017e02f802a838b071401541c1838200aa122c2450055072e0e5802a83f307e4015434183ae1672031c0630055071e0e3802a849f093c015406783ae019a0e8c1d703a10bce49e802a80cb0194015418583ae06120fec1fd00550816102802a85e3075c17942ed8b0a00aa175c591005507de0fb802a82e705cc015416582ca00aa0bec17d0055094e129802a85cb0bac01542e385c600aa161c2f100550ade172802a856b0c0c51782d504390ab64c28a9d068108563c8892d08f229740fd82af05522b7a0fdc479125a26145448ade82e31fc4057828f106502be0b880af03f60c7444d41c3888214b41a98a5d046d02be3f88215038605c40578289051a21b444d8bdd052f0c0c16a82790c2a032418780230b1108ee09e8330842f256c01541c382e20a340ce889a82e3085c15a8619015e204c44188f304761fc41568171051221b40e180b3052e183c488806905150a5e44187f1051221b422289130c5e183c057829710250ad644188f304761fc4156828910da2414506860111960d4c3078445015e204c4a48910855b1fc410ac61304290a5e52a891085170c2c3a841c3815e204c15b82bf10da183c48841718d56245c0a2c601141902be3f880af051a226a057c14515a621b4173860f015e12fc1fb40af826a1354569886d0c1e184c17383191106070c0158979135205c405789a683870514569886d0c1e244430989050fe2070c22289130c2e0af40f789a10f4e255c3108a0d0493180435541458fe208543f8828d11360c2c3f8821711e60a3444d82e7028a0034506423b83f6226a10bc4150fe2070c10ac28910d907ee14687f08387185447941b1871200aa056c0ad0d7903860e1802a81af07ec015402781c2187c14382830896111c21e8439070e1f8c3ee87e914d2254400d87f301ae1f6c26a8303061e28bc3e980790e4e12040f6877713821fb4013845d0fe215b431f87a9125e1ca460081b0804f0d8c024801b0fe605cc01381a5005610b41cc839517da1c0c1568407086a1a9c3fa40d78896006c3f984470fc60a0c3ee8a6912a210f43f480e10c3e0a1c21c83870c52035c3e9848113da1e843d3893712ea18443f68215005607840d881730eed06c63f187dd005607841f7824f12a2138412181a90362061c3a0854b0a0a1fc41b883730ada169c1da8717143a01e4375807b0475035e00d87f30c520a0c3ee8a6912a2035c0158745042b15ec0af8b310ded035e17581e113ea0cc4098805f07b20bd406b41e1831e0cc402488e281c3112c07080f180361fca070c2cf057218d422587370fb629a426a87d2813f103c256862d073a185c2dd86210b521e3c3c8879912b226fc496875b10d6085455d87c103c2020c261836f0e121aec00a80f1013e1a1c1ae80e083e3185c2d2851d0b7507862238b8083bf18ac590405b80b61f620c1c3c10055057620185450be5054604b8864828b19c412440bb8a5a08dc1a98791017626143ca84ec8037010c3dd87df00961c3c3ee860d0fd2259c10b87f1028a06743ed801b02ba060c310878f0f2225644c281510fea18bc5668ab704de1fb450682f5075a0f0c03d83df0741054602580430c1a259c3f482170fe21c3c3ee814502ba060c310879b129a006c0ce87db0cd6183c366815082bb006c38787dd028a06743ed8043042e1fc430687e912ce2a6c3cd894d02ba0ec430782ef02a305443ec415d842e1fc4021860d12ce1fa454d87970e5a1e6c4a6878f12b2255c28e801b0e1e1f740a2819d0fb6012c3dd87df0c5e2b3455b85a513aa2afc0f082f50e4e1ddc0ae8285115e0a5c2e98577046a201a0aec19d0fb61eec015860f05da1f640f881518fa602f4346401b8e1e1f740a2819d0fb6067c02182170fe218343f4896700961eec3ef814d0c1e1f64145851d15361e3c3cd87910f2e255c4ac86c1125a1cb40a88acd156e16944ea81e105ea1c9c3bb815d00560f94176824f0abe07c419a81d5040a1f4c08d801b08f602f415b8ac882bb147414288af03be0a5a0a8c04312ce1fa41458a9b0f321d6c3c8892d12ae) (q (ReplayFast.packedGroup 6 0x732007c00f00810f36311864e878310fc3b841298aca04a21d3c61714810e864d284d0873f1dbc0e4438384ba1d9210fc3a7043d08fe129823e84bf097c53e43118b062f020acc0af02b1023e04783cc85ff17bc2f4824b0a9d098e131800c85f7087413e40fb8166049407d42e3850626ba16fc28910c90a7625d800685370b8c006429785be0032134c311000d09860e5855c84830a345b641d18cda001a04fc46b013d038e181826100e609f428182a505f60e740a4875d02fa01741e080b5851e20ba017c29d0fda06d40f5863511de1f2c458828f105e0cc4039802f10fe0c0c26a831d0e4e0bec14b82a503a22692017c07b088a11e4311863b0f4e271c52487ab0eb6185c3d0895910d629bc008800d0262142c17a83c3005e181c13484250d06029405a83a107c61a1458e402f841e038c14d40118c46111423c863b0f561d6c30b87a112b221ac3d389c70f5a1b04537828f12922f1405981250c0e0e0c07d820f002200ba0dac29d11de11143118a330c2e171c3e588b1055e0b9c15b82d5001a21fc243853b178a239c3d087ad0c0e103c147851314de256437282ff041e20bc198807b073e0efc373856b048206d40a68941172e275c0ca44df85121fb2268c2b7049e035a25cc7890bd10446088800c844716dc111850e871f19e41c744b58ad22fda24cc3ad064e10242f941eb8cf22862044c679011106d60f581e700aa06d224ac28910dd124e0a082a289231244006448f891e0032245c2d50451119e1a1824f13d6035a036c629090e01b216dc7210512185402d41818c2a054209ac8b9113903a625c800680ef060424584b508ce01dc16d80e8816302cc058886480ef19cc0c0848b00ee0bbc09a86470b2210242f283ad06750b6e03b82db045109ae302826b04d200643434431880617c2200c27d033601e2170c16105c106060c0807780ee001c3068a3306cb165429b429d9466225a0ddc5170a4a20ba0c0c1bb0aa2160c1b2800d03020abc16d854d00861004249860b05121834339829d0c1e054442d87c310ae217c43480b301f211a41988409026e136c21884de8927010c30789948803183c5df899483030b0433985830c8e0cfc1e784d103010d96339849905de2b7214ec25d0cb10936271856909e906ee0dd828f008506ee30781bb00ee19cc14e8401049a206c12e85f30bde150427f84930aa50a7645b824d8512010a0ddc0430b1e0a2414788b7158a0ba42804077897201dc29886730c4a2ac433040778c8614c41b281bb00ee0d943398531049a0f3c14e860f0d1e125414488b686cb14c420483650e5d093612689828b3b0a3440f45318a6201dc2c9c2890a6f183c42c4531851a010a294c577111913f642c8a4b1139137621c84d8897b0ebc0b980d68967185440d40c5818a0032242c2bd121d10664cf85330d21021604284c0844b11343ea411d954a207a042c419055e207c17482b705ce0b5441a800d103a1f542428225010a08941bd84850c9202cc2228629090e04944878aab116a258c3d686b30d82047407d84b300a2014c3a64225816611143148825044a049448789c90705089641284850c5212e4338830b15fe198c112859f00f21c6411582610a0e15d4299878c890b02cc2228629090e001c30b8a81178a252455587a10c0e0d343c887b314de0bfc1078485104a0d4c309882e890b001c54087ad0d82185c473851306f6121422984bd0a0e2a6c4a944bd88a619e420183990582204429885370be20eb4249c22504f9121609280fb00a2014c017c02f0d6d106614687d487c305344ff867c870711ec345893f0eae1e442fc84c70c420e0c215431b82be14a2172c24f0a9a0cfa0fdc2e50019001e003831a82b7124c006414f930a24b423c81fb0846056c0a7408988aa02242fd4191815606420d1c1350019001e0038a0880ff068c03f83f8832315b4243819087a30afc49441a5840a06942f642298cf208a404e41bd837a0a7a1e3c52f17e10e2e296845e851718642bd85170d2204020dcc0d90372106c1e58340801b00344058aa90c2a1fea137c4f509e605840a9867e835f0fc4223838a801b1f4c0d787fd001a0a3414787ff063a1fda0d7caa90ff6190440a81af04de1f4c25e828f0fee184c242426f84de205c3e9828d051e1ffc14587f684df2aa43fd81af0c2e09bc3da89570c26203c52087d284df169c32081af00721ffc30b88150c52003413784848647149c4c2892d140a0aa457a41af89ba003440981af09fa205a0dcc6170c46167c2db864f05ea1c6a0d7c6170c82205431185930fee204c12e800d0a820c740ca85390ffa1f4c5eb8805123606ac506804d05ea06bc0dc867907a217cc2f8855f0b3e2dc408041b9829a185c320881508f226ec25381b90ff50a4e49d8985165615ec5b1400d801a13720dcc179101d03261698701078d00363e982930ffa0c0c18c8aa90ff606e422280c90c82205400686230c32184c517880f030e145c5878621013a1e3c5d5881285272aa43fd84450192190440a800d0c4618643de8613101e145c27086210f1e1e444ac8985127618744ee84f30c7218dc4a38359083211c43c383e1052628b2064caa90ff6190440a80c9056e15ec19140c995521fec32088150192204c2b683238c26203a064c0c9101e2aa430987fa8193157c32088151552) (ReplayFast.packedGroup 6 0x24244861305590c464a0888c83c305fc30c831100ee041c09a820107aa157c23481e10a2e10d400483410912094c0e483950b3e175c0d587410eda26144ee89410a510e560e483c5072a28cc2cd44358a2e186403b81350b2a157c2ab839500b60f1431186370f4e255c01c84238c2a07221e2c1d10a610e561ca81230a610e5609181d08623041c0bf83d50996118426480090aae2d0c0bf807707aa041c230800901b204d4289854b06220b6c10d80e8862318642af846901d2048e311846282132eb43104107840205fc1ea846900ee19e412e8501055e0c441e282f5075a0c0c19480b90812041c0fc81090956048c178c61705b61fcc5cf8a8083f315040ca81aa821305fc2808201078a0ca41d684090cf2042421c80770606041c05c825d06220abc1ea84690247048c0c78394820f09741ea8bfd0f16151c08381f905e210d430a8762872b1cec3bc8523053d048e12e81230356144c2a3829f0fe61de4144886f072a24cc1a043c584ba0c9e33c83b6862319e4193420182fe0c4433c825d04020c9e185833d0e36133427a8502840305fc188850103ee09741ea8077064e0d0410085470a02097433c8261076f091c19e432782fe0c4428081f7055e19e40a683d500ee0ecc2c080d905f20a2419381510ec6111417380b703de21ba193c17f00ee05341888501055e07dc2c080d905f20a242af8469064e2a043d389750dee1854434432782fe01dc5f3886e85f31fcc17c87ec862305340bf83d500ee0c44244815b0012160406c82ed064e090444e889705a20be2193c1d10aae0ff2188c14d02fe0f542af807703920ab44d281790682078406c85570a2e1bdc30c89850f2200e40e883fc807300e42cd8620855b0b8c27e429f8c2e188c4734293855a268a139c52f05261e44431417f817605fc53480770fb22abc0f582b70c2610d2130c3ad06120c9c20485330be10876185852482ff29a41ea807702fe1d8c05d87d903ea2aba05dc28f017616720fac2e703d505fe5348aaf16d202ee4ca828f010a07aa056c675007a1344185850e807b163c01e82e90fb200f417480ad132902de26f8868807b00f41bb803d0a7e143433a827b043902b629c803d8c1a00f202ac57d08fe01541a883c4807b163c01e8077016e19d40a8843b015a182c30b860f039e21a431080a90f2202ec496898502d7157c57e40a9940225dc1c5403d8cea05440b580b7015a182c01e860f039d00f603b843b08b219d42e382610176183c2af858b0f86216c30b83530c421e443cc892d130a1c7c27c84ed09e6004c301842308ee13dc0fa839b0d4202a43898375007905ae05b80ad0cea182c2e1828702a205fc0b5826181662ba20bfc077087619d42e3849101760dfc307855f0b16185c0ab886306a61bea0b5c0770cea054421d863508f6185c3108791125a27ec1e440bb85de02ea0aac3b7105102ee2488646816f05fc307885e815b183c3c180bb0c1e2efc056816b10c902b630580bb0c1e2efc0568869050e20ba056c6750c2e01dc22380bb0b060eac2d784b90a2618843c8892d076e2c543cc875b130a1e3c4ac83110366183c5df8353094e27ec1598423029a17fc301841110d613cc056815706fe153412b8205094617bc02f840a815b1e3c53787bf10360b840aa8273015a02dc130829f0fb502ee307860b0176163e144801a893f0bbc24f8646876f11a423d82ef0c8d02ee03b87c310b6219445b885f10d21fe430b83b70b1e1534177847b0175163e1db80770cea191c23483d7093e129c05d814d04ae08122b5c53f1705159658f88688abb144c44a441f913601dc44e42ab8c2a2162138c8970ada14b4220835304e21e4431085f70bf20e1c5d888590ece25d434a87a701a22f8405282af04f2235c557427186a611042b6852d130a24ec1f484f909e609c42fe8859142a0abc191400d80be003214dc617156e14bc2b8822f159a027c20f422184d2154c11082a4838f0a6c0e3847501ce0aaa2a9c269000d15462cf84ab0a610ff60748530873312ac292436187fa0d841cc454f808e1dd229ac0c10ee9045e1688116826704cc26d8497116504ce099848d09b50d7e125835e894b13d428741398ed601d2077c0ef0271128e07784a285e303bc178410d81de1292033c0ef00cd03ae07780ea819703bc065400d821a0032087c10f0019042e085800c85870b0c00641338266003224bc49700191236246800c80bf017c0064107820e0032031c06300190306060800c8207040c00641318262003224ec49d00190b6616c800c85df0bbc00642e785ce0032032c0650019126e24d800c893f127c00640e781ce003225fc649097d0c5e32483168a6719242a940078cca001a298c65d000d149633080068a1f197c00345038cc6001a27fc671000d0c4e1898006861b0c340034315862a001a183c307000d0c2e185800689eb16e400344d58b62001a268c5b5000d12ee3378006896b199c00343b58cd6001a07cc2bb01f10ab649d82ac81a72b5406940bb888202ea0c4c617031106962e583b4817b094c0d240ad817a02b224cc6170b7510fe1688bcc884310fc210432b86561262235c5350c790e3e2418758822f0a3408b40fb88f603ea1a4c349071d103e31884b4835f14cc0d742758a5609d2159c40f0f81073615986b881730c2c05c40418ae2))) (q (ReplayFast.packedGroup 6 0xb1c2bd852d06a608c42fb8a1717c1047e243802f09c20b1c2bd82330a2a10cc50e87a10f5a1e9c3d489370e0e25d439684f30d8e0d5c2cf81a5000e0dc417a8505064a049c08f8212846314b41a98231046d074626885410be1035e09981c9051a2abc01780e90492012c06b80af03a20b8c4d282a508ba01e42bb8409062611a4243826309b506a621c81bb06d9035e09981c9051a00bc55785c705c6269415283af00f206a4161826300be051c10280d701820ea42ac8777106e071c24b80ed001906a61468249009615b429382c9090e0c5431f843906da1e843d3804901fa24dc4ba81a909c213cc0c3834d0a0a0dc409541bb880606ec32c431b8b3e1d0218ac5270ada0422182c2d1088a11cc24385f9021104ce19981330fba0e64557802f03920c142c9889c860b1f74222831b10b20ba444d824b060a0764446824591ae2502099c33306ca1f740e4844507322abc017889d0266074418a80ae8267072455783b7113603a412282a504c601e42048132876f22743ee844507322abc01783158b8e09c4446828910b203a414b88d710e60a2c2a18195141a0c54132431f888a0e3c49d8985125a15ec52482dd17520c7c31b835902a6189c2b041d9890e0b4421f85ff03b10e963c8892d130a0e021ccc16b072f0d9444e416b82d60cce30a8b24860b074428985170a5a1344218888c854b064c152416b955e00bc0b58b25134a0c1444d8311094218640e489a5090e0c4e22083530a5a18840e187530f210c1601781c902d62c943ee82e98a4e15b424380b3088a0a4c2fa85f9144218da16ac985088a149c2b683e9104e13ca0b5c1c9155e00bc59289a5058609e40528535031e09f412d831500f20ebc20387a700be01244e38975040a05ac4464005800a051a15ac3530a5a24b44c282dd146e120c05f425b8a6a00140e3887283b315ec1a981d91545092602187f2848b13541fe40e181c201e2064c93b019218fa118c791130a24ec5b340bf88820d4c2968afd09f213cc276801309ca02fc1ee86c902c5032649d898516ca18dc18f83570c4e18a406441df897615ac1f641c586060b5c123816e8377002426b40b789fe02da0dac0790262096c19a418989fe068c18583e682ef07ec0a0416f849e0cd20b3c55f05e5045617a89d50c010436183850e81c7095c0fe8205038a017c03c40c7860e0e6205bc0e9043900be01780b6816b0e5c118824480db0ba41da82fa805f00bc13683c8805f00bc3f640658c4611b42568258809f126c0328110805f139c44b8177005e19e427f89050c2e038c30a88ef088a121c0638575056e013c036887f06060e241e7830f0169013e2738897122e29dc02740e38876139c44b8177005e13fc3118679120a111408682f505ee038c53b86ab0c0220ba071c177005e038c2738897021a13fc2228679120a188c17a82f705ce185c310878f0f361e444ac8699125a24ec52181df051e20bc0b783e3032a0c4c0528343022a2eda086c0e309ce225c173802f03460e22071c44509ce225c173802f034605dc33c890509fe294c063846901c60cd41158103141a02d2081c51d0b4a2a6c51f840c81c7105430b862309ce225c17a830305ee21fc00083a5105e180446440c789ce225c0bb802f09fe185c33c8123051e245c027c6ab028a20ba017c1770c6a139c44b844b02ce031c25f82b504f21854477802f08f2038c5f5804f057a2c3443f404f84f2095c02782050206017c44c404f8c2e157c2ec85e102460d040dd804e81c7031c15a861502ee18d425f802f09ce225c16882bf10fe0c140718078818f059c22581770c6a139c44b84bb120a031c13c82af056e0b5417383330c2a294c43f8481021a2f7c314800111922a0c4a8882e818f139c44b830b018e1c9c05a40c789ce225c18580a502ee12ec482816708962fac3ae8481018e008c477828f105e28344e1861915361e4454580690abe15d4157824f0409059e1478167105d05de0bb8445087505de147843507ca05dc4178189049228340da89168493139c44b81b5122e09220dac6150369062630b84e7112e0b5443f82e7056e0abc31087911276267c48283b705ea0ca40c483ac876f139c44b882f04ba0eda21ac3e501d2139c10e889687cb139c44b817705aa21fc31482e7055e112c240812512c612ac10e82b589ce225c17382d510fe0abc147882f066201ec22c417789ce225c21a8177060621fa0bbc0b5086a139c44b83ad00f60ad415e83e502ee09dc0988459802210ee30a88ee886b139c44b8337051e07b441743e589ce0bec44b42b589ce225c15a82fb86160bea15ac1770896139c44b86230c2e0e5c15a887f02820afc5718513051e20bc198809106b905061cb81310282249219cc13100f10c4e13c8615014a23bc2228b1901a5091619b8339048a0f3a0bbc4e7112e0bec27388970d8602d20b3c17702ce1d72152c31504f90a5e14b82690aa60a941f2827c81c30c4c07042598f1e25643cc875b10d609621f6c17f086901561f68054886b134425d850e81c30384152442990de0f1614487f2872b10f44be897715350da63bc834182ce10a2156c2af03d5080615b81ea83070f3c0c141e183460b9c19f417f861a01e2083c54b080619e44b4400982fe0f5403b8201001203640fc82530bba0da41a0400980ee041c1ea81e10b02) (q (ReplayFast.packedGroup 6 0xe1c013831481c3009c4734099800e18d4036806f008600bc04c84bb0a0e1f643ea8387049e03843ed86290b92047a070c1fb060e038419a411f804e277a070c1fb0262038204cc1fb03a2093c3ea4007800e0a3c08f81d90fe5001e036811f03b201bc15b8043005e20d412783e3014a185447a87f303a6024425d89110886233418581f3046205bc15283950ef20d3402381d501de29fc04c80068123269412782b708a20cfc183817f043e022c04883a10ab2119a0e9c11f03b220d4036806f07c625740b5c30b0e4d047e214806d00de153400d83b113290436268825703bd030e578849f116d01b61198615023e00bc021806d01860a3c295857104661fa406bc04b0431030e08f826f1605001e11c800680db05c4021806d005e15ec08f852f02ae08cc061806f09761344086816b01ae0b44240842f0f4e25d43ce8ba880db08cc03781d300da24420e9c11f018601bc0568b02823f08cc0378043005e09bc12a88350af6047c28381590faa1304225808508f208645a985f50bf220c40e987a7014a25d41f08278823f12ec08f426f83b208ce119800b0466030c037823110350956061823100dd08ce061806f14d208c61858a0c82d7134416081de818701bc021802f018608c4119816b026a2c0a0b5c15704da099412a816b089610f43dc42558fe6244422582548467186401785170462030c03780430466141c141826f001f145c3e787f31176003c0f1896c8507010c017806f018608c411985070ae2186428b825f0506112c0b5828b029a0a4c10c84c085270b9c13c8219018a06d443d428385ce1f5410c87e9018a2f2a10cc4790431097e17385710fe620d42258a9b024e1e440a68279018a257447a832303e62332119c6190a2e12ec06b8283089608cc41a825d0c32145c225823309760c2c13e82a5067a01e404c82b104be157c14942b1919a078c14ec615012d0a4e30c851712820d7c0a6859f0dee24e43a042838976035c30c85170fe609be11982698c2a259a132c4bb01ad074619b81d1067d08c606181d980da01ba0e8c13102fd030e0378043005e145c30c80c303a2016c437816b04660a2c0ab8857103606d616c8307061e06d20e8c3c502be009c0b540c3811a0742055c47b016602ac06141d180de0ed430c802f0a2e010c0ec858f0f86216c02d87d9024a07442838571001e15943cc87970eb61cb416441d18b1e07440f2c60d10c90746037802f008607642c787d903a20ed440d821d00f2145c0f1885f04be0a743fc41d985de163c1d8881a83a30ed418684a482d715ec09341358af60b442408b510a35029e1668b4c80df010c017806f026a029c446816b0b2a21643ee8443084505ae0218135014e2234223802f0a5a01bc0b58aaf0b2a21640f281d1113a076421141d1815e13442a084b5049607441e5840b012a1f820f2c135005e05ac03780a7111a010c29684470c3208cc1cb41e389c22fec1a987470e861b0449789d109e607940f180fa814f04d4037816b155e010c01782310fba029c2a185c7051221640ca82a511ae0992053c37b11121f140cf87dd001f138429385710896049454d81270f1e1e6c3c887990f2e054c49b8699125a26143ad872d09e624643bf826904de003c05380d484d312a45224245804e049a119c57b05a212040844231955e02bc09a87dd0512216455781350489086621e8292826b08c4021806f02d600bc2c28577043215ec09a4219888e14b4162828d026a120410c4231808600bc171816b046615c4293828d003608c43f94233808600bc171816b155e02bc2c282330af622e2119c423082a09a409a41278a2e1864505406f80de049c29b8a93024f1614037c16b155e010c017806f015e08cc09a857b05c6049c30a82698392259c146847900960a4c152851716361f82093c6150392049c2bb4233955e01bc057816b008600bc2ca88590c2a22742ca88590af6072423c82690c7e1e9c4e38975054a08cc28b852d0fc22c6c44642338fba072423c844b04662ea43a5814d062109a62ca8859055e0ac4134872711ae14d413c406f805e05ac021806f026a149c14189af0ae208c630a82c703920a344b384790433012c084406f805e010c0b58aaf113a1f7403788590c2a112c44487c5005e149c0e4827108f2223418f823080df0e1c29385710432057c013806e82d70e642c2816a817f24b421e83530566261416e8477017d06be21e852706a60fc415981af070a00ec1ba88030e2616fc105429786ae0b720b5c16b051a0a5a164c3f1168e15442e742978fe605ac5578043005e0a5c164861505c50b2605781c905c6269416489410fc50b264d2847904a60c4c30c81f8852f05ac021802f0ada149c171804b0c2a08ce0e4896708f20a4a0b5c16b113908c63c8842682b300bc293815881fb093c07e4213849e0a020e6cb7f10ad0696553800c82670a3c41a411f810a0bea07ec1a303f60cea074c2b705f5010e05b804281af0b9c17d404981da0ea4102404382660a340218b6b0265010e099828d008604cc0e4828d155e00bc06b859504921f64093857701d2114c02582a5179201e44a0807b080a03f402480af023e08cc2708517051a012c1248127058e15ec3dd87df04c60a5c26c87db08d21f5c314828b039a28743d38bd906ae0d6420b83f902a618245078732824f) (ReplayFast.packedGroup 6 0x1ec039813708121c6c17a80a909e601542b484ab019a03e2054c007005e1d7c3b38a6f0d2a171430380d080ab00bc28b84e1000e18bc30b84f31332157c2be856902a6076c17f869d0b3e15540ff403583d619e412e81e1016611141c1854b0172157c38d833d1316046c4a08035029a035435a86f680a30924008c171000e185c017804b00aa0044028862305a2120451a80dd0f4e1eac4ab875b015203142258b0103de2d6c415868110490316054802f05a2001c51a87a112b2120430b862301ba03143ea83c708721f8c29f8952818b04d43ea40a9815200bc16880070902185c31180dd13b6112c0f786150a722312054c0070392086c01782d1000e28d43d5875b0902185c31180dd051a112c44681ef0d022d6a028c04b12da004602a80070c2e00bc21e847b01ae049405980a9018a15ec31182d1146a1ec4239896312c21eb41ab84af0d8203ec07b805100220fec35f80e4818b035c062804b051e183c41a40c5805e0154003861701ae02cc05480c501ea00f429c88cc81eb035c003802f00aa049423d80b30c2e02a4062843d082a145c310878f0f221e6449b892d01c21d6c58a8abb0782130c25580f508ae2c1a07ac331000e00bc03d876b0b4216ac3a040d780aa11ec21e80070c2e00bc078862305a209cc06e81ef131a1f52062c007082a28cc02a80d7113a045c10d40ad84460c5a02ac04b00aa05fc0568615034d02b602580f500aa02b430a82e7118609e2056c04b01ea05fc2258055015a00bc06280c1115a2404145888110f505fe025861500aa1fa207ac05501b7072430a804a80ab001c0568623005e15ec30b804b087a11e4587883104e6144c28b852d0f42256406d82e702fe09e437080f5104a1d242ae837700a903d65e180f482ff185c06086e10e9203d629c873a81b72564003841514662ab44468007082a28cc31186170fc21b842a740ad809625b402580ad05ce03d410180f5000e02b406d803d0f9e012c17380f10c2e00bc13c8be7106a2c043c78791084223340bf862f110a264451788bf073905fe29f8959007a1b843bc837716ba19542db8a6c81eb001c05680db007a03c4025895d120204ca06dc0db01ae03c402580ad05ce09e45f3813281b7035c45d802f0a2e001c30b84e101e2112c310878f126e00c43c88985125a012c05680a512ba2aec06d8157106a07cc46689dd01a2104417040db8096257401780070c2e112c28b86210f2226144e888cd03e604ca06bc60f009502b602580a1800e090404cc60f1139024610d800680ab066c53686548097001c01786170096015404c886d00ee21bc16889a10f4e255c3ec805b135e188405d816b10b1015602580070c2e00bc048886d00aa188c16884810d5e037442f87d900b626540f7853880ab0244436885b0f86001c0258617005e09044378859015a138428b87d900b604944ca8621033a1e3c3cd87990f2e07344ac86c10eb62adc23780d703c601540bf82bb000e18bc4ac8a6f005e0e6c1ed826b0f0e083c20980a107fe036c07a40d7815a097433a885f0a9627940038617005e145c31087990eb61e444c2878f126e049c126855f0afa17cc2f583eb0b3e035c262417f8b56103a048c04b00860a1c283802f000e0b2c30b862309020374143828917da0244037410182d61882074c9cd02020abc11488568097001c074802f0af6026443686170d5e1f6402d899502d618843c8893b139a0404157804b10ad05ae01785170a72073a043c30f067100ee096803b07e6021a08fc5ab0d5103a604c82070132001c120885910da21bc33a82ef04ba0cdc19f81310759038623b857d052d035e0d085cc8133001c30b802f0086188c1668bed13421e844ac82870a0e1654534825d0a82065437081f917ae0612048c7d50a721f8a037c289043501b6144824880970c0c18783390a15010e2c783c4800f012c147804b00de01b404c8007008600bc048861501d2141c1748481089620ac11880eb0c3221ec15f83148123010c03780070132012c225806d056e00bc08681590a0e15b404880d7018a15ba06bc82b07c603040b588ac812311e408f404b80de01b404c802f000e010c06b80910fbe1eec025826910c61e444968985127603a43f880e113b503a625d80e8823f08642fa85f90c6e1e9c4e38975084a0aa45d44091800e010c0368099005e01bc04881590a0e15b40bf4091897602443ea40d78086001c04c802f01ae047c2b6852f02ff012c10c89da823f026403782650fe1043e1a9814e81af010c003806d013201bc017810d02b2141c2b680d70faa1fa4076c0c507c5026604c828f000e010c0768481023e026402d806d00de00bc40d810f10da03ac0e682bf02fe2242075c2d7063a2784110846501d505fe15f862915062542087c06f00da093c076811f00b6001c021802f09760c2c50683370a2e186415782d715c618a40e640c796b6031c42b40ed81320a3c037806d000e047c0bf85c703f618d440d824f061606d40b5816f026201e43b9806302e612f410282430ab20ea40238a3b0b3203b41ea810e82ff0434436411f8512026613f8098821b07ec25d825703a10386240852f087a064204cc00700da01bc021802f013212043ec87d5059e093c08f85070976038431481cd060e0b5c19b40e1859e0e1c24080dd0fc6043428b80e0823f)))) (q (q (ReplayFast.packedGroup 6 0x56430b802f006a015620c862113be02e416680d6806b1134377400f801e185400780070022171c017857102b2002c048808f006a20ac3ea87bf0c2e11140918483074e1e4423882d5069a261402a862313be0af440e830503460214412845306ee28bc181819b066a01e4049812a806b02844628145000e0044017800b0c46161c01a40a1800e00442e3802f0ae2056400580910c46185c05087e306da0c144ef82e703460af4062831d10ed028600580a1055e0b440d18145018b001c00586230022171c0ac802f0ae21694270803512b225cc17a83350456040c2068b390efa10741a740a1828a001c0058623005e00445e78a14801f023c0508251082a1e0c062800f019902860508250819b002c06682cd057a035e18e8856819b001c0058623002200bc50a87a10c0224dc50940c58016004400380c5059a037a062c0070016188c0088617005e277c013805a8143001c00586230c2e004401780c513be02841b688c4818b004400386170b8e0564005808f059a0af402d88570c421e444c2805506390286003800b0c46004430b802f13be016c5f689508123188c31a8617161e12fc04b408f800e002c31180110c2e00bc04780910436113414689df059a0aaa048c00b0022001c0e48a3304e1023e08e80910c2a001c10d8011005e072451983a7088a22343c8898512a20156003800b0c46185c017801113be0774081400f8016001c0178bed00b60152005c00f0016004400385c702b2185c01785710142023c3e788bb0fe61134310879112da02b417383228033004400385c702b2006401740b98f2e1cb43c889850f1e24dc00880070b8e0564017857106f902b61d28236801f003c056828f049102b658280a1001e002c05688cd028a09244b5802f09c2001c00885a50b8e05642b883a7088a1e3c3c88797024e24dc4c2872d02a61e4c27985d10b9e11240c58357046a1cd2056c00b0142003c36b40a18142002a007c00b0022001c2e3800f15d61f3c45d84bf01720a72007c00b000e0904008802f011e227441a88cd028a003c12f408f8c1e002a00cc5a90891002e0058019040e001c120800b0032216443780ad10b61f0c0f2867706f6004400385c702b2185c0178571088208dc1a9878f0f220b744ac892d130a11a45c2838109e6029417781a30bfa044404784db095619440f6894e815b216c3e18011000e171c0ac8617005e15c4223838b07e21e3c3cc879712b21c7c3ad872d0a3e1dfc13a820b0baa173c40d822b0b460c7442b8ab7015a0d444018384815b201c1ff8653098a2df417a811b05de0cd200cc06d005e0044003861702be09042e381590ae2111c1c583f1105a1e3c3c887990f2e25644c2875b0e5a05b40208abd0efe082c1a8828907e21eec4038b470226156c5be83fe8017031400580c510be006440d80ad00b6254402ac0070c2e00bc00885c702b218843cb872d0f2226142b885a509c2049c2e880550b9d02b6062881b000e090442c885f10de216c00c80110b8e05640178571033a142442b824900b60bbc1d380b30f1e1e443cb893712b224b44c280ad0c662e141ab839b0da625440088007005e15c409389d50f26054c3d740c580da006600c82870f86216c43781e501730044117802f02ae001c2e381590c2e15c421e809f10c61e3c3cd87910f321e5c4ac86e5130a03843ad872d05362bbc2d984f9074611ac3bf827506b21b7c2d488bd100e06fc09081e88033006442f858f1199006600880070032037a056c011000e00bc271812880330044017857102be09142c780188123001c1208b2480ab13cc0b082350771012e311864f0b3e28a201ac02f0022145400385a50ae21d7c3bd87a1175e2e644e6401992a220d2008c171005e00642bd86350022001c02a80350cf2012c30b82db01220b444e681ef0f421e9c4ac89570c4202ec289825d0371012e00880350cf2012c1368181005e0064003809105a200d402a8011088a07bc29c80ba815319e40d1815b0c950246008803503ea012a039c67904ba078201ac0db000e01cc02a80350032185c017857b051a0a3c446859d0a5a01440a6824b03f100d600c802f0af6012c01a842280e7012c2118019000e0154311802f0af60044222807301221ec41a68810812301cc02a8007051e16742a58091141a06543f08139071a02b2048c01100aa0a3c2ce8073017202a404840b9851a125c24680d9116502a60088055051e1674039854b04c616dc51440918022006431a800700aa0a34147859d00e6100c30b84d9095628340ca82f50272290c4db83f480e70154017828f0b3a111400c857b13ca049a02ac007003200bc2bd8011009609b404886790c2e01543ea81570a5e01cc3f18051030101ce0088091069200bc02a87d502ae006400380910c6a004415682f880ab00440488679009609b40c080110096024424587db0fbe1eec0178019000e19e412e81e105a226843d38975138e1e844ac86170c4615ec20a83810fc6041c29c859f0516193425581a880a30d4c37d8236806b00bc28b80070c2e1054519888d0ec208da00cc1710022014405d804b12da004402580070482107c03b825d00322f9c0fc40198022001c120841f009619e412e81e100a202cc2228077091622144c088bb0f9e00bc2708517006a233400c8331005e0d4c28b84e10cf2) (q (ReplayFast.packedGroup 6 0x22ec41a824f134a07ac0e28171110a0e9c31780ad0f1e1e442af8a6f126e24b40fe8a1301a206cc17a8607054203cc14c40638b0e051202bc60f11990156283809d0306089c0834053838a221408a8a1280a3157c0ea8ae6808b02340228487000e00e430b802f0052002c028850704ae19e414080b5039a0abc29d81c30f4e255c3c18053088a0a24080899480a719e405a87d5070607dc4a04051890e001c3118617005e149c2b6863702461e84222836d0b0e25443ea4045801600e41248289132a00fc4374039800e00a45198b250052001c519809900520724003821b088a185c519800b005e121c147881f134a0ba418984ef0a0e25e444680390246100c2a5878f0abe17b40d589370635010e30b82fd0b5a0f32014c04300520a3c5b440438052067c5344029805212cc0148a68808319dc1724029800e0904014806d0c2a06b201fc54d0a1100a630a8007005200bc2b68623001600fc2ca8289038a1f6c15c826717a21e845378587032a002c0038331141a033c17a87771396059447d403f805e149c00386170ada188c005885900b6071409189df10ae11a415782bf034605bc17a83ad05ee017c0d281950222113c3f384d9012a0dba01ec2f502dd00a6014850701761f52014c0290c2a00c62ca86ae8053141c33c800b04a6001c0148623005e185c01880a908aa0e0c08381bb0abe0024176859f09560224299864d0a2e089c3d9849908a224ec02d82cf139900c60148507007e18543ec800b0c2a073c00386170cf2094c31182db0c421e4449d82130a0200c442b81fb07a2157c1bc80070c2e18843c789590cf2113c21b84ab093219442cf82f5007900fe01485070512002c33c802f0fc614b401883790a020abc10987db000e185c1298077089e10dc255803f0c420c9c17a8329075a0bc420487ea807f12ac00386170cf2188c3c7879112b224ec326865117a2167c17a855f007b0bfc267833c806314041298541141a07e40fb832a8053141c03b87f300ee008e30a8494803b001c00c85070c2e00bc005803d00621f54144881b007e209402083770e7e14fc15b82570cfa1d2413c801d0052008c1c982050bb62d72020c7bf104211e421e80070c46185c01784e10a2e2c3c31085670af21e3c0328259126e12bc0d085cd0a0a16b40c383ff0e3a09f201fc43d0a5a0d4c10a838a8063141c005803d04ae006423c843d000e188c30b802f007e00c429683530716129c0e18b0f0f220534157855f125a24ec1028b1513f60acc05280130afe0f8c36787d902c62fec09d80630ee500c60038019007a00fc23c843d0c46141c30b802f001600c442f87c71142115c25084ef06f22c3c31085670af2134c12c40318016095c2a580410a7211e421e80070c46185c01784e10a2e2c3c310855f0ace15e43c787910f3224dc496875b00622c5412c81a10b9a167c2d685ed100e0fac53c40418fb226944a0403f801611e421e80070c46185c01781b1051200fc06e829f0fc6145c4a8403f859e0ae409880750fb500f600c8479000e141c30b802f1466002c40f821b051221644d28313001626940038a33062100d62cf83cc8033141c00c839f11e900660038a330086006458888348033141c0038617001600bc4bc803d06f60e2c3c8892d006a00fc3e787f310de00645fd82b707c626942af895d018208140fe814900be01341a1403f800e185c017838b0f2224b41a9852d087a002c2a682eb06fe19d40aa84690c1e053421587d90166124407180c2807b002c4bc843d0a0e00d401e88cd10de152c1f1835d003a0da201ec0070c2e002c2a682eb06fe19d401e84690c1e159442f8799096e1d6c1f584c7023609da01ac53711390066017852d130a002c0b680be80230c3c007c33902dd002e00782870016105400c87b8801700bc00781570022001c2e381590c2e15c400c87e900a2002a00cc28f001d002e00380110b8e00bc2b88159001600fc0488617001e00d443187970e5a00643e6827302ae1e444c283bd15de05b43cd86db00e208bc3f4847107be1b44398818d00fd00fe046800e806b00d430a8035001e002c00885c702b2001c017857101220a3c3f48441007e001c00885c7005e15c40ac800b006a024402081a305ce014c15e8439001e01c43f187db06ee28bc181819903360cd43bb80790182011404d827916be0e42029c011001e08bc0178157000e002c31185c702b215c450a86e3143e2ccc59a828f0f5a0eec03e834709c613942d487bb0dca0fe402b81e70e621b740df403f805e0044003800f00e208bc0ab800b0c46171c0ac857105a21be43718a1f16662cd436c83bb00fa014c27285a907f21ccc34f86d3007d0106003800f051e086a01ac00f050e016a007c007001600442e381590c2e00bc2b8800f008200d411281230982089431087910f7e0d4c238848305aa1f5201ac0410c2a0104047800f000e002c31180110b8e056430b802f0ae200d420c862113be1e4405c82af06461c9201ac035001d0106128800f011e001c00586230022171c0ac8617005e0154042800f011e001c00586230022171c0ac802f0ae210e4223844d00b61f7c3dd815f17da19ec166831d032a1bc430284e3142a1f6c5f187a10f4e0294537897500820d341a88355085a056c13e82f5036d0216007808f000e002c31180110b8e) (ReplayFast.packedGroup 6 0xd0400683d9029607042f0805f05e5004e001828f00060a240058615000e188c00180010896185c01781fb002e206c0a084bf02d618843c787910f3225643ad801b0022215c55b8043003a004c0918579002a0ffc03d812d01060eb42638727135a1dcc3c1817312810056000800b000e12b41e184c305ea046c0b74013800e185c01780030002112c40d816b0c421e443c789590016004442b801d00862adc4c2879b0d32255c2e38319000a11b423e83ff07ba04b435186e70e1608f4009805900761e0c1ad86e91281004e01b80d5002a004c4cc401d805e138449d80070c46185c2b38b870b56047c14a83cc802307ec18180108037002c12780070c2e06542a086e117ae1dca00bc7bf01da1f0a001c01b000e007430d802f09c2002c0fd800500021fa43f986230052145c30a87d50fb2050425f80170b92009c310829f0f1e1e44236847d14de25645d1893b00862e1c1ed83a30dbe1a9400180a30379005e0fd87db0a42007c0438016803f093c0fd83b305da072c23a81fd02e61dda00ec01b001607ec0008007003a00a43ea824f028212fc48d81f9003e05943bb40298c2a09fa00ec0050fd1005e00b804f0216039c41b40178936123c41b4005800210540028017003a006200bc001087a001c30b8005082a28cc01785270c421e444968017006600a444e80358c1e0202019c8bb068a1e7a014c01d002e001c30b802f000210f429386210f2e1cb43cc871f0f2224b43c78937005200cc03587bf16aa25440d787c68053005c0038617005e000421e85270c421e5c39687990eb61e44496878f12b21054519809f005211ec09280b3148a25f407f8a271232181c1ac886b006a22f43278301042208241068ab90ba202ac2788142805300a430780070002020400b4035800e185c0178001087a149c310878f12b22adc566809f003a1e5c39684151466002c28c8ab907fd00a600581fb0b8e000400384bf02810076147801780361fcc002c005033e2abc002828f0002001c31184790c2e10f4002802f0a5e239c00e82bf059e002c00b8257055e048c2af87d90fb6085c181833501de1ddc0be805c803b00141478001000e185c0178005087a218c3c789590c4611e43cc875b10d61e444968b15127624dc29781230af2159c2cb841514661eec395810f029e15fc1e9825909d61b1439881a1003a01ec1d6807904fa27bc0cd401d87f604ba00bc001000e185c311802f0b2e05c2006c3ad00f2065c13e4005800e188c20a8001005e007430b8596800300a40008afb005200043f4802900020724005882b049e00e40d181fb067e19e40ac804111ea2a3c0038617051221941f18005001a030423488ad03e61c840914005801600a400081c503910006000888b0009000601c800b03f6068c0008303071100060148005050e002c01c81fb016a19e40b8802f051e09242b680070c46068c2978617146600043ef84690c6e032409187a10f660db42c3838906ee09ec17a80350a21001600380291466001459280050072002c0fd81a3002e02d433c850704a2001c311800b02de06c402d82f510b61f0c17b803f0c021e0a01fc02f0ada001c30b800b0882286c15a8790802f00e400581fb000a02d412486770929001601c80070c2e00bc0148a33001600fc40f821b088a001420f801709de1a4200bc9a50586096c13c4005800e00fc01c800b005228cc40f821b088a0b0c1368617005e149c1d3878f0f22261449d80450c4615b44ef838f024611c400b800505a5011600380291466026201fc00b00e2171c003803f001600e430781a30c2e00bc02287d507c626940e280c1001a1ddc0f9846906261f8a022c0390346002c3078007007e188c017856d0a4e171c161826d0c2e00a45198445074e048c4ef878f0f2211a42388483130a0c8c00b82d305220034412804505860e22022c02f0ada149c0038617088a048c23480390346002c1d68405034a114c26c400d80160b0c12789a502de0eb402f80490019005e017816d0016001c37e86ff0d960f6c2718abd09da168c3588017027d00fe00580390c1e068c1618007005e092441a824f00e60f8c4d2833502e202944ae83a70f1e1e4449b8959125a26140298b8f038e0eb40c7805700be0fdc0b38afc807300e4014804515f500e602280290eaa011401487e90052011401f88f50072025c33c8a8f11e6001c311882b0c2e00bc00581c510f60afc1e889df0f42018c16d403f8072002c0148045007e20aa022c0390016011403a8065090e001c3118635005e015429780390016011415b8617005215b431b81230f4210e41b680b50b0e01fc1848303065a01f4153876307560f541eb82f280ff0e2409b840080fb0c0c197800080eb08040b8406584920a3c02ac0390016011415b8065090e01d403e87d500aa002c12780070c460adc30b802f0ada18dc3d0895900960bd412383348097188c4b98543009501d60328487000e011430b800b005e01f43ea80750fc501f603280450072002c01782e900e101d64d2831280cb00e40058045056e001c017824900e20e9c3c7893712b2019402b80530cee02d2029c00b000e00bc029883480cb0924003802f001600e40228071074e1e4449680b3088a0d4c032842a80e308042834065805e14b412480b3088a00e40058045056e001c30b860f0f9e))) (q (q (ReplayFast.packedGroup 6 0x4c43786230346016c01881fb1036003e01e82f6801b00c4001885f0a46206c30c8507002e01dc4378623001e0054168805b11ce121c0064015806219e40d1807710de000c42f85230c32016c3108791127609dc02480e90abe0caa007c0311036141c03b80170006217c2918379003200d420d834d0b3e003c018886f0c46186402d87d90c4212643c884ab125a1c3443280b10641003e33c803908120eb407e40018026014c01880010b8e006c001879d15361e4449d800f002a10a442080eb13da2dfa00ac031001e0004001879d0036186402a801f002a0a243f984190fb50056185824f03f60cd41528338801f00c400080030f3a2a6c3cc875b00360c2c30c886f10be1f641f8872300aa215c20c824f03f60cd408d89b3001b001c4324001802600c400d80030f3a003400a800f004a1e0c29183c500620b2c25d86190902188414381090f3200742af821d0eb600042558bb4802b0084569801b06160052010c01b061621b400ac4bb00a6000c00b825d067a302419c400d802a000c3ce801b00420094569801b0eaa12ec02980190006005c0228039001a0104205402580621864001886f10be21b43ec8523097618843c8879912761d6c4f680c68043006c18580030f3a0084143810d0a0d008601881fb0c32000c42f886d0a4612ec00c82570c420cec3cc811b06721d6c27a85ef0a060fac5a2401d85121f5200dc013006200cc21e80210b8e2a6c25f87910f321e5c49d875b0e5a006c00e804f0789007601880330042171c25f843d15361e4449d87990eb61e5c396801b005200740a0401b887a006a010c0310066000c01280210f06148c1e2843d08f20b3414f40218066005620a8053000602bc00b825d008a00d400a80270356008416b804d00c20daa012c031006610f430d800310de217c3ec84790a46117c14f8791127600941688485051e215c02a881a804b00c4019843d0006217c3ec886f08f2148c14f82af082a265400ac003015e097400a401f80061e0a00ecb8b0851006e018800310de217c3ec83f10a3e1c8c2ba8176802b01140578017004900462ba82cd165d000e0098002801f02bc0294003802a002c00140098062121c28e86230c36111417b81f11536048c08c87910ac615cc49680b3088a034a001c02b016e014c00880030662007409e40038006002416782d1001d00260188011000600ac0038623007e0024229861b01962a0454187a100b62564144804b05ea1c9c3bb802f006e007c0238361049e019c0164009807e188c0158003007605c402884030cf2006c1688a810f42256400480310cf2186c26b84ab058220042f8403f800e000c24387548077114c015c02b002b1fcc2148015026500ae005802a802b004400a823a8057014c01880070006004430c875500560b3c5c9828900d2147401d402b8062186400887d90166003c16880690a3a0174436400f849e00ac02f40038016000a004c0090582010a001c429011a000c18c803f001e0b34031810500a600c430c81a30312188c02b85070a3a15d42d28b2f139a0fac3d087a712b2255c326862109561372031c289000e1fa2007c1a30632003c02cc007092620aa028c01b00a100fe01886190006068c18c885b0f86016c40d803f000e21940c4862300ae141c28e8575020607c417b8a9b024608d411681190602255c2388483050a0ffa02bc03100220e0c280867904ba008c130833c807f003c40d4003801610a4018803f087a016402b847900060b34029828900221f6c3148a83007702bc12e803b005e1dda001c031007e11e421e805900ae215c0eb86291506014c057800300b9017e017877280bb0974017803b0ee50166029800f83f600441278045035604f40c983ad001d015e029805586060b640da830f067209dc28584be807f002c019c0070ea900c6005803100a628340ca803f075a00cc5cb4053932a2bda012c0190049014633c840304ae00642f9404f8aea029a014c2af03f628d41e24025805200941024017802e02ba000ca6b000101262c48000808b05d4000404382ba0002020c367000100fe29e8000807705a40004039847e000201bcba1000100d61f7800080670d2c000402f93820002014c8390001009e1b180008007000c4b740238b02000200fc17b0001007627d80008037151400040198b1a000200bc547000100560bc80008027182c00040118a920002006c9350001002e3098000800f184400040058aea0b444e6400389d200060068005000e01bc14480f114d20004013826d000e185c001802f0c4612041678ae301ba145c0ac85390f050016002801110ca183c00280110392002c43282b702a200044b387e9000e185c001802f11ea12fc2408257051e20ac0a384ef00a2048a008c2ab0c1a00040058b690896000c003861700221204147861510360204436816b02460a7c310855f055e0afc3cc81cd0eb60c0c18e8a2f0e4605bc1b9830f07d614cc03c808b01790046002896d10dd000e0018595001a001400182ab0391003612080068007000c00288ab0c2a216c14487de8007000c147800d0022001c00180350001004631a800100160064283849d06fd00360018005001a008c47a400d8006001400981a7000a004c001800b03f600040038141097e0b7c00581fb02820044127800507c6269406088ad031e) (ReplayFast.packedGroup 3 0x18843c8893b0fde0f12007c0310346004c28e844f02b60f1401885a50c4615d41668011139a0fac3d084d912b22b02003c00f002600340048007078a000c00b86230029005e16d836d0fd1005601882cf1506121c39e400f8002004c00680090632068c00780591069003e0098007078a00c412781fb0346000c18c862305461fa416d800e801b141c0298001002e19e400180490a0200c41308023065500260008015001a00c4000801310de188c001837900b61f640f8800909561c34432401580620034001885f0a461f0c009886f002a016c01885750c46186408182f703e2048c11682350232116c1df84b0802b)) (q (ReplayFast.packedGroup 1 0x23400680090002000c003800f00da00c430c83790c4600143d087a712b2255c3c18289157e286c255870d0fd1003e0018013001e00c428e8619002e) (ReplayFast.packedGroup 0 0xb05c600042ca800b10b100060058001016e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459595 : (runProg 6 (evenMask 217) (s2459595,get4 s2459595 0) p2459595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h60 h64 h75 h91 h107 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2459595 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3966,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1126,Z2051,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z341 7),Z4060,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u28 Z1406 28),Z2345,Z3318⟩,⟨⟨Z685,Z4152,Z685,Z685⟩,(R Z1574 u27 27),Z2615,Z3604⟩,⟨Z910,Z1829,Z2780,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3985,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1171 71),Z2135,(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩,⟨⟨(R u1 Z396 1),Z4079,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1473,Z2376,Z3359⟩,⟨Z762,(R u28 Z1617 28),Z2654,Z3661⟩,⟨(R u28 Z981 28),(R u37 Z1880 37),Z2807,Z3873⟩⟩,⟨⟨⟨Z164,Z4004,Z164,Z164⟩,Z1207,(R u60 Z2237 60),(R u122 Z3195 122)⟩,⟨⟨Z483,Z4103,Z483,Z483⟩,Z1511,(R Z2456 u64 64),Z3458⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1666 1) 37),Z2680,Z3710⟩,⟨Z1050,(R u37 Z1912 37),Z2855,Z3901⟩⟩,⟨⟨⟨Z289,Z4023,Z289,Z289⟩,Z1228,(R u101 Z2304 101),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z620 u5 5),Z4124,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1533,(R u57 Z2490 57),Z3525⟩,⟨Z883,Z1751,Z2754,Z3776⟩,⟨Z1091,(R u37 (R u7 Z1974 7) 37),Z2896,(R Z3947 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3970,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1137 7),Z2057,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z361 71),Z4065,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u60 (R u28 Z1410 28) 60),Z2356,Z3324⟩,⟨⟨Z699,Z4157,Z699,Z699⟩,(R u91 Z1584 91),(R (R Z2641 u113 113) u123 123),Z3620⟩,⟨Z921,Z1843,Z2788,Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3989,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1177,(R Z2142 u58 58),(R u57 Z3112 57)⟩,⟨⟨Z444,Z4084,Z444,Z444⟩,(R Z1497 u125 125),Z2381,Z3385⟩,⟨Z773,Z1635,Z2659,Z3668⟩,⟨(R Z1017 u92 92),(R u101 Z1891 101),Z2815,Z3877⟩⟩,⟨⟨⟨Z186,Z4008,Z186,Z186⟩,Z1213,Z2241,Z3211⟩,⟨⟨(R (R Z488 u73 73) u76 76),Z4108,(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,Z1516,Z2463,Z3488⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1692 65) 101),Z2689,Z3733⟩,⟨Z1056,(R u101 Z1933 101),Z2862,Z3925⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4028,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1253 57),Z2329,Z3293⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z4130,(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,Z1539,Z2541,Z3550⟩,⟨Z894,Z1759,Z2760,Z3783⟩,⟨Z1099,(R u101 (R u71 Z2000 71) 101),Z2906,(R Z3951 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3975,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1146 7),(R u57 Z2074 57),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u71 Z365 71),Z4069,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1447,Z2365,Z3331⟩,⟨⟨Z704,Z4163,Z704,Z704⟩,(R u91 Z1592 91),(R (R Z2646 u113 113) u123 123),Z3644⟩,⟨Z947,Z1866,Z2794,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3994,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1196,(R u107 (R u75 Z2203 75) 107),(R u57 Z3123 57)⟩,⟨⟨Z452,Z4091,Z452,Z452⟩,Z1502,(R Z2404 u43 43),Z3394⟩,⟨Z798,Z1647,Z2663,Z3690⟩,⟨(R Z1022 u92 92),(R u101 Z1898 101),Z2834,Z3881⟩⟩,⟨⟨⟨Z261,Z4013,Z261,Z261⟩,Z1220,(R u107 Z2251 107),(R Z3234 u64 64)⟩,⟨⟨(R u28 Z560 28),Z4114,(R u28 Z560 28),(R u28 Z560 28)⟩,Z1520,Z2476,Z3500⟩,⟨Z869,Z1724,Z2700,Z3756⟩,⟨(R Z1072 u69 69),(R u101 Z1937 101),(R Z2881 u64 64),Z3937⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4033,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u28 Z1302 28),Z2335,Z3300⟩,⟨⟨Z653,Z4135,Z653,Z653⟩,Z1543,Z2560,Z3568⟩,⟨Z901,Z1765,Z2766,Z3801⟩,⟨Z1111,Z2028,Z2910,(R Z3956 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z61,Z3980,Z61,Z61⟩,(R u71 Z1163 71),Z2122,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u71 Z369 71),Z4074,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1469,Z2371,Z3339⟩,⟨(R u7 Z725 7),Z1606,Z2650,Z3652⟩,⟨(R u91 Z958 91),Z1870,Z2800,Z3863⟩⟩,⟨⟨⟨Z156,Z3999,Z156,Z156⟩,Z1201,Z2223,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z457,Z4096,Z457,Z457⟩,Z1507,(R u107 Z2414 107),Z3439⟩,⟨(R (R Z806 u76 76) u79 79),(R Z1655 u92 92),Z2674,Z3696⟩,⟨Z1032,(R u37 Z1906 37),Z2841,Z3885⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4019,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1224,Z2276,Z3246⟩,⟨⟨Z602,Z4120,Z602,Z602⟩,Z1529,Z2483,Z3509⟩,⟨Z879,Z1732,(R u101 Z2736 101),Z3760⟩,⟨Z1078,Z1958,Z2887,(R Z3942 u76 76)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4055,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R (R Z1335 u89 89) u92 92),Z2341,Z3310⟩,⟨⟨Z677,Z4147,Z677,Z677⟩,Z1562,(R Z2567 u58 58),Z3591⟩,⟨Z905,(R Z1814 u67 67),Z2770,Z3823⟩,⟨Z1122,Z2033,(R u57 Z2921 57),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3967,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1127,Z2054,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z343 7),Z4061,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u60 (R u28 Z1407 28) 60),Z2346,Z3319⟩,⟨⟨Z689,Z4153,Z689,Z689⟩,(R u91 Z1580 91),Z2616,Z3610⟩,⟨Z914,Z1830,Z2781,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3986,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1172 71),(R Z2138 u58 58),(R u57 Z3106 57)⟩,⟨⟨(R u1 Z405 1),Z4080,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1487,Z2377,Z3372⟩,⟨Z765,(R u28 Z1618 28),(R u60 Z2655 60),Z3663⟩,⟨Z993,(R u37 (R Z1888 u5 5) 37),Z2808,Z3874⟩⟩,⟨⟨⟨Z179,Z4005,Z179,Z179⟩,Z1209,Z2238,(R u122 Z3201 122)⟩,⟨⟨Z484,Z4104,Z484,Z484⟩,Z1513,(R Z2458 u64 64),Z3469⟩,⟨Z833,(R u37 (R u1 Z1672 1) 37),Z2683,Z3712⟩,⟨Z1051,(R u37 Z1913 37),Z2857,Z3903⟩⟩,⟨⟨⟨Z290,Z4024,Z290,Z290⟩,Z1231,(R u101 Z2311 101),(R Z3262 u123 123)⟩,⟨⟨(R Z621 u5 5),Z4125,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1534,(R u57 Z2493 57),Z3531⟩,⟨Z885,Z1753,Z2755,Z3778⟩,⟨Z1094,(R u101 (R u71 Z1988 71) 101),Z2899,(R Z3948 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3971,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1139 7),Z2059,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u71 Z362 71),Z4066,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u60 (R u28 Z1412 28) 60),Z2358,Z3325⟩,⟨⟨Z701,Z4158,Z701,Z701⟩,(R u91 Z1586 91),(R (R Z2642 u113 113) u123 123),Z3632⟩,⟨(R Z938 u27 27),Z1844,Z2790,Z3837⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3990,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R Z2143 u58 58),(R u57 Z3116 57)⟩,⟨⟨Z447,Z4085,Z447,Z447⟩,(R (R Z1498 u89 89) u125 125),Z2382,Z3386⟩,⟨Z774,Z1636,Z2660,Z3670⟩,⟨(R Z1018 u92 92),(R u101 Z1892 101),Z2817,Z3878⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4010,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,Z1215,(R u60 Z2242 60),Z3231⟩,⟨⟨(R (R Z489 u73 73) u76 76),Z4110,(R (R Z489 u73 73) u76 76),(R (R Z489 u73 73) u76 76)⟩,Z1517,Z2464,Z3491⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 (R u65 Z1698 65) 101),Z2692,Z3752⟩,⟨Z1058,(R u101 Z1934 101),Z2865,Z3927⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4029,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u57 Z1254 57),Z2330,Z3294⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z4131,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,Z1540,Z2547,Z3551⟩,⟨Z895,Z1760,Z2762,Z3784⟩,⟨Z1102,Z2011,Z2907,(R Z3953 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3976,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1148 7),(R Z2086 u43 43),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u71 Z366 71),Z4070,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1448,Z2368,Z3333⟩,⟨⟨(R u7 Z713 7),Z4164,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1594,Z2647,Z3645⟩,⟨(R u91 Z948 91),Z1867,Z2795,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3995,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1197,(R u107 (R u75 Z2205 75) 107),(R u57 Z3124 57)⟩,⟨⟨Z453,Z4092,Z453,Z453⟩,Z1504,(R Z2408 u43 43),Z3433⟩,⟨Z799,Z1648,(R u60 Z2664 60),Z3691⟩,⟨Z1023,(R u101 Z1901 101),Z2836,Z3882⟩⟩,⟨⟨⟨Z264,Z4015,Z264,Z264⟩,Z1221,(R u107 Z2254 107),(R Z3235 u64 64)⟩,⟨⟨(R u28 Z563 28),Z4115,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1521,Z2477,Z3501⟩,⟨Z871,Z1726,(R u37 Z2716 37),Z3757⟩,⟨(R Z1073 u69 69),(R u101 Z1938 101),(R Z2884 u64 64),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4050,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1305,Z2336,Z3304⟩,⟨⟨Z662,Z4136,Z662,Z662⟩,Z1551,(R Z2562 u58 58),Z3569⟩,⟨Z902,(R Z1787 u43 43),Z2767,Z3803⟩,⟨Z1112,Z2029,Z2911,(R Z3958 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3981,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1165 71),Z2126,(R u57 Z3010 57)⟩,⟨⟨(R u71 Z370 71),Z4075,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1470,Z2373,Z3351⟩,⟨Z758,(R u28 Z1607 28),Z2651,Z3653⟩,⟨(R u91 Z961 91),(R u37 Z1873 37),Z2803,Z3864⟩⟩,⟨⟨⟨Z159,Z4001,Z159,Z159⟩,Z1203,Z2234,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z458,Z4099,Z458,Z458⟩,Z1508,(R u107 Z2420 107),Z3443⟩,⟨Z811,Z1656,Z2676,Z3701⟩,⟨(R Z1044 u5 5),(R u37 Z1909 37),Z2845,(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z284,Z4020,Z284,Z284⟩,Z1225,(R u37 Z2278 37),Z3257⟩,⟨⟨Z605,Z4121,Z605,Z605⟩,Z1530,Z2485,Z3515⟩,⟨Z880,Z1734,(R u101 Z2742 101),Z3762⟩,⟨Z1083,(R u37 (R u7 Z1962 7) 37),Z2888,(R Z3944 u76 76)⟩⟩,⟨⟨⟨Z334,Z4056,Z334,Z334⟩,(R u91 (R u75 Z1384 75) 91),Z2342,(R Z3311 u124 124)⟩,⟨⟨Z678,Z4148,Z678,Z678⟩,Z1563,(R u122 Z2587 122),Z3596⟩,⟨Z906,Z1818,Z2771,Z3826⟩,⟨Z1123,Z2034,(R u57 Z2922 57),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3968,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1128,Z2055,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z344 7),Z4063,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u28 Z1408 28),Z2347,Z3321⟩,⟨⟨Z694,Z4154,Z694,Z694⟩,Z1581,Z2618,Z3613⟩,⟨Z915,Z1839,Z2783,Z3831⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3987,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1174 71),(R Z2140 u58 58),(R u57 Z3110 57)⟩,⟨⟨Z440,Z4082,Z440,Z440⟩,(R (R Z1495 u89 89) u125 125),Z2378,Z3382⟩,⟨Z771,(R Z1630 u64 64),(R u60 Z2656 60),Z3665⟩,⟨Z1000,(R u101 Z1889 101),Z2811,Z3875⟩⟩,⟨⟨⟨Z180,Z4006,Z180,Z180⟩,Z1210,(R u60 Z2239 60),(R u122 Z3203 122)⟩,⟨⟨Z485,Z4105,Z485,Z485⟩,Z1514,(R Z2460 u64 64),Z3475⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1677 1) 37),Z2685,Z3713⟩,⟨Z1053,Z1931,Z2858,Z3909⟩⟩,⟨⟨⟨Z293,Z4025,Z293,Z293⟩,Z1232,(R u101 Z2317 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z625 u5 5),Z4128,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1537,(R u57 Z2497 57),Z3534⟩,⟨Z891,Z1754,Z2757,Z3780⟩,⟨Z1095,(R u101 (R u71 Z1997 71) 101),Z2901,(R Z3949 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z3973,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u7 Z1143 7),Z2060,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u71 Z363 71),Z4067,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u60 (R u28 Z1413 28) 60),Z2359,Z3327⟩,⟨⟨Z702,Z4160,Z702,Z702⟩,Z1588,(R (R Z2644 u113 113) u123 123),Z3633⟩,⟨(R Z943 u27 27),Z1853,Z2792,Z3854⟩⟩,⟨⟨⟨Z87,Z3992,Z87,Z87⟩,Z1186,(R Z2165 u105 105),(R u57 Z3117 57)⟩,⟨⟨Z450,Z4086,Z450,Z450⟩,(R (R Z1499 u89 89) u125 125),Z2385,Z3388⟩,⟨Z776,Z1641,(R u60 Z2661 60),Z3675⟩,⟨(R Z1020 u92 92),(R u101 Z1895 101),Z2824,Z3879⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4011,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1217,(R u60 Z2243 60),(R Z3232 u64 64)⟩,⟨⟨(R (R Z490 u73 73) u76 76),Z4112,(R (R Z490 u73 73) u76 76),(R (R Z490 u73 73) u76 76)⟩,Z1518,Z2465,Z3495⟩,⟨Z864,Z1712,(R Z2694 u124 124),Z3753⟩,⟨Z1064,(R u101 Z1935 101),Z2869,Z3929⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4030,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1288,Z2332,Z3298⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z4133,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,Z1541,Z2551,Z3564⟩,⟨Z897,Z1762,Z2764,Z3786⟩,⟨Z1106,Z2022,Z2908,(R Z3954 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3978,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1149 7),Z2117,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u71 Z367 71),Z4072,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1449,Z2369,Z3337⟩,⟨⟨(R u7 Z714 7),Z4167,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u91 Z1597 91),Z2648,Z3649⟩,⟨(R u91 Z952 91),Z1868,Z2798,Z3861⟩⟩,⟨⟨⟨Z141,Z3997,Z141,Z141⟩,Z1198,(R u107 (R u75 Z2214 75) 107),Z3158⟩,⟨⟨Z455,Z4093,Z455,Z455⟩,Z1505,(R u107 Z2409 107),Z3436⟩,⟨Z800,(R Z1653 u92 92),(R u60 Z2665 60),Z3692⟩,⟨Z1025,(R u101 (R Z1904 u69 69) 101),Z2837,Z3883⟩⟩,⟨⟨⟨Z267,Z4016,Z267,Z267⟩,Z1222,Z2260,(R Z3236 u64 64)⟩,⟨⟨(R Z568 u11 11),Z4118,(R Z568 u11 11),(R Z568 u11 11)⟩,Z1527,Z2480,Z3505⟩,⟨Z873,Z1728,Z2722,Z3758⟩,⟨(R Z1075 u69 69),(R u101 Z1939 101),(R Z2885 u64 64),(R Z3940 u76 76)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4052,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1313 u58 58),Z2339,Z3305⟩,⟨⟨Z673,Z4138,Z673,Z673⟩,Z1553,(R Z2563 u58 58),Z3570⟩,⟨Z903,(R Z1791 u43 43),Z2768,Z3805⟩,⟨Z1114,Z2030,(R u57 Z2919 57),(R Z3959 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3983,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1167 71),Z2128,(R u60 (R u28 Z3062 28) 60)⟩,⟨⟨Z386,Z4077,Z386,Z386⟩,Z1471,Z2374,Z3352⟩,⟨Z759,(R u28 Z1611 28),(R u60 Z2652 60),Z3656⟩,⟨(R Z966 u67 67),(R u37 Z1875 37),Z2804,Z3866⟩⟩,⟨⟨⟨Z162,Z4002,Z162,Z162⟩,Z1204,(R u60 Z2235 60),(R Z3183 u58 58)⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,Z1509,(R Z2432 u79 79),Z3445⟩,⟨(R u1 Z814 1),(R Z1657 u92 92),Z2677,Z3703⟩,⟨(R Z1046 u5 5),(R u37 Z1910 37),Z2850,Z3897⟩⟩,⟨⟨⟨Z285,Z4021,Z285,Z285⟩,Z1226,(R u37 Z2294 37),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z609,Z4122,Z609,Z609⟩,Z1531,Z2486,Z3519⟩,⟨Z881,Z1735,(R (R Z2748 u113 113) u125 125),Z3763⟩,⟨Z1087,(R u37 (R u7 Z1971 7) 37),Z2889,(R Z3945 u76 76)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4058,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R (R u91 (R Z1389 u89 89) 91) u92 92) u123 123),Z2343,(R Z3313 u124 124)⟩,⟨⟨Z680,Z4149,Z680,Z680⟩,Z1568,(R Z2590 u113 113),Z3601⟩,⟨Z907,Z1819,Z2772,Z3827⟩,⟨Z1124,Z2048,(R u57 Z2923 57),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3969,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1135 7),Z2056,(R u57 Z2928 57)⟩,⟨⟨Z360,Z4064,Z360,Z360⟩,(R u60 (R u28 Z1409 28) 60),Z2348,Z3322⟩,⟨⟨Z698,Z4156,Z698,Z698⟩,Z1583,Z2627,Z3619⟩,⟨Z917,Z1842,Z2786,Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3988,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1175 71),(R Z2141 u58 58),(R u57 Z3111 57)⟩,⟨⟨Z441,Z4083,Z441,Z441⟩,(R (R Z1496 u89 89) u125 125),Z2380,Z3384⟩,⟨Z772,Z1634,(R u60 Z2658 60),Z3666⟩,⟨Z1008,(R u101 Z1890 101),Z2813,Z3876⟩⟩,⟨⟨⟨Z183,Z4007,Z183,Z183⟩,Z1212,(R u60 Z2240 60),(R Z3208 u125 125)⟩,⟨⟨Z486,Z4107,Z486,Z486⟩,Z1515,(R Z2461 u64 64),Z3477⟩,⟨(R u65 Z843 65),(R u37 (R u1 Z1678 1) 37),Z2686,Z3715⟩,⟨Z1054,(R u101 Z1932 101),Z2859,Z3915⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4027,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u57 Z1242 57),(R (R Z2325 u105 105) u125 125),Z3292⟩,⟨⟨Z635,Z4129,Z635,Z635⟩,Z1538,(R u57 Z2499 57),Z3545⟩,⟨Z892,Z1755,Z2758,Z3782⟩,⟨Z1098,(R u101 (R u71 Z1999 71) 101),Z2904,(R Z3950 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3974,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1145 7),(R u57 Z2070 57),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u71 Z364 71),Z4068,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u60 (R u28 Z1414 28) 60),Z2362,Z3328⟩,⟨⟨Z703,Z4161,Z703,Z703⟩,(R u91 Z1590 91),(R Z2645 u123 123),Z3635⟩,⟨(R u91 Z945 91),Z1865,Z2793,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3993,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1195,(R u107 Z2201 107),(R u57 Z3118 57)⟩,⟨⟨Z451,Z4090,Z451,Z451⟩,Z1500,Z2392,Z3390⟩,⟨Z779,Z1642,(R u60 Z2662 60),Z3689⟩,⟨(R Z1021 u92 92),(R u101 Z1896 101),Z2833,Z3880⟩⟩,⟨⟨⟨Z247,Z4012,Z247,Z247⟩,Z1219,(R u107 Z2250 107),(R Z3233 u64 64)⟩,⟨⟨(R u28 Z558 28),Z4113,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1519,Z2470,Z3496⟩,⟨Z868,Z1723,(R Z2697 u124 124),Z3754⟩,⟨Z1067,(R u101 Z1936 101),(R Z2880 u64 64),Z3935⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4032,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u28 Z1300 28),Z2333,Z3299⟩,⟨⟨Z652,Z4134,Z652,Z652⟩,Z1542,Z2557,Z3566⟩,⟨Z899,Z1763,Z2765,Z3789⟩,⟨Z1109,Z2025,Z2909,(R Z3955 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3979,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1161 71),Z2119,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u71 Z368 71),Z4073,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1468,Z2370,Z3338⟩,⟨(R u7 Z720 7),(R Z1603 u79 79),(R u60 Z2649 60),Z3651⟩,⟨(R u91 Z954 91),Z1869,Z2799,Z3862⟩⟩,⟨⟨⟨Z152,Z3998,Z152,Z152⟩,Z1200,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z456,Z4094,Z456,Z456⟩,Z1506,Z2411,Z3437⟩,⟨Z804,(R Z1654 u92 92),(R u60 Z2667 60),Z3694⟩,⟨Z1028,Z1905,Z2839,Z3884⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4018,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1223,(R (R Z2275 u76 76) u124 124),Z3237⟩,⟨⟨Z599,Z4119,Z599,Z599⟩,Z1528,Z2482,Z3506⟩,⟨Z877,Z1729,(R u101 Z2729 101),Z3759⟩,⟨Z1076,(R u101 Z1940 101),Z2886,(R Z3941 u76 76)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4053,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u122 Z1333 122),Z2340,Z3306⟩,⟨⟨Z675,Z4139,Z675,Z675⟩,Z1557,(R Z2565 u58 58),Z3589⟩,⟨Z904,(R u107 Z1799 107),Z2769,Z3806⟩,⟨Z1120,Z2031,(R u57 Z2920 57),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3984,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1169 71),Z2132,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨(R u1 Z392 1),Z4078,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1472,Z2375,Z3353⟩,⟨Z761,(R u28 Z1612 28),Z2653,Z3658⟩,⟨Z970,(R u37 Z1879 37),Z2806,Z3868⟩⟩,⟨⟨⟨Z163,Z4003,Z163,Z163⟩,Z1205,Z2236,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z460,Z4102,Z460,Z460⟩,Z1510,Z2435,Z3446⟩,⟨(R u1 Z817 1),(R Z1658 u92 92),Z2679,Z3708⟩,⟨(R Z1049 u5 5),(R u37 Z1911 37),Z2853,Z3899⟩⟩,⟨⟨⟨Z287,Z4022,Z287,Z287⟩,Z1227,Z2299,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z611,Z4123,Z611,Z611⟩,Z1532,Z2487,Z3524⟩,⟨Z882,Z1749,Z2753,Z3775⟩,⟨Z1089,(R u37 (R u7 Z1973 7) 37),Z2892,(R Z3946 u76 76)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4059,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u28 Z1405 28),Z2344,Z3317⟩,⟨⟨Z683,Z4151,Z683,Z683⟩,Z1569,Z2594,Z3602⟩,⟨Z908,Z1822,Z2773,Z3828⟩,⟨Z1125,Z2049,(R u57 Z2924 57),Z3965⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459595 ok2459595)
