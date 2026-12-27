import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2331741 : Store4 := (node (node (node (node (node (lf 286739) (lf 8486322024707362447494) (lf 123709890928797) (lf 3342687)) (node (lf 1302663) (lf 11437512784544503578662) (lf 8121032807) (lf 14228185172)) (node (lf 118208171548823) (lf 55531042054213) (lf 2072825) (lf 102266124582956)) (node (lf 2214846493) (lf 1695943) (lf 3522835) (lf 13893173320))) (node (node (lf 11074084997) (lf 102816082649251) (lf 6376054815) (lf 3375473)) (node (lf 11879587985) (lf 136901614297257) (lf 128108474212521) (lf 102264782405656)) (node (lf 101715631349911) (lf 56630687899719) (lf 974935) (lf 109963242962996)) (node (lf 1335331) (lf 5704818709) (lf 3326247) (lf 16644694136))) (node (node (lf 1630343) (lf 12819243183) (lf 9445746397716005126304) (lf 3187075)) (node (lf 46730922074117) (lf 483357) (lf 8389501005) (lf 100066027552796)) (node (lf 981871590655615122) (lf 745549) (lf 1711436586065690716) (lf 123157516910646)) (node (lf 95119098552483) (lf 6510272585) (lf 3195197) (lf 136354475212896))) (node (node (lf 6198790635083801870468) (lf 97318457376912) (lf 1892455) (lf 10469212167)) (node (lf 99516339626117) (lf 4228341807) (lf 131407076245678) (lf 100066832859176)) (node (lf 2214846487) (lf 7315529805) (lf 3260675) (lf 138550948364346)) (node (lf 56628003282983) (lf 14967070875) (lf 3162443) (lf 56628003282983)))) (node (node (node (lf 1335429) (lf 10920940892388331913224) (lf 139103053717709) (lf 3424613)) (node (lf 1695919) (lf 105015777091751) (lf 7047258185) (lf 15301640199)) (node (lf 118209782210711) (lf 97926681079912863791333380) (lf 2072805) (lf 13892943916)) (node (lf 6509830173) (lf 6510223437) (lf 3522841) (lf 126457259802696))) (node (node (lf 11074183301) (lf 95119232770189) (lf 1004422578034032798) (lf 3482023)) (node (lf 1204243) (lf 136901614182553) (lf 1117020815994978472) (lf 10201194520)) (node (lf 720660063086346376) (lf 8486430125394151096454) (lf 2039929) (lf 117659824472116)) (node (lf 93469629776035) (lf 6376054855) (lf 3457321) (lf 123159530176596))) (node (node (lf 40134926016521) (lf 16040452267) (lf 7181475939) (lf 3416479)) (node (lf 83418980732527781374738436) (lf 434205) (lf 139104127639725) (lf 109961632350236)) (node (lf 2214830101) (lf 1679555) (lf 1720442135784570942) (lf 138550679928886)) (node (lf 125905692565667) (lf 6510256201) (lf 3375425) (lf 138553766936676))) (node (node (lf 112710479093893) (lf 3959873587) (lf 108203214782563847118569510) (lf 11543830572)) (node (lf 7822230220957683957892) (lf 105015575691422) (lf 1657385142991847472) (lf 109962437656616)) (node (lf 6375596055) (lf 14832738501) (lf 3416479) (lf 14227767363)) (node (lf 88859811120685952352403462) (lf 68725718605909) (lf 3342667) (lf 88859811120685952352403462)))) (node (node (node (lf 1335443) (lf 8560118005452542083208) (lf 9298167940976811344076) (lf 3424615)) (node (lf 3288473609) (lf 104465954168998) (lf 8121032745) (lf 16644104312)) (node (lf 1253401) (lf 125907571875973) (lf 1876149) (lf 125355869110316)) (node (lf 88521357631641) (lf 123709085556881) (lf 3211553) (lf 14228774996))) (node (node (lf 1105927) (lf 130303739076749) (lf 6510338081) (lf 3252619)) (node (lf 10403094675) (lf 1531963) (lf 16040943787) (lf 123155503644696)) (node (lf 828750302635262088) (lf 5436416009) (lf 1024123) (lf 136351522422836)) (node (lf 55528894275619) (lf 122060220711062) (lf 3391797) (lf 138552693194836))) (node (node (lf 92918464454789) (lf 1450033) (lf 59930162520133) (lf 3359103)) (node (lf 99516339626131) (lf 1024029) (lf 1957999) (lf 117658213859356)) (node (lf 121506572230797) (lf 1925327) (lf 17249042680) (lf 12482895930)) (node (lf 125905424130181) (lf 5704851481) (lf 3522881) (lf 125905424130181))) (node (node (lf 385041) (lf 1482805) (lf 127558852591782) (lf 12214919222)) (node (lf 47832447000599) (lf 175926021586976) (lf 974899) (lf 117659019165736)) (node (lf 12819112095) (lf 14832738445) (lf 3211529) (lf 15033983072)) (node (lf 127005338443943) (lf 51132995575837) (lf 3260753) (lf 127005338443943)))) (node (node (node (lf 1089541) (lf 96218878664867) (lf 6510338135) (lf 3178861)) (node (lf 10805715085) (lf 101717107974313) (lf 136904835915977) (lf 92369177608216)) (node (lf 2214797321) (lf 8412634141899923931268) (lf 8121147495) (lf 100067638165556)) (node (lf 123705863938201) (lf 5704933395) (lf 3309861) (lf 15301640271))) (node (node (lf 581639) (lf 1062944631225090188) (lf 141302345490641) (lf 3449251)) (node (lf 29138736029715) (lf 104466155389082) (lf 68726792478821) (lf 138548666662936)) (node (lf 102814874558611) (lf 936859236700815496) (lf 1007707) (lf 109963377180726)) (node (lf 55528088969221) (lf 6510272597) (lf 3408183) (lf 136353804124246))) (node (node (lf 92919001391241) (lf 401449) (lf 13134568226422340206660) (lf 3473791)) (node (lf 117108525703317) (lf 516151) (lf 909359) (lf 136349911810076)) (node (lf 990879889489084564) (lf 1053962173398220994) (lf 3187075) (lf 123157785346106)) (node (lf 1368103) (lf 8120770585) (lf 3227975) (lf 1368103))) (node (node (lf 1187975) (lf 1387137825643986964) (lf 7047274597) (lf 13422878792)) (node (lf 87421443301523) (lf 811075) (lf 811091) (lf 136350717116456)) (node (lf 12819095703) (lf 647239) (lf 3244303) (lf 16643981379)) (node (lf 127005875298467) (lf 139103053766869) (lf 3424597) (lf 127005875298467))))) (node (node (node (node (lf 9518817198302440767492) (lf 1384489) (lf 139103322218701) (lf 3514795)) (node (lf 1433735) (lf 11437512784544503578646) (lf 7047274537) (lf 14362402902)) (node (lf 118209782161559) (lf 55531042086981) (lf 2040037) (lf 11543273516)) (node (lf 2214846489) (lf 1827023) (lf 3178773) (lf 116561655005256))) (node (node (lf 13221568645) (lf 129205167055019) (lf 105784551419033653416149022) (lf 3408241)) (node (lf 14027071633) (lf 136901614297241) (lf 136904835670185) (lf 10201096216)) (node (lf 101715094462601) (lf 98530627489893313900199942) (lf 974903) (lf 12080242740)) (node (lf 2617548835) (lf 12544200348022960848916) (lf 3375401) (lf 16912449615))) (node (node (lf 1122313) (lf 16040468655) (lf 1153045214564843680) (lf 3219847)) (node (lf 46732801155093) (lf 1024059) (lf 68726792429645) (lf 102265050841116)) (node (lf 981886983952621714) (lf 745539) (lf 140754468831452) (lf 125356540198966)) (node (lf 99517145063587) (lf 8120967255) (lf 3277117) (lf 138553498501216))) (node (node (lf 7379454313395251101828) (lf 3691421747) (lf 108203214782563847118798918) (lf 10470088732)) (node (lf 117108525670533) (lf 105015911309487) (lf 7449976881) (lf 102265856147496)) (node (lf 4228128799) (lf 14027432133) (lf 3293443) (lf 13423370312)) (node (lf 56628540153895) (lf 122060556427418) (lf 3195211) (lf 56628540153895)))) (node (node (node (lf 1597573) (lf 101716168335497) (lf 121510330736797) (lf 3457381)) (node (lf 927837191354318982) (lf 105015777091735) (lf 7047258153) (lf 15301927012)) (node (lf 6715326495144419672198) (lf 112713432342661) (lf 2072789) (lf 116559775957036)) (node (lf 2214797329) (lf 6510223377) (lf 3195163) (lf 136352864600136))) (node (node (lf 13221666949) (lf 130303739125925) (lf 1843297) (lf 3539313)) (node (lf 1543675923) (lf 1116994424628740264) (lf 1925227) (lf 13892780056)) (node (lf 828750302635278484) (lf 8486466157489704943750) (lf 206716307161192) (lf 123157382692916)) (node (lf 1351717) (lf 52232641372183) (lf 3522857) (lf 125358553464916))) (node (node (lf 40134926082057) (lf 12819226791) (lf 6778806307) (lf 3441021)) (node (lf 86321931657363) (lf 1024053) (lf 130307497500845) (lf 10469629980)) (node (lf 6241394717) (lf 1794253) (lf 1720442135784439870) (lf 12482797626)) (node (lf 99517413531813) (lf 8120967253) (lf 3408193) (lf 136354877866086))) (node (node (lf 112711552835717) (lf 3691405347) (lf 128108608413863) (lf 12080021511)) (node (lf 1237015) (lf 516145) (lf 1657384043480219696) (lf 11274936360)) (node (lf 86441664369572614550798358) (lf 15906480325) (lf 3449251) (lf 14228676692)) (node (lf 100616656707747) (lf 68725987057749) (lf 3178833) (lf 100616656707747)))) (node (node (node (lf 1597587) (lf 8560118009301034123400) (lf 9298154428528259072156) (lf 3457383)) (node (lf 5435957257) (lf 104465954168982) (lf 7047028777) (lf 16912449543)) (node (lf 18143619768329) (lf 117111747289221) (lf 1745077) (lf 126455380754476)) (node (lf 123705863954589) (lf 123709085524113) (lf 3244321) (lf 14362992726))) (node (node (lf 73735) (lf 792728653582860428) (lf 53332689952801) (lf 3375481)) (node (lf 10403111059) (lf 105015911211163) (lf 130857723322538) (lf 125354526933016)) (node (lf 10404369013426501156891) (lf 99135754491495030974873608) (lf 8389615723) (lf 138550545711156)) (node (lf 55528357437477) (lf 14899929238) (lf 3473717) (lf 123159664394326))) (node (node (lf 110510650499205) (lf 401455) (lf 59930162520101) (lf 3383707)) (node (lf 117108525670547) (lf 11658900732827557789724) (lf 7449960551) (lf 123155772080156)) (node (lf 121506572181645) (lf 1794243) (lf 17249042656) (lf 13893058618)) (node (lf 99517413499013) (lf 8120868889) (lf 3547567) (lf 99517413499013))) (node (node (lf 253959) (lf 3557187621) (lf 1071984270166769830) (lf 12482723847)) (node (lf 47832446984211) (lf 565315) (lf 1007715) (lf 123156577386536)) (node (lf 10671579287) (lf 8707854109071898083468) (lf 3227913) (lf 15301640259)) (node (lf 127005875314855) (lf 105181121531399715726917660) (lf 3342673) (lf 127005875314855)))) (node (node (node (lf 2483101701) (lf 102816082665643) (lf 6510338079) (lf 3195245)) (node (lf 10805715081) (lf 101717107974297) (lf 136904835915945) (lf 94568200896536)) (node (lf 10330320810210796666888) (lf 8412670170696942895236) (lf 8121147479) (lf 102266661453876)) (node (lf 123705863938193) (lf 1744981) (lf 3211559) (lf 15302516836))) (node (node (lf 1122439) (lf 1062946280693858444) (lf 141302345375905) (lf 3473785)) (node (lf 46730922074131) (lf 12550750362) (lf 8389501029) (lf 92369446043676)) (node (lf 120409073885339) (lf 1044945627757707400) (lf 1007675) (lf 13893025846)) (node (lf 55528894341157) (lf 5839167561) (lf 3424567) (lf 138552827412566))) (node (node (lf 110511187435657) (lf 401425) (lf 13134568226422340206628) (lf 3539327)) (node (lf 99516071190661) (lf 516143) (lf 7449960551) (lf 138548935098396)) (node (lf 990879889489084556) (lf 1679437) (lf 3195139) (lf 125356808634426)) (node (lf 25841275035683) (lf 1794139) (lf 3293511) (lf 25841275035683))) (node (node (lf 1302673) (lf 101167217803412) (lf 66527500755045) (lf 1695751)) (node (lf 100615582834835) (lf 1614019) (lf 811059) (lf 138549740404776)) (node (lf 14966579351) (lf 778319) (lf 3260687) (lf 16644595832)) (node (lf 127005875364007) (lf 121510733455517) (lf 3178845) (lf 127005875364007))))) (node (node (node (node (lf 1106053) (lf 10920940892388331929636) (lf 123709890863261) (lf 3375461)) (node (lf 1433759) (lf 11437512780695877238806) (lf 66527500754985) (lf 15033171975)) (node (lf 100615985488019) (lf 55531042021381) (lf 2040021) (lf 13087637548)) (node (lf 6509830175) (lf 1958095) (lf 3211543) (lf 117661166649416))) (node (node (lf 10000375941) (lf 1417261) (lf 123710025162911) (lf 3441009)) (node (lf 14027202705) (lf 101716973658265) (lf 1117020816129425576) (lf 13087473688)) (node (lf 88520954912905) (lf 127008023060679) (lf 7986798647) (lf 13893009460)) (node (lf 11208532131) (lf 120960574849172) (lf 3408169) (lf 16913129596))) (node (node (lf 22541666164741) (lf 11745452199) (lf 1153045214430625952) (lf 3375485)) (node (lf 46731190509573) (lf 8389091357) (lf 110016824868412175078228012) (lf 10469531676)) (node (lf 1286173) (lf 12175328519692063703106) (lf 8255299679) (lf 126456051843126)) (node (lf 125905424130211) (lf 8120885321) (lf 3326269) (lf 126459138850916))) (node (node (lf 95118293082253) (lf 3557187619) (lf 108203214782563847118798886) (lf 11274616839)) (node (lf 117110136348821) (lf 105015911309471) (lf 1657385143260479568) (lf 11274838056)) (node (lf 6375612447) (lf 14832771277) (lf 3326211) (lf 1695811)) (node (lf 88858040197222780681601030) (lf 1810525) (lf 3244363) (lf 88858040197222780681601030)))) (node (node (node (lf 1204359) (lf 6789194545579406164104) (lf 139103053717661) (lf 3539301)) (node (lf 1187857) (lf 101717107859607) (lf 66527500738601) (lf 15436144742)) (node (lf 7895918115861830975622) (lf 125908377215173) (lf 2072757) (lf 117659287601196)) (node (lf 6509830169) (lf 101553310987325458780586000) (lf 3359007) (lf 138551887888456))) (node (node (lf 13221798021) (lf 130303739125901) (lf 6510338141) (lf 3359091)) (node (lf 82814444134824463330082835) (lf 1116994424628641944) (lf 109412288176133265261609002) (lf 116558433779736)) (node (lf 828746454143238280) (lf 1646665) (lf 17249018089) (lf 125356405981236)) (node (lf 29139809902627) (lf 122609976533143) (lf 3195179) (lf 126458065109076))) (node (node (lf 79791760533807327459983364) (lf 16040452263) (lf 7181492323) (lf 3473789)) (node (lf 99516071190675) (lf 368669) (lf 139104127393965) (lf 13892812828)) (node (lf 86322065875085) (lf 1925325) (lf 1720442135247568958) (lf 13087752250)) (node (lf 95119098552453) (lf 6510256153) (lf 3440961) (lf 138553901154406))) (node (node (lf 112711552966797) (lf 3691405331) (lf 130857454854342) (lf 12080701492)) (node (lf 30238247673875) (lf 516129) (lf 1007735) (lf 13892911144)) (node (lf 10805829787) (lf 13758931085) (lf 3482023) (lf 14362894422)) (node (lf 127004935774371) (lf 68725987057741) (lf 3211601) (lf 127004935774371)))) (node (node (node (lf 1597603) (lf 8560118009301034107016) (lf 1826911) (lf 3539303)) (node (lf 5436088337) (lf 101167352037526) (lf 128108608659657) (lf 16912539772)) (node (lf 2214797335) (lf 125908377182341) (lf 1135043460841767092) (lf 136350985551916)) (node (lf 123705863954585) (lf 5839167571) (lf 3277089) (lf 15033172047))) (node (node (lf 188423) (lf 1062946280693907620) (lf 53332555735073) (lf 3408249)) (node (lf 84672462880915) (lf 12752216234) (lf 1941613) (lf 126454038577176)) (node (lf 87421711769747) (lf 128107132035271) (lf 8389615707) (lf 102266795671606)) (node (lf 29139809902597) (lf 14430027926) (lf 3522869) (lf 125358687682646))) (node (node (lf 92919001325701) (lf 401453) (lf 55531981545509) (lf 3408255)) (node (lf 86321931657349) (lf 1564735) (lf 909419) (lf 125354795368476)) (node (lf 720662262378037388) (lf 1925315) (lf 17249009888) (lf 116560715481146)) (node (lf 125905692565637) (lf 8120967241) (lf 3178821) (lf 125905692565637))) (node (node (lf 385055) (lf 3557187605) (lf 130857387475110) (lf 12483354682)) (node (lf 47832447049751) (lf 581699) (lf 1007699) (lf 125355600674856)) (node (lf 12819095707) (lf 1695823) (lf 3162383) (lf 15302418532)) (node (lf 100617059360931) (lf 139103322218715) (lf 3375445) (lf 100617059360931)))) (node (node (node (lf 4630814725) (lf 102815948431523) (lf 6376087639) (lf 3309933)) (node (lf 11879456905) (lf 136901614297269) (lf 128108608430249) (lf 98966247473176)) (node (lf 84122774184073) (lf 8412670172895966150788) (lf 8121147447) (lf 12080144436)) (node (lf 123705863905425) (lf 46734814781461) (lf 3227943) (lf 15436734566))) (node (node (lf 1237127) (lf 7449468967) (lf 1013431976714698912) (lf 3506553)) (node (lf 46731190509587) (lf 483381) (lf 7315693645) (lf 94568469331996)) (node (lf 102815008776339) (lf 1044949476249747592) (lf 2072701) (lf 116560447045686)) (node (lf 55528894275589) (lf 8120885333) (lf 3473719) (lf 125359358771296))) (node (node (lf 110512261177481) (lf 97318524526761) (lf 13134550210374361710628) (lf 10200743943)) (node (lf 117108257235077) (lf 516127) (lf 7449927727) (lf 94569274638376)) (node (lf 990878240020267148) (lf 5436448837) (lf 3227907) (lf 126456320278586)) (node (lf 30239321546787) (lf 6376104027) (lf 3342663) (lf 30239321546787))) (node (node (lf 1433745) (lf 1499191) (lf 57731273498697) (lf 1695879)) (node (lf 118207768879251) (lf 1630403) (lf 679987) (lf 98967589650476)) (node (lf 14966841503) (lf 909391) (lf 3293455) (lf 16912449603)) (node (lf 6715398561535624495238) (lf 139103053766813) (lf 3211615) (lf 6715398561535624495238))))) (node (node (node (node (lf 1204357) (lf 10920940892388331929608) (lf 139103322218653) (lf 3391845)) (node (lf 1695903) (lf 11437512784544503480342) (lf 8121032805) (lf 15033491552)) (node (lf 118209782145171) (lf 97926090784102505085681668) (lf 2039989) (lf 109962706092076)) (node (lf 2214830097) (lf 1712209) (lf 3277079) (lf 123158724870216))) (node (node (lf 13221601413) (lf 7315234853) (lf 1008928926708908190) (lf 3457393)) (node (lf 7674638256168252833928) (lf 136901614280873) (lf 1049465172316979368) (lf 109961363914776)) (node (lf 6789122479188201341064) (lf 7896134315035445444742) (lf 7986667575) (lf 116560312827956)) (node (lf 11476983971) (lf 1761367) (lf 3424553) (lf 117661971955796))) (node (node (lf 22541666230281) (lf 12819226795) (lf 6913040483) (lf 3391869)) (node (lf 46732801122309) (lf 434221) (lf 130307900350637) (lf 13087506460)) (node (lf 6241361947) (lf 1695949) (lf 1720442135784570974) (lf 136351656640566)) (node (lf 99517413499043) (lf 8120885273) (lf 3350935) (lf 136354743648356))) (node (node (lf 95118293049477) (lf 3557187603) (lf 108203214755541699262988326) (lf 11275395112)) (node (lf 7822230218758660702340) (lf 105015844126878) (lf 1657385143260479536) (lf 13087604776)) (node (lf 4228112407) (lf 15906513101) (lf 3350935) (lf 1695939)) (node (lf 88859811084653856798556166) (lf 68725987057755) (lf 3293515) (lf 88859811084653856798556166)))) (node (node (node (lf 1335431) (lf 8560118009301034123428) (lf 139103053652125) (lf 3359079)) (node (lf 2214731785) (lf 855785096552431766) (lf 8121032777) (lf 16643981319)) (node (lf 7896026205551422750854) (lf 117111478853765) (lf 1876181) (lf 123156845821996)) (node (lf 87046200935750735069642768) (lf 123709085556937) (lf 3178785) (lf 14227767375))) (node (node (lf 7231862348606289805445) (lf 130304007577765) (lf 6510338129) (lf 3391859)) (node (lf 10134659219) (lf 1116994424494424216) (lf 16040960235) (lf 117657945423896)) (node (lf 828750302635278472) (lf 44535120437257) (lf 140754200363192) (lf 126455917625396)) (node (lf 55528088969251) (lf 14899929286) (lf 3375413) (lf 136353669906516))) (node (node (lf 84122371432581) (lf 16040583343) (lf 1876069) (lf 3539325)) (node (lf 117108257235091) (lf 1024045) (lf 1135037413930598604) (lf 116558702215196)) (node (lf 121506572230805) (lf 1794255) (lf 1720439936224313406) (lf 109963645616186)) (node (lf 99517145063557) (lf 8120868937) (lf 3473729) (lf 138555109113976))) (node (node (lf 253969) (lf 3959840787) (lf 130857454854310) (lf 12214255623)) (node (lf 30238650343447) (lf 401441) (lf 974947) (lf 116559507521576)) (node (lf 10805829783) (lf 15906611405) (lf 3547567) (lf 15033172035)) (node (lf 100617059377319) (lf 68725718556749) (lf 3244369) (lf 100617059377319)))) (node (node (node (lf 873787397950718084) (lf 10994520702001000833058) (lf 6510338139) (lf 3359083)) (node (lf 9731940489) (lf 104465886920854) (lf 128108608659625) (lf 85772107743256)) (node (lf 18143619751945) (lf 8412670172896167502018) (lf 991351) (lf 138550008840236)) (node (lf 88521223381137) (lf 6107603027) (lf 3326241) (lf 15034081376))) (node (node (lf 319495) (lf 1062946280693907596) (lf 6510223393) (lf 3424633)) (node (lf 1220629) (lf 12752216218) (lf 7315742821) (lf 136349643374616)) (node (lf 102815008792731) (lf 1044949476249747652) (lf 1007723) (lf 13087719478)) (node (lf 55528894308389) (lf 122060220711062) (lf 3359031) (lf 126458199326806))) (node (node (lf 110511187370117) (lf 3288670225) (lf 59930162274341) (lf 3441023)) (node (lf 99516339658901) (lf 516155) (lf 909415) (lf 126454307012636)) (node (lf 8117288054694580748428) (lf 1925339) (lf 3162371) (lf 117660227125306)) (node (lf 8412526040113556504708) (lf 8120967193) (lf 3227973) (lf 8412526040113556504708))) (node (node (lf 9961593105864873607174) (lf 3557072917) (lf 1908841) (lf 1597447)) (node (lf 84023517438318590189256710) (lf 680003) (lf 1007667) (lf 126455112319016)) (node (lf 14966579355) (lf 663631) (lf 3211535) (lf 15436636262)) (node (lf 127005338427555) (lf 123709890977949) (lf 3391829) (lf 127005338427555)))) (node (node (node (lf 10000343173) (lf 129205167038635) (lf 6376087583) (lf 3285391)) (node (lf 14026940553) (lf 101717107875993) (lf 136904835899593) (lf 100065759117336)) (node (lf 101715094462613) (lf 1630279) (lf 974951) (lf 13087703092)) (node (lf 1008894837821505680) (lf 6241820741) (lf 3309863) (lf 16643981391))) (node (node (lf 1368199) (lf 11879702695) (lf 1153045214564941984) (lf 3539321)) (node (lf 46732801122323) (lf 483373) (lf 7315693613) (lf 98966515908636)) (node (lf 120409073901723) (lf 1044949476249731208) (lf 8389501021) (lf 117659958689846)) (node (lf 88253503491431971867082756) (lf 5839167513) (lf 3522871) (lf 126458870415456))) (node (node (lf 110512261243017) (lf 97318390276241) (lf 13134568226422339960868) (lf 10201653272)) (node (lf 117110136316053) (lf 4228341815) (lf 131407344681134) (lf 98967321215016)) (node (lf 990879889489035404) (lf 6241787981) (lf 3252619) (lf 136351925076026)) (node (lf 30239724216359) (lf 14832853147) (lf 3490121) (lf 30239724216359))) (node (node (lf 1695889) (lf 11437260579116744491030) (lf 57731273498665) (lf 14227767303)) (node (lf 100615985504407) (lf 1613893) (lf 13651140118577370775602) (lf 100067101294636)) (node (lf 1318945) (lf 1712335) (lf 3326223) (lf 16913031292)) (node (lf 8486285992611741450374) (lf 139103322218709) (lf 3318163) (lf 8486285992611741450374))))))
set_option maxRecDepth 524288 in
private def p2331741 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x79601b81e483cf00dc0f3430985e60c22211c37b08450c1e1798306809b00cc026432380720c8a1c6c377071903de01a80f680c700ec031410d807a0432087c03d021d042e01e810a840300fc10041ff807e07fa0fec03f03f91f4e46e87d2884f0e0c213431785f60c5a18cc2fb06310c6e17d831a89bf0e1426f44e1870a1382214c38308510cae17e832a864f0bf4193432985fa0ca2030c03b00c1221e0a7888682ef0e0c0bb47f7807a1fda481c38306fe240a485c4d71213111c2324907864a11b22bdc57b00ed201e1a288070bf9156e2ad8002920b01441064903887a1e5a415c0a11055240627d827891ff097c045462d8ca618b247ec21d056923ee1c9843c91f322fc47bc6510c6523d61de83d30d5d0dc61b78371046d23ce006803d000a00ec074812691e3040c1d848ef811623b601e803f051d23ae24885e091d3087c15a47dd8a6217843ee854091cf1a640db86b28b2f108420e88088acf0d142b385968aeb15d403b4641879e0f2c3c3458f89a211d22bac5750c82163a080c101084a0ec2472c0eb008604a22bdc61f0af5238e1d5846691c30f2c1e986b091bf098c44648dd87960ef43d948db80ca055218ec2fb0639236601e803b0cc6216c32f48d784f216a4102439d89f20e7422e48d581fa0eca469c103076523461c2838108e52146149829101fe21423c4c481091e1e22467c1f3111e1aca466c3930885232e248852a9193070410e8232918f07040f688c5843a06a2461c13902b1230602e8212917f14c42a548bb80ca22ea45ec87310f222ee0cb815e8aaf19042ab80028baf18c42eb463989d218de31b86390c4915ce3188572824b128c02f833e80c3026c00f812500c10a9e153827a91731f942d145e98bd20d1245bc1b70916082245ac44708fe2224452845a90530a54149824b1051228e16a8296906f128c02f833a81df03bc076855e904f06dc419460b8602228a2d4c8270b51149e0f5880481e303c429382828b13150441b860a8adf15bc2c445778aee01da459c3211163111c23148af80da08e22b6c56d0b5122b603b85eb0c8215d2455c4cd112922a60f982908b4f18e42d348a7820e0a522f2c5e50689229630385a49147111c22c48a182060ed2244c3010912117a44fc1d90409050e0598142913b040c149489b82060a7c1494899816e057a44bc06d02bd2256036823a828705cc0a14893843e08e23f6c1950fd922460818294911f0c9424a8470911b14940f18280911700d401b8284911311fc0f18204910f02c4442c3df0281160e050808a8193000c06485570c82160a441c5e11106123c36448838bc2220c3698885110e1b4419284770d9a198c24384910daa1aec23881f10a1e1b3c1e9869700be0cf41c9808b084a0eba443c3bd0d9e121c28786d4910b120436b48838bc2123c36484810dae0f2c1eb83c30d9e1a5c36884770d8e198c192883f01fa220400b847103da1aec287848d0da9220602b830f0675178628b852a8ab315642f0834490ff040c41f487d865612741934249895e137c12782490569153e29182d909ae120c3ea40918122023c178417782ee0f84213454d8a9e13b42a6487b89e213dc2a5487980ca21ca43bc731036e1f1a2fcc6390bf1067e0b7819e90eb148c16f828290e721a40458871826e0b9415b4869843621a2437c325076d21b609c80b48bc7178c1a2486b8a1a1a72434c2e30569219e3e182cf0e1d219628687a490c7142439648618a161c9a42fc1370575217610e82ba90b7066409445678ace17a242cc4190a95212e15b82bb02e2212a42bc25d0115215628687ce90a70aa4251852e90170b1c15e87008c1f202c307485183de022a427c2cb0d71213616382cb0e2d212e123808a9093071410847db8a3a14ac3ed8832908f141c36f484583e60842421c5070d392106305852b0ada18ea41fc325076920f628687c2907714bc41cc5010aa510ee28385030e59067e21d819e906f18a4326483583d60a52419c26304f120c6223847b08b920be00b882d85f60bf419d482b848220a60b8808a904f15b42d9482586fe0e0419e46078c92181a1b1c33d06760d8c18e47e78a221aca2e8c4870ba115ae2b586370a55174617885d10fce14aa411c32508e1162e321858a8ad3181c2b485cb05e12086067812c8b5b190c2d6481f8dde207628986de9037144436f476b8ed6005a40cc5130d39205e37d88158a1a1b7a409c2a9054a1cc2408c4810a551d3634087910115182631c86088ceb1d3433a8016901f143428987b0901b16dc2d1480b8ca61882404c077068a15dc403c6430bc52016148829502f20432401c6470c45200632886208b7f15bc2df46518ca619423ffc25905e1184630886390cad1ff631c86368ff7125c23747f98fca18ca3fbc1730166042a3fac4d709cd1fce32b85bb8c7216ea3f8c1f308e11fbe0c682f08b6b15bc2da47ed833a022a316c62d09fd1fae032823a8fd317742bfc0770ace15fa3f3c56f0c7d191e32486468fcb194c30745b78ca616da2afc00300ee156c32185768abb000c2af855c8fc718a430547e18ade17422fbc6490bed1f7e00183450aba18c42f247dd8c8e192431a47db8c6a16c632485b08fb30acc11b47d78336064c045435586aa005a3eac1e308ca13ec14047d38f4e0f0c3d4474589021d123e8c4870e85) (ReplayFast.packedGroup 6 0x240422e45578aae17541834845853e21124dfc29f01fe04ba0b7c13102de04b24dec1b708bd25f64d5875f092225f40f986e29377223c3ab497d93561d7c247848712f9146628c84850a5526e623c89b08abf077c0ee855e936f0bfc021833a936b03ac4d9c31f0769153e32d86590b7e15e42a7492d925a1522060c6550c0e116205dc0bb0182156a4d8c90f09ae24b23bfc57d09cd11b6291847108da0764268877f0cc526be25d845e933f135c4cf47f189361fc24d6c3010e9d26ae280899b0ec12676245899c93530b6c16e8808934f136426a8808934b11e422d49a38ca2243a4d0c24f05cd267e487861108d126760db8204916311e428f84d71161242e23c890a9167148426b88b29337141c4c9499983f20a5a4cbc90f09e6118a492c5371249265616d825305e1085e0d78216924b14e440445ab8b560b4a1d8c0eb0761222e0db892485ef12fc273428584b221f20b3c5b705ee222c14282810ac2059c2c380f693270b2c4c8c2c30e35263e097812d01d3065c074498d8afa173a4c5c507057a1cca0dec1bd04f1262635288fd0c61261e13182d90505176619185d90bc91fa6232846303c21fa23efc4bd096e1f7a3f4c7e90645261627b85488a6b09ac136855a8a67150429985350bd1260e0f1820683fb11c4236824d03f92606083883e92ff1c8424c872e89831e54260497d8eb6223c3a7497b882a22fa4bcc0e101a2190a137c26f073213fa4bbc44908b125d610281d9052125ce2f2844b0ab925c62f285d910121084191496f83f211ba4b6c41508791306342876f10110c261f784c10a81007600e830892d717ac1c641af889606ba4b4c4870a121bd2269c4d308c503be14080ef0505259e0c58562808b01140dc820892cb019c01749638a221f224b0c2090346081a4afc04712bb07a41034945926a25144adc4bd0ba525660f48204847b139c275823d115b22b41c6495789ce17ee26884b287e717ec1f949558f4a005400580130c61254e20a854a92a310541c3843c8ca71e44329494f836e25320d7c1af08b52536284875a87171574493438989d60e241c5857692970af4435401b840a006c103494981a20384317494786ee0df4274401d808a007410445fd8bfa108a489c42b0aa9058e0b181650a95151e1be837b0a8d0bde17b82f90c590e2627584e70712244a170c53b05c213642a44945926a117c18185d292870b5c48e49418e6624fe15e8760927b16740f4493b8ebe143449b493989ae147c2a34937857a1cc249ac4b70892116a499c4e908661532498c4d5096e139a497c5210f710216042807b04c124b640084e69257093c26f46538016194a3b8c00b0ee1042608483b492531724328854c8cf3176433c832304f2118c2bc85b2924f0b6c16e8562924b111c23f845a90a31c9442849238366116a490c291052a05e4086c0af021904260848427075d247e12581fe923b14ec487491b88da11c412684de923302fc06387de922f0e1c22049158c0e188c3fa491389aa174a42cc52110b1244624c883a921f147c26b8548921b14940f1847f088e119a3bac00b0ee923be24c846e8edb002c3b648dd882e106c404487d8096124c1044851802a004c005861e8fe7148c0ef84d905021dfe3f985488ef71434398477781c203443144775802a004c33a4771802a004c3094653802a194a077c1df01dd1db600a80130c5103be0ee80ee8ed7140428387328ecf13ac2d386248ec703ac41f47378a460a020b9c7bd091a1bca087c1730166043a38fc06504651c1612f825d11dd1b9e10e81c103d606a2363c315005a133c11d46b18f2e0f5c35546a582720ada340c6810f2d1a2e1c980a68d0716c42dc468187861e4a116c22d0d620f643c3422d87ae0f54353422b845a08ac017467984ca099c2ae4677826e0b9415c405180a2029a334c4bb0de9199e13182828cc7098c140465f8f22087410f800b0ca7004c3214649843608741ac808a802f1a1c00b46318d2a18c2317c65f0c5d18a634886288c4f19c4313461f8cda187a321c6810ed5186e341861a8c2f1a3430b46138cc6184a301c68b0c0517fe33385fe8be319a42f845e78cf2179a2f1c38110f9171e01885c685fb010417e4379849e2142195c38106550c9e1c0832686530e0419443598cfa178a191c37905ea0c8a00ac01506b1002e00583588027004c1ac40178ee2005a318c77f002d18be35280168c531dec00b46278e6e005a30fc71f002d186e3b680168c2f1ddc00b46138d8e005a301c775002d17fe37380168be31c1400b45e78ec6005a2f1c767002d171e33b801686a70d4c00b42fd85fa005a1a4c349002d0bee17d80168acb171c2b245c58b8e17122d0c5c70b410d162ff834480ef17fc03b40038bfe000a2edc5ff0bb5158630f85608bbf187c2f8459d8c6216722ecc6310bb1174e32185e28ab7190c2ad45c18c86186a2d5c6430b8102b62e980ac8b1b174c2d544ff8c9213fa2c0c6030bbd15f631486268af318a430944ad8ca612b20b5c65302d513fe31784fe895b185c25643458bce0d120b5c58d02d502b62c080ac80ef15f403b45638af201da001c563000515862b080028acb15940014851895e137a416c29f10a103be01a80ee84930e141244363905a0d8a449c4c9112521f617e887c833f028c0cf487584d221d20f4c03703d1)) (q (ReplayFast.packedGroup 6 0x24d431986510a2e139c31c8549126612f4279853908ba0bcc18085fb8ab225aa219c109001e280410e8231039209440e881c7045e07040d581a10dd61b9436f86650df61bd437784870a2e14ac15a86330c7e18d431d82d51056090432885b50c0e15f41308935014a044c00a84b309a2139c2a484bd09ee14e448c8278865f02fc2b241d19402087411881c9047212d450987c903a208b637d885f10ad074628b84870efa1e8c349852b0c6618fc31d85b70b1a15f427584e709b2135c3e681a903b207e4103801b0e92024c16c8281050e174429a81610aed044e20783731202057a084ca01043a08c40e485130a0a142c0e888c7145623f416a8113035206ac0848237096a08b439987c90f9e123428b85e10c6618fc31a863b0ca21f842c686070afa288c4de84f3047b152c12c82f1133a0824275809502c60cbc1ae8433047908b6500821d046207240e888c71456144c084850511fa044c0d481ab046e12d40fb84910a160b2c396818d85aa145c2a889ff0fba09642e886250cae0f94275817f117e0e1c219841508821caa084c21d03a2044c47e88c7046228ac28585050a26003c50081c91056090442e8175011602940c6810903ef0b2c3984109892204240af83e5141612ec3ee410982ea004406c8887055e0ba42a88805088a0424192822c831b003c47e8241046220ac42e81750116029410e81d1022606a4117825105aa231c515850b0a0a144c50081c90f921f3c24685510a2e17842e886330c7e18ec32887e10afa07dc0af80d9031a11143e141f78802102c3e180150bf624ca089c8fd05aa074446382311456142c2828513001e280410e81c903b206940fb81f9046608e412884b510ba05d404581130e661f243e787490a3a2674406866282270b2c39687310e32123428e852b0ba218cc31f86350b6e16343238281050e081c27b81130a821a741f280d9117508c611888fc9457142c2898a0c83a3074447e4857801e232412f8856944708dc11984b50356116a0e8c231001e21740ba8a2303a22322511c5130462142c500821d0392288c0d5823304a22834514c2d514521cb439989b90e5d28a60db8a2a9447144c118850b140208740e485051446280410e82310392144c5148a2d8e5a28ae16587c8945314140078a01043a08c40e4885d144a12d411b81750482022c0528a0709761bec3e68519088e18d4303845d05fe13842598015144f102c1b94a258f8e12ec3e74a238a16288616a8a07141a288428b8a1f0f921f34420c8411349287e50f82cb0e5d28863e587cf143f14c412c89b09437096450d4a118dea26e437b4335866a11bc19541c98392284411c4a1d84b21b7a50dc6fb0e921f2445a87cc821f05d441582410116027409481310516043a43ec69d0e4221f436f4a198a6221620c6c18d05e128462638a1093b305d4504418d831a276250bc32708e908c610e800f140201b40328015057605d443982e91386093c11884b2942b1eec16587289427133426480149423132c00a4a0f921e1cba506c6df05961bea505c2cb0e59282612082e8940f281c24584830f89281e37a84790ded28164e182e894071f0c165872a85bf0b7c39b4a01827621724ffc4910c121ff422d84ef119527f609d815a93f7019c11d49f9843608ca4fbc13b056d230e0668199118527d616c874293e706d40d6855c93e305840ef85758aea063a452c8a5091127be43d888c918b070446249878a46261a4f2c13b02b918e624386390a5508f601b823c92e30bd44b846c786261b1a4c5c2f5131508f64a3823c92e30dec4b846c7804e1b1a4d3c37d134d157e01b855e8fab14943ea459786f6165a46ec37b11b9262e1bd89e48aaf0bcc2ab482993ae20a20e2c4970389149e0078526916711e445949058a3a14aa305c25f120911f623e860a884b109441248ff854223fa4bcc2c31315039607289789293035c4a447758ea61dd23b6c7a10ed9178e02085e286570104195432980820ca23afc9ab0ebd1a2e032868a89a70e5c1cc856509a517760d381fe89a717742f4832309a527b62418259040927ae10d82b493d3087c15d419f80be04c419e819f0259279e2e682f0875b0eb419c4905839a24124f2c419082e17624f1c0e301a6187a402c9d710090c9e020832693c307bc1718290837706ec25f89a48a4f004429349df820e0eda4eec13902b9276e14a81790521276635c82cb0d39275e01e803f0529183e30784e693ab07cc14a49d38a3e135c25d84791372139c16a862105221f940ec89c6900712ec1f584e7100615024e8c51f05b613742a449b98a6212ec4dc49cf84aa1c324e6c2550e2123060ec88c093971f9445849a5888e26924e4c51f1215271e223847908c910961a3837f0702109419b49c58a0a26862838726923707e414a44398256007c097442580460c72126c325107e241c1d78471123600f41c2824d084a10e41a6808b067a0cdc029831c88531bbc37983b90de10846214843c841f083c04e821091ff126c0f9829108de093c14a817911fe26ac26f835709620aec059814091ff0ac40f98291093611bc14a81791341074612088fe838b07440e282fd08e11dc636687708b0705b42c14473893a0c9423949c3848e092c0d443e381620f8a05cc1b704ce02e413c49c189f211624b9c44912e5240617f80b70bab) (ReplayFast.packedGroup 6 0x23410082890aa209ec443835f0f8e274c3e5435f84b2145c29586330c7e18ec32887e10afa0bc427584e7085e12ac29887dd0a9613640b1835f086a0f74260442f92f61102143ca29144109fe24581b9060a26ba08ec28709e209fa03ec06306e212ec2458243118e14f4118821d00fa04740c6c233035208fc130411d8356071c08e818c80fb0c6c03e807b05d223f21b9c18f0b2a13642bd437184860c6c4638a01043a08c40e4872d034b071c1198085140a23f208ec1a502390636398818d11f90c6e10e81f90352071c4638a010462072418d82430e5a047436f431b843a07e40d48109140208c40e481c700c614f428a42438596018a117c6ef0f5612343d741a18caa152208ec11d0342126423784af125623f20d0c10900c606ac0e381c1023a068425a82cb091619ac38e87230e4e287438c87210a62148c16c8489125a1814306860909b2135432887e10b1a192c45f82f104121504184816507ba023c40441a1896a0684165848b0e4e287439084890c1a18242c68625050a139c34e84d1068a285a0d0c499049211ba08ec1091402087411881c9038e07040d58063046e094408e84bb09160b2c3938531045e0b541208261014a068424c846f08e21344192892d047b148439441a18e4e12ec00487210342122400a86090c4a255a117c25108c207040e381ab11d20a4411e82a312de12644bf88a510f9044e10e8231022608da0d0c72709760c6c390837309120f942c4411d843a08c411b81c1010a044e50488fc80c7280404e8a13043a08c40d08233038e1ccc46486fb03921f2425a825900c608b43e64063843a018c15a8a01013a284c11881a1046606940d588c90392042408987cf0f6212d4124817f05aa1bec12c87c908de12643c685690911018e10e82bb056a05d40048a01013a284c11881a1119208cc0e381a50356044c3e781090f6212d40e4811d06e2053c00a84af0df61ccc12c87c9045a1f34121846f0e920ba4117849900fa030c3c680630d72122430281290b6e03ac4c3424388de11d424c878d064e0f441a286b8845b122c48a888a823b087411881a10466071c0d281ab1192044c00780091402027450987cf039204243d884b50022057c05b80e7045a0924117887305460d1414a87bb023a1a2c1dd878c845f1bec399822f0f9108b611981ab0df61ccc3e484b5049208b43dd8345045f1d2450d882708de16cc24c87e309121e32116c3b90f850686500821d0462072404e811314261f3c25a822f034208b2108c36f02b5068612887c903421daa0e8c4fb09de0a020d0c48b043a06dc31c81a1036e168c2d285b70c0e222c22d87cd09de06a40ec81f90cc61d2204ec21d046208dc108809d0f9a090c31c8a01043a08c411c8431035608dc12881c90f92070437d84d7088e122c0e885c90c0a188422e84e905fe10ba218c4b3002910be1c382f106e6101421b87c283a308c410e8239035608dc128800f140207243e481c70e66070437d81d10e92147c26b877d0d261f9432889c7121e15340f08537082a0ad443984b310560234052801506b623743e184050879074616c81d08487090c270409d8462087411c81c10422044c3e78237034a10bc24c846f0486098404e80a5043a04240048a010462072411e834d063a0cfa217c2110462087411c81090f621e341e886b902261f3c11b81a511fa0aec0ba8a09068a0eec3dd423d8486137a108c113043a003c11882370472070415a824104c2029404e82bb02ea20ac16a8109001228040e481c7034a06ac008823d02be150c28080b701ce1ebc3e387310df2122c17485550422129427087cb0966111c00a837305fe0c6c22e833d0c0a0c7c4e542118f8e0844254878b12de11c418084d1064e040c1d984150a9a196c32a85b50c0e1752108c87f042108f610e8231046e08e40e082b504a228040e48407081e005411e84b2868b0a8c448423d89a20b5428087c70df21f04245823d0b921884178843709d108f624586510a9a08f42e7857d085e13a211ec43105e108962e6862512660bc20e8c889101a237a0d0c20503b206a2089ca01043a08c40e481a10226232411b8233096a284c0d581c70d261e8c39987c90df6121c28b85e104b218cc31f86350c7619443f0858d0c0e15f41048205144626944de84eb09ce13cc11e809309b20b6449e8926822714a40078a01043a08c40e4822504a207440d581c7038208bc219849102261cb43e487990ee6145c2f082b50c6618fc31d82d51056090432885b50afa09840528345002a103c0af8543016e155413c896d10f50d1625584b309a2152427384e90a720d841a2861d0989044e21984910212003c500821d046209440e881c7045e07040d585ab0e4e1ec428b85e10c6618fc31a863b056a19443f085b50c0e15f416a882b04820bc413080a50226005425984d10a9224cc27b87a904f2101c44c45ab8b5618e616a88fc8b5710cc248825103a206ac0e385e10c7e163410480330c7615f44a382050c6a181c2da87e10c6619442db8517045e07040d085d1012205fc31c84d109b2135c2d5877d0e661b940f487db0cce031c05f81610abd1b962cd859f128a01dc29c81628b5708c410e8a01044a0ac40d08145056a0aec120817504c22824052827d096607a400a859b022616aa31cc5e10c7615f44a386350c0e))) (q (q (ReplayFast.packedGroup 6 0xf341658087068e14043d843478a2e0f341658505010f021c3d742758a8614042aa423f8932208a118c7b10db6102c1fd8954837f10341fc84090ee1059e28287b0829b0b2c3e740b38596021e28587ce80c3018404387a10a3e148c3ce80b30e75021e28b806189821e840a6879100c20f4c355406189821e840a6879100c20f3c3c0406189821e840a68791010e01841af84a10f360d3c39d83bd06cd053626087a1010e05342f040898a2a0bc2043c08709821e82043c0890e4a021c4324089810e1e942858088829b121c287879a811301840a6879301120b5416c873b11360ffa044c08905921b340a687910c6a181c2fb863f0b6a1d9433d8375090e059c0df823109fa13e41cb839904f206f422c81b10fbd08c61d183d307960f9448186ab03321e5a0dfc791029a059c24387930c661f942db876506ea0c0418183050f0206fc1398455036208c4316823f0f3a14dc29c85d9116108fe030838508e607640f986630e7508c63c087930fca16dc03087650cf60dd41c1838509a61e74239886f03b207cc075811d0e7506fe3c883010f02113c31f85b50c661944030827909ee243c3ce849d047d059e030838106fe030c06380bf04ee09d4355816705fe0c043c0805f0671059e24386350c0e18cc0308381070a20c422e879d09e6112c23a81d903e6059c39d414d877a1e42044c79b010e14243d24003800616640df408786b20d441a3853d099e018404382c305960b3c16887530e4a1c2436681cb04621e440a6827b05320a94355808902160edc1df87928113022404382e90d490d6616585110e49018603086ec869f121c48240b380c21bb40f9849b11a102a6070807f80ce0572030c0a90166018429e8203069e022403f8351068e098416882c3059e0b2c3b887750e121c9415d83c706b10d9e21287928153018416584370e4a13043d0836f119618d405485110f360d9c323860709821e8403084910eca19ec1ba84bb035e09fc2a0856509e614cc244c30308b110de392806109821e841b788cb0c6a181c05484910eca19ec1ba853f0a221e6c0d785130f220fa41f7827f0aba17941cf897686df0e041c1851d0e76146c21b40b380c202cc1a7834706a20b443b840b381661c941658060816702cc1a8834f068e0dbc3ba813900c214f4101808900fe09841678709078e0d6415a40b386a20d3c1a3836f0eea0acc03081390a7a144426780610406022403f8261059e02ca1b7c2c300c10d9e289879086b319f4043807f06a20d1c32480670476144426740b38e120f1c11a40618f4a0d6439d8061016613041b387a081670b541a8834f068e0b5c3ba836f0d560ad415b834f010e0d441a384a509121dc40a082c901661c9414d8292891319f4043807f080e066435285890c9101863d283590e7613043d0806107ff0d9c355406189821e8428b836f09821e8412c820307020dfc1c184250f260f141de87810f220ffc21e817f0ba21e6c18683a500c20ce2212c381070623c21b7c4c106de1e821acc7a509121e94212879709821e84248851d0a5618fc3f086330b6e098c13e8259069e02240438351068e0b6415e82e90ad20bc416382c90eea1aac0bf87090ee223f4352840706b2162603380d502bd109626087a10922147429586330b6e098c21582d9084a1a02112c6570449130626085070e4915a621280f10f2514564c684e889830b2c28087a4895703ec14a44a58e120b1c244c50d0e490dbe1b786b0886f277c3c9414d8cfa021c03f80d101c219241ac81c7029a08e221ac1e3023910ce0e689fa885f0734012823a85bf09a416f43b787020e0c1db442587020e0c1d88282878f071c0e9835886cf0e041c183c706cd0dbe1c0838311e21a021b3c3af0f2505360a682ba86bf017c41242b988f62102144c26305b21cda143c2d5143108fe3c883cf084a1e02118c2cb0a261c92108c5030f9106ee0dd86090c4a11e425f82550fe908064ed89e10115072624d883a834b1cb436f848d0e6101f6052831b118e08c410e81a5014a090c463807d0dbd029631c80a4831b18dc2734113922a2692052c231043a044c33b8857014a018c29e810914020724503818d038e08cc11c850704a212d41b783670aa214c44d887c50f5a1f2c28b852b0ba20f2c319817f0f7e1944217418d831a12ec505418d940e14f450f8a0c82270294031800f1402087411881c902260634100882b047e070442b8239026e084211fc18d0462280410e81c900c6044c144420191920a220c6c11300c614f4500821d0462072415c813710ae1b8416c828706be08ca089c203043a08c408981c7046606a411f82008227018c500821d04620724089818d04b2282c0db871905b226e2089ca01043a08c40e4806304b20b2c21940a594020874118801511fa029411b84b30482044c27044338e5a1cbc38c84bb1169044e052821d057604dc18d8112814b2804118821d057604dc42b88fd0392018c05282890636090c36f81c7140910c606b827a851314f4144835f838e2832144c2d5043a08cc143c251142102960318a01096a08c410e82bb026e215c47e82d5039201f450380a50a0e287a0c6c7c5036e1cba052c07d04b2280400a84b50462087415d813710ae23f4031853d03920a1c5038259096a087415d813705aa14f40e38233035206344e180a1014a) (ReplayFast.packedGroup 6 0x13cc4874135826a02d249ac2c1057a1afa499c29f0a3a1e740c8c00500aa064412e81cd125707bc106491981aa246248fc2bd0eb124660658016922b1b5c16887cc920714343d8419180aa035448081270322022a480c059032e049a477c14d0e61236e0b3872e91a30b241688732810f021c35f48c98ea603543cdc2cb0c3d13e615b82b50276088411184f90f36186a462c4d70a9922f6279854508c922d639782c90dad22963e7844d85a21c1436c41a1889a136c27f81a091330a5448f82928bbb0ad41488555848a1772270c7cb057a1d7c16387150aaa21a412c850909c21f1c11684b50a8612cc28a488b83220552047c08f0ae92176163870e9083217442043218dae0c8436448898e520b243684887858e1b7243ec85f0e4d21e600680050bfd12ce10f84b2851f0b8c1478245056916a601d85a890e71ca4163870c90cb003409c88db0115217e163870a90bb0a5c0d382b490af0b24393484b90960b04299871a909714cc35f484990921bf416686be90930b1c16486bc90830a5c15a824503fd20e61278564905b0b443e1482b853e07cc16682c10dfa1c6c462829513ae018407d860b0c3d20a614f81f305920b1c29986bd052a23144eb806101f6182c309482581aa187a411c29f03e60a5407d81c5090e1cb2406c50b0f85176e2ed859e8adb0adc09d88e90ada13e2405c35f0feb1ccc3f8c2d10d7d1bb6164850b0d9d0a1e28486d4807f0364376810907f200f4002803f0d2a186c14382968fdb019c32147eb828605623efc50b0a351f5e06c87368f4b01f43d0c84d0e660b3c37e479d90161c6c15f86fc8a3b147430f479b881e01a6034815e8f2f264c4a0420b84161b7a3c9c2d10f9d1e4606680db0c511c1628687cf01ae0a6c16782c304f61c543af81d30e091e1628987ae8f0313442b2477585921b4a3b2c2cb0f851d4e06580d50c611cee06580d50c351cde06580d50c851c963828709858e1c52382c69100fa0e0c314819700ca04e40aa46ed81f621b2372c6cd10e2022a366c1fb05c60a5a358c19707fd1aae0e181cf0c51041e083886c8d17041c1bf80b4847b017411e461d8016005430e4681881e22ea33ec0d50ced19ee06a804f0cef065c094405d8a2e0172324c29f03e60a3a208c62903f20a421b4c369082118e6185876c8c6f03544b2461d802618ba0fec325093214bc28281fd076a002409183628bc7035406586288bb31a4416382bd0e2a0fe43af45678ace063a2d9c1eb10910f061e083b907921e121e0c7a707821e0a02dc05b051916a602d808a851b065c098405d80ba0a342918746851b148c1464599853e2752290c055087204b4212802904190dd624d84a3065101761ba8521029a017435b851f0f961a4416482c7057a1b6438a875f078e0664203831b02b6057c09c80d50c5114861ba87c100ba1adc29087b90206147c3e580b30f5e0ed419283c90f150dd62d985010b320dd42d445d5865222821bac37506be21341658521033201f43dd8103025610e406586308b6720e428085990b52147c290816708d616ae16587ba88d7040c1a2852f08d60ed22d4c05d109d166602e85010546213a2c1c8bb13ae0e0a2b6c4cd0ad3103c13a456588ea178c237453f859624fa1c8c39112a914ce16482bd0d85149e16586948a3b0af433a451b857a1d5228ac3fd081e1db227ec4cd0ed906fe1cd81bf046113e60058013002a186a278c0130016005400b44d38a121d0a267c59f03d1082e15e86e282f709342a9410b864a20fc23883af02f6042c105800706c513061e887b0894b12d43f54201816e0bfc1f283a480c30184100407d80c201f2052c06101490dc6030837084870184121431b80c20c6a087c061021d0276030809c80c70184031410980c2042222ac0610b05002e030800a80270184009443780c21c1200ac06100291096030882a8813018441643ff80c220a21fcc06111790f1e0308878876f01843f6438580c2212a1c1c06110e5022e030808a870301843eb437f82ee0eca1bac52906df0af43af436787a21e321afc2c9010f0b2c36d405d80ba145c0a6851700ba021c37c85230e8e147c3e585210f720d1c3c5850b07a21eba1a3c1f3093a208a193c25104290176291805d051b14040ebc2cb0e91017628f805d0a02059e16587cc80bb09c40888521010e017428281d702ce1404109c21307a20a1616587b084270b2c3c641d78a0a075c0e4c2a10391075e04386ef079a1bca02ec0610de20a843f8849b03e6140c2938041064e2014477829113b6001c127808b041e01740eb825f042508fe245845a82cf126411f81670a5e0a3441f416789321414281824c810f0b2c290851f0a2e13bc27880870f9e1eec3e68259068e059c13c82850b661e342b687e3064a140c24c87c9091622dc4db845c82cf030c0b343478f9e06dc10840878a02021a142c4f104f216a414240878a2e021c19cc50b0f5d021e03085230a2e1d1c088820304e20abc29087b90a3e1f2c04387c1068e0b2415e82c70db21d7c38a886900c60f444eb87d70f1621cc4c0832507260194314815f00a600ac19c43598a121f1a1a3c5210a3e145c1a383590f9e1eec3e6825905921b6c20087b10422030c27881b709160f4446b878d03b208fa1acc4070a2e14041a8c2c90db10d1e04385170f8214043e140878a2e)) (q (ReplayFast.packedGroup 6 0x228441a80d505f9002607d80cb0259001e0038507001207dc5014009800e141c004401189662142004c0070a0a004400382a3001224441e04011800e0a8c00481f70aa611aa004c1f7141a001c151883b000e07dc00482a30022127c02087ad0f561ec4074c25913a501061dc8a148023001c28184a680130a8c081846911420104194834505260ecc125817d0b5207fc045812f0022002407441f78a02001e00381f70a1a1f0c25c829b01ae0b3c387827b03a6071c00b80fb0d6204aa0fbc0070e561d94003872b0d0e0b2436982bd0eb221c4163870f10d201f41c1891903ee087215cc29b020611a41da891b010f033401fc0db05f9001e01f80070f96021c28980df051f1ee4087c3b90f5d037e14d810308d2246c3c84087800e1cc40a680070e6200fc3e580970db2021c06a80cb0c520b1c38a831b06dd025e1648730810f001c398836f000e1cc404b87250d22176416385150e2a23a410f84c900ce0aec08787d8800f00fc00380870dee0ae414d80cd01b6037c14784288573021c36f800705920af435d86e301aa032c2ff807d110d021e003803f010e0a6c06680d701b6037c28689150fa60a3e08183b512360bf2043c007051e1e5c468808701aa032c15c87a50c3d0ae606582cb1192018c3d0428f8a161f4c2858103000e02dc01f88cb0c661944147884b01aa032c28e82b913320b5419c871b0a7624da19cc63f0b6a18cc32882bd128224da15cc2b90e5d0a3e29e800707961c9c16486cf0e6e018c43e4007851e001c3cb850b000e0f2c162c51b0e4d0ae615e875c800f001c147c29b08d2144c3e94007800e234416483cb10c1001e1e18006851b02341c1428b8a121c42003c0070d7e0d7c28581f587961b3a003c007012e1ca2003c03f03ea14f4003887108d2275c14780fb10e611a41c18681051907d62d581030d16059c36687a105960c6c34a863100ce19ec04581371115001e04b87b710e614f4003828b0ad9001e434831b10e2001c30d800d10ca065c3724007800e001437286810cf9025e43881030baa0ed436680410116065c094809706fe055201fc03f0f8207d415c8759057a1cac06b86d3058a20f215cc03f0f8207d415c872b0536035c06f86d30f520ef423087b30fbe20b215cc46105921b4c1638919014a1c3a0fac1f50f660ae43ac82bd0e56143416187c285731bcc24283390e560a6c28687c30a6214ac319865113a209ec0d582b909730b4436942b98a620a6c34386850ede118428885dd10e21ef416a82e30572130c25c854b011602342cb43398d0e118416486d3058e1c3c05282cb0f8607dc1c1886910e208760cb88650262013c00b41f78d0e0e0c4348871032e22ec43283fd081e005c278804f0cfa0a2c47441f588c2040c234829b0e560b2436982bd0baa1d6201fc1f5007e036406f821d101500fe0fa803f06721f3c28981f6867300fc0fa839b067100fe01f81f5043a144c23484e18786285210ec50b03eb07d410e84e10ebe0b0c3e744e187961d5416187b0843b07d4376821d0a1a1184270421d8796143410e872683eb00fc45188c50f5e1f3c0fa88f987721ee20fac69108c2040c1da82950526226419481f505ca022c2d4812f032e0b4436c48c5914600fc3e9846102060ed44eb82950526226419481f505ca022c2d4812f032e0f2c3d882d10d9d228e23088a30a1a13862708730914b143439348a388c200fc3e987df82060ed44eb8899052a0a4c1948011001207d4172808b0b5214344c746ed807e1bb423488a30fbe229439848a38fa60532376c03f0dda1dec28683c308d21ca23efc4690fa51bb6376836f0796146a376c2c9007e09c429e86ed0d9e21f4438886900c61d340cb894f02611bb623083cb09c10a3e096812b051e026c04546818706018c027861a88d3040c096812b01360ffa01fc8a3007e1ebc14d846889c31be416484e088d302cc398421d8a360364299403f807e228c14d821d0dbe1c9c38d82d707861ca408183b30a16105428c88f90e65087601f853f007e228c3ef403f853600fc10e81030ced087614d803f0dbe12144518727043a1ccc28c86330fca1944234867787861ca2234c3b5063e0ecc20a88bf05aa0a5c0ec8467088e143c396421d853600fc4518860807f228c01f86ef0536142c506403f91460a6c01f811f08c211a410e84610a3211a4319865111120b2420c88490d9e0374067861311fa0b54462421d858e0b2435e86cf01ba033c30983b3043a05dc15d446981b21cdc052885e807f228c234803d02060a2c01f86ed06bd00fe28c86330ca20a6c33b87a111d200fa33bc2b7056a04ec14d850b10fa197c340838288d319dc24285190c660a6c23483c3111119de451846112ae0f0c2d584610ba900fe0a282cb050a08c401f45d58baa0ed442080410ced255e438829b0a1621f405288690e9a065c094894f90ca013c32148a385360f2c398836f05360f2c39888a308c20d4406a80cb0c520294384494189ee253c13c493792a60eca451c29b07961cc41a883cb05360ee43dc8103126e1d7c4518940926f0f2c49b494188c22102451c3b907961ee408183c90f160a6c398869106de19de17282e3011616a433b44e189c21b62234c3b5063e135c3f2865108c611a427981d91146243a106c1c1041a097412f808a927f03540658616927b) (q (ReplayFast.packedGroup 6 0xaac28487bd02e606dc29587db0c6618fc05b80c70b6e1f844c380f301d61ecc41f864081430b6424285190c6618fc15c858d014101060208505008202ac084814d0a2619da084c0ab008220740fe80410156001c084814d8a261cc2084c14d0a2604220d2c71705861c02084c11102120b64399872f0a1e069429586330ca222fc20a824303af0f54390414d8a261c62055c0ab03fa05340a7c2cb07861eea084c2d9029e146415c86328157001c138804103fa283413881d70a1e0b2c46880aa8193123429540ab8db60b1c138839b02221f3c3be86930e2e1f2424681b70a561f6c31987970b6e11ac0848987051218c405581dd003203220fec50b008307f402082c508371bec20cc2cb108d0fae2a6854b0a72269a1cac395073203da1dcc65b0b7e199a1d8c25909ae24a417841e383c60ec427b888c845f141c35f41fd80820b140fe87b1059626820fec2c5045e01041dc81fd0836105c1bd82590ed614c41f585030a0e19ac38e872d091612ec401854109b219342be83888763135c241890f03c618443ea41fd88320b2c3dd82cb000e0ec42a987cd0a0607f421343b9858a08bc02082d9000e154c1dc85070e6614c41f588bf0caa191c281854109761cb21dcc42905960ee43dd44298742140c0b381fd0596109e1e4878c83c716ec32b85bd0af2078c24188bd121d0ec612c82d911be135c24185bb04490e8616c84d70a9e15321a8c0cb02721a9415d821f043605c40aa815900da0ff400942c58a020102147c13913d2004a117c041000e0d420fac31f0761016e0f189088083016c02084288313261414040418082016c16887cf0247143404b404180b601041e5810f85a21ec2020c05b00820b640c483cb0a1208bc29584270c7d010600382c90e320b44020405b80b607d436c405b821e0b1402d80d7092e0b641d087af051e1f3c29883eb0a2211b445f841511aa0b0c167875f0e2a01f41d9862903a6048c13d446d8f9e19543238a250a810d8e1b1802d067509260dc824887430e9c02d849705b204441e583a10a1a1ec4288822f0a5618cc32888bf082a090c1ea87828247048c0908214848719442db82428743053c3d6428f8a1a016a121c32510de03ac24f405b80b6090c14740f384c60b644c380eb01ea04ac079817f04ae0bc2121c7d300b7016c506805b11de016c24b83a10796090a1d0c111074e053c16c83cb07aa1c9c3d887ad0f0614c4192849508d9016e02d82c58dde0f2c37c405b892e001c15582d9058a1a443d7873102ee0f243c585090f8e21dc02d847f11be111c2dc85b10c0e209c1d0845c858b0f2c2848243845e0b14295414f829e14620bbc7090e61016e3e58325057a1d7c23582430c52035402b83af00b604c40bb838489430c943b1849f823a0a0c0ec84f70b1e152203fc0d500fd0b1616c86330b6e00d431f85b502221da439382c50f56261c33182c708d6209c0ee870b0156032412180190c8500ee02b803a892f001c3a383cb0e7911ae065831c886b095c0c382f088530b241688816884f1f843ff4035806a00dc08e440985960f7e289872a8783075c38c437f826e0562013c02706310dd63e182cb06d3141c39543518a021d2416583458a0e1c6219cc0d5019617fa18ec0fd10d90c6e1618754862314c418489a682e305c4174430d812a15d215cc7e50b6e078c24281c9086a074447140a18fca16dc16c81e3111a072421a87d504d609b40b484dd01ee16142c380a10ab503ce140828301e6157a13ac86d00fa18a2124c30508b90856033815f02aa00bc1ef836883ff1c441808706839316dc32889ee80f701ec174414f890a0b640a7419f860220c20a7c63f0b1a18cc32887e50b6e078c44684350faa0744233826d10f600d41be84dd05ea106c07b85850b0e14d4050c57b04ae006a020c50d0e9100fe2b8804c80770c440ea8636800f01042838041000e0a7c01f803b00b2144c05082b903e610244ed883901150286003803f00be0ca4450812500be0f0201fc0410a26001c14f8041014200fc092810f829e0f0c087414f8fa61ee201fc29f020611a44508835007d04963e987c08143033407d812c8083001c0a781c90082141414f87a9014207fc3c340a1839202841dd87b28143228412480a100be0ca2020c14f0a0a001c020805f065222841e040418082001c0a78505053e140c050832b0782214c2518837033e00ac1b140a1853e140c08188a1025e0dd419483ff076601ec05080a3084e0854092834b005a0c72020c0070082053c282829f078207fe251883a829f053c39581ff0ec9092614f810308d220d406780dd002d07fe0a7872b0eea053c18687c0829f053c477814f09c2001c020880a83ef208406e82fc829f001c14f81f713ae07fc0a7850b1112092408741c583e6125c0e288448493001c14f89d703fe1f4a0a7c00703ee0a7c4eb81ff03e615944ed8291049e022c1738059032e04c412484df04ea12c40a782ba83ff07cc14f81031142229c32488350a420bf20fbc00703ee1cc41a8850b0f5e010447c41f78a12142c003829f061a0c6c0ff810311420a5418f81d903ed0c6e39682c90da90c3628580070fa6010614f846901960102125c05f061a128419d421d8f8a128419d85b30622185a0ffc8890fa6043a0fbc8b5088e11ec29587f908cd010614f810308d2) (ReplayFast.packedGroup 6 0x1f3412c81090906135c3a4829d054625e439986b913561e84164835f003a012c1c1808d029a13cc08a81e1015a060c17880890b9e0d843bf411588ca18543f0858d05e2046410340ad84b2120c0a684f509ee0d0406184d70aee15fc2b1858b0c0204cc0d0827913e6030c26b83bf08460ec42a6865b022a02b20d0c5af0ca20eb42a6414d89ae243c4d8865906c20532025c2c709ae120c12c830b0856012c27985370a720e0c2ac85d3011a17ac30c81a103c215dc0c1808907a20e320d0c4830a321194262860e80970b1c26b848304b20c2c215890f1362196c32c87e10b1a15f417884e90306062c1d381b7036a06b413981a10bda15dc1c681e10096081a0d0c5c10ab613141cc81a0803b04d400f86fb0f9a04243a4829d0e661a4c3be87a305461ae44bc89ab06be1e8434a839b05aa0b6c16e88e904260eec1ad801d051a24921ddc9f712a9007619686930f4604243a4897913560d7c0618695051a0b7416d84d709060964185842b124e15fc2eb86010be60e3427486210c56188c3f286510b1a17dc49c83ad07ba0e5c20e83a30fd2111c00e43ad877e108a09ac41b0a0e236c2838134874f120c12c89ed041207841164135859614c412c84d70a0604d219fc21b04c108b6023804b115904d6241872d0976111c086c4e70c4602be303864708b20e7c2a0409d8a8e20044a3408587ee1014147402582121d2200fc41b003e141c46d81090781007e20d801f0a0e236a00fc3bb06160e6c09a85070e66030c28187a30efa1a4c12c89791356135c241811113ae10ac3e484c10376111c11681b70f1a1c5c25a84bd06be027400f851903b207844ed829105aa0b8c1c0808b10ca0234318880500320e9c33c85ef0ac60e340c18088803f027444c80af0c6200ac00f8025005208e411d821b010a0e04045810d07260eb419f852d088504d6283850302690eee28183ba89e310140af43bb8a0e283428389d7061613c435c87330f9a1f2412c84d7057a26ac28a8469142a0eec3c6849f05c60a440ec8519938e22e44ce451583761c5c1af807d0ea513c628388db0a0e04d612c89d3141503a634c86b90d6a03a43594105820a04d207cc3b7026204ac02c80f9011513860cc80d70261130e16782d10dfe0dd436044b993820e8a17bc25505ed129e0658824838f074c0e38628893f0edc095813101fe16a2226c3cf089a141c42a444d8a0e1132043c10308d2228441a808688c7268c319411388fe044a214c6c9059e0dd438343538daa0dd438842f585ea0be42314113836612fc08941cf8726022a0e1c3530396070c0e785f086a71b740e981c70bfd069e1b488ed04f6035c06d829305220adc15a80ff034e0d4c0a0436981f60a4a185c00708520c2c47087c08083010415d430b87360c2c214836881c3038436d446d8e2a125c36c4429873611b41858507000e10a224bc07d0eed0d1e1a386a681c30384318449584f601f44a4446d800e0f3447086b688530f3434e44278d761b7403e80d101c217fa20bc53501dd0f5629d85370a720b4c2e285e887931344483430b87920c2c14243cb8b92172c32885b110f609e21e4c30b0eca001c18583cd109d0c76264821f04690c5e1fe89fc8617140418580070d6e1ebc1e687c086170c2c3d4800711c10c2e00380b283c714dc2e9417190ca057c033862e829f14e420b854a81670f5c47086ac80ff0b5417589748083086c0b8400780fe001c02087c305a21b4c165872b054a035c1be8866800f142c003401789ae1f943288996800f01fc079807f123e01fc059877500fe001c020885d00be0d4403e8919002e07340338893005e0c2c278813b07fa0572059c00700fe010416482c7057a1b4c387875906a201f448c801700aa07342848067005e0c5c1b5856880ff01fc289807f0a0a078c03f831d0792053c059431d80fe078c02083cb0e621ccc16886bf01b2264c3d0831d00fa187c02a81cd00ce00bc18781d6879701fc0f1804105960d7c426853f0166036403e831d0c6201540e68067005e0c3c1ea878c879319dc39841e38a1601fe0f1807f00821ec416886cf05960a9e167872706f61c2a0f1c1e300fe0f24214876b05a201041178427054e0f2c39044298792010416583cb0f190a9e06b81cb054d109e28387a087bf086c09c82ba8797154c42941e380fe01040f183cb0f25078e1e587cf03c60b2c1d0c8130db20dd4398437d839609ea1bdc2a506eb072c21841e38f9e06f6167871480ff140429e81bd101e06f439382c9037a1c9c367851b037a1ebc39383d50f061f4c020846b10be017c29e80630c861cdc0e68067005e224c185865302760ff403f41bd8a1a06f41e58730837b0f2c04b870907921e2c36c8041000e078a063c0c703790b164078726857314f403183510c3d07f6286872883c70dbc02f853d00c60d4431481cd00ce224c28a807f0276035431c802e82e70df41bd854c829b15f4274412584ba27e2055c50d0e31010602080ab07be01043b2850b01570104055812506e9042616c8108824b1404055410983c60e82055c0410f521bcc00387410f8202ac3e1810902e6049416c852b0c66194445f841502221e543b7868501421efc121864082131f0c16585110e5502ae02080ab01e7143439540ab808204443ca876f0d0a001c3a086f30f821ea405087bf04e2))))) (q (q (q (ReplayFast.packedGroup 6 0x74185839b0e5e126c02583bf0e520f44390810b049a14ba025c49b0a0e19b415088ff03e60a444ed846f049e137c173808b06f212c416786fd00870f1c12f82368047007c28384d700461ccc021874905b202bc0a6854d077e196c32c87bb0b7e15e433389b51161010e185801f0a0e1ccc06181bb0e2e1a543d1877d088e11e426b8111003a10ac150835f0f2e21a443883830702097c02182d50096243c2a684f70a6e14e420a80510b5e1814310827907a206ac25280f080a311e43f2801712160c7c0ec83af12422194402404b8cb20f442bc878d1216128c46040438d2a0e0c12f886907020f1c4c488e913ee0e440284023803a012c1508042803f141c00e830b0046007c34a86b90e661f34154884d06be1e5c46381990ea604c402a863107be03e200fc2cb0a0e008c00e830b0d3a1cbc15482d10f421afc4cd8199118e007a011c01d0616118401186b90e660af415481bb13561c5c018835e80470074185804b13360a84011414d8a7214dc27a8263088e11e426b80c30f461df4185842b082a0efc3dd8367065a03bc2d785f50c0a188413c80f1059212f422b855907e60e8a078c45909ce1394181825b0bf503be2db801703ea0a0a057c263121e196c32c85bf0af20a0c07888b101d626cc3dd40a588b225dc22581d100df174c2cd81e6809712ec298801d09ae11e422382cb0e320b6448786550cb2181c2bc857d08fa116445884e50e420bfc18f838709460cda021c4bb0a62118423c84470596010c50780af0ca9010e16582d905d6274c38c4031814a1d4c0cc813100aa0424318402388c20b2c16887a10d3a1afc0528199003f129c098813300aa021430f401d8a02007400f86fb009600c4011850301860b1c38b82590d2a1e8c3be869306160e6c3e484c109161e3415e89ab06be045445b80450086011c03780e10e92098c413868301dd04560db848b018609642d185a50b4e19442d88607017209e427b84fb04ca1524124855d09b2279c0c1896681c30e4c1c140238062012c00f8023003903464b0895c80470b5c4d582d90e920b5434a830b073613043c68499109a0d7c03188e907760e3c03783bf0f762604192834900460cda037c499067a0c941df87ba809f1b6c06880e08097007c37d87a30efa1a4c00e830b0d7200c4138804b059221341af87970332018c3a9804f0e9208441318259061610ac0c58115097a12dc03785390bd205344ce88b703ba010c09480eb0cce16e42d88827018e0cba0a6c2630b4616942db85b10cc6209c06381dd065d01be185842b022a12f412c82f1036e122c131814d00de024445b85a30b4a16dc32885b10c0e198c333854b104e031c1ce81dd017e18b42b089730b0e107407b418b8b9217342db85a70cce239445b4115836e122c12c82f1022a0534279845b0c0a16dc33189f10ccd053613187f30aea058c0b083b8822b0964178848b012202543b388b6809f018c3a981990d2a0a8c2c18131010a18c4027838280971a5416a82d90e920a8c148829303f607e407f80fb076e18c4045804f02620b2406a86da80631dac00fc41b0a62096402582cb006200742308115003e140c12c85310a0e1c74335872d0976122c0a6811b925a0bc426c81830316046c18883e90a81053624585c90b9616dc303813501da00d433740ed84b2122c2e7857d09d6172c30381af0b9a169c298892d09b2046c2a083e906121354185842b07a217a42e985e50b4217b4076895f0719046e24582590c9e192c3f0858d0c120bc40d7818303160464103803700ee167c0f4811b026b0bcc17c845881db122c2e485cb0b6e181c13f81af0aba03b413682828237191432785b70fc2163417880450306062c20b8576803f007401881150a06046c25d801e823709f416189ab0a620b4412c8461061610ac283871d0cd61e8435f872d091624b426a84d902360c242a083e907a21c742ac85eb0cd619b412c828d10120e340c184eb131a0bc208dc48b04b2193c32587e10c120bc40d78183031601dc2678134822b00c400e82d9068a045421d82d713560bb416782dd05b60b6416a853105a20964230830b0856122c283871d0cda19ac3d086bf017702ec184854107d20a3404440bb8916193c32581350ade18240ec81af052e07a4075859b0b3e02ec03b8047023504d6245864f0c9619342c685f90c1215f40228207035e13ac023822d0aee0fbc18180bb0ab60e641d140318a6200c437582590097027424585030f3100c620c830b085600c402582cb059e0b0c16889ab022a08bc0cc85070dfa01f4253813307ca0214056861f0916124c00f803b0e4104ce03e815f02b2019c09c861e822b12ec21d4109827202140ac40ad8a62150412c892d09b21914327864d0ca21f842c6857d05e213ac0b180950aea00cc01b820680970b2c4214031803a0c2c16a82d9009600c432e866f05460a4c14880ff01f607ec0fc85c701160edc027813101aa0b44330404b85b2007416582cf068a0b5412c853110860a8c4eb82930522140c07f81d903f6022c04689270ae6007c25d80ad0916012c1f783e9011102b6283871c81130b6c16e85770b5a0b5c12c89a9134e24c422486210c4612b43038216809712ec2a0864f0c9a16342be801b040e13ac198804c803f141c396401d861610ac00f81350df61a4c3be87a30d2a) (ReplayFast.packedGroup 6 0x742a880f105a2015c167803b05861e5c0d2837b0d8500ee167830b003a0b44086804308ee121c24780a50cda1afc37e872d0e42066403e805f0076129c417808502650296152851106a5010e185801d05a20434298852b0c6618d432886470a920b3c26880430d7e1bf40cc807d094e04cc1f283f7080a150442884b50965010e298830b003a0b44086852b0c6619442a484d9117e105431a864706120b3c48785470c0e18fc3f085b704060a942888353097604d43ee83e507d203b402180a5060210a402f843f09c205fc35e86d705e2072c24e832681db0a94158830b01da27844eb844d05ca0edc04588cd0851015e02b82c30d41015e00880f105a21a7400e810d00ae121c3f3405785a21a5c34e86a90d460c2c00e810d0a62080c29586330c6a16dc32886070c8e243c2a482cf06121ad426884d90d36015c03e869f1292144435984bb0fba0f941f480a506021a9c24e88d908de07c41c0814d86fe05c2086c10d0d6d046e161875e821b0e840de40f180220b5416b82d905a203c207cc05f09c103c618582cf008603b602887970d421b0c0d2829906e901461018057053e03b435f86fd033227dc37388e9094e0142076c1a706d2070a02bc69d0d2e1a6c14c81cb0929010e34f8719054a130a011c3bd00460a7c44d829103e61eda011c3cf0d6a23d446786a68023007400880230f9e0f4c37d801d0f9e1244295863f05921b6c3f082bd0ec20c2c021884d00c60964178817f04e21ae43a983bd079e1eec3c6846b0c62015c098812902060aaa05dc08f031e076c2ae85928097135c232854d09d207840b2830c80870b241e982d50db61ae416381990e2e018c47487530085008e16580118022012c011409d844e0822021c3bb080a225a011c01d00221bec39980230f9a154435c804312c600743e784910a56096431d857d0c6a181c39987a30efa1a4c04e84f50a7202ec074c0e9097a12fc1ea40e989e6248c275845906ba0f5205dc4910a5618ec2be8259126218fc3f082f10c6a17dc3198651061610ac0a4814b086a06041d183bd0606174c2fe83ea813b00743e784910a5618fc3f0825905e21ae42c686330ca21e8c185842b0a92152c0b184d9082a027436d808f01ae08240d5827b05361d2405d83cf0f1902ee12180ad877a1eea04ec41502fe1e8c349842b0736051421a83bd0afe1804211843f08860f6c1b28412808700743e784910a5618fc2c682d705b21d8407887488023004404e801d00850276008802301d20f4c12c8531003a0c2c21587790d1e1e7c3e38a2509160224076811a8113122c29882d10db21e7c34787790d22096416a82d705b20b6c16e875f0e8e0b3c17680bb0e29004600e830b00221be436f86990a221bd433484870fba0b3c16182d107ca1b7437186bb1186109c0cc807d02be019c2ff40118a62008c00e855106160964044844f013a232c24886330c7e18ec32887e10afa0b4416780ad0a92152c17884d1082a0b0c0bf810d096a144434e872f0e361bf435f8371094e04cc1fb8405002102b616782d1089e0b5416b85110d3a1cbc38d86fd0d7e0dc44748199094e27dc028c0510265023e019808e813b0074012408984b214c4011801d0aa20c2c056849111960274319863f0c6a18ec328858d0c0e191c2be82d1059e0c2407c872d0d3a1afc25d8931033202244a9810c81f314c446586350c8e0c2416782d10c7615f4303863f0b1a1f84319865104b2124404e801d0aa20c2c21580f90a92152c17884d109b210540bf8163021a12ec34487c50aea024410381d908ea11bc2548325066a110a086c7dd09d60f9448b40f98586096407c8931011103e6359875b13ea03c616a829b034e06ac03f408985b60b6412c853109761f7409a81af09d60fa42f485a103d2081c0198093011102b600e830b08561e7c39887c7144a1adc24582cf05860b4438a875f0db2125c382819900fa1d1c16c80ad07ca230c050c15f00ce18a2011c023014203a600e83d30049028601180a10a221cca050c023003a154405040af89020b6423189048143206c26b8531003a0c2c2418259059e009429586330c7619442be8943121e24e416884e905aa10541c385110d3a1c6c37e86bf11d206644fb844100a3101442840258a221cc2011c023004a012e00e83d30f9d00962308a07003a00941e987c6804b0074012804387a61be2012c4bb088e135c29882590219008e0118043004a1bea021c461140e0074021853109ae012c17582590a921be42b58656809712ec26b89b909ce0b64312856b0e8d010e3e386f50d121dcc3cc80a10e85008e2308a07003a008c3e787c90d721ccc295829b0c661f9448581d9077a22443dd4023803a008c2308a0709ae012c02187310e5a287402840438536010a025c69904b202ba021c53108c2281c074810311420a54149831f03b20b544cf402388c2281c00e84d70046010c057804b0e620144396404b8536012a057c6b70d66014629584bb0319012e02189d3077a1f1a021c259077a1be2011c6f10f6a1ca435782590536274a00ec5030a02141c00e8a2c803f0354301401d803a0e6c00f81110046012c3e6849b00860f443c683bf0f7605ec085852e8087126c28387330d2a0a8447f81f30522276c237824f0116137c17384af0962010c426404b8596008c00f81110a0e)) (q (ReplayFast.packedGroup 6 0x5cc431871d04aa14f407482f702c6136406640ed8a7a1b64203850d0e621c2434880630706178c45d40b18a7a0074185842b0d6e197435486970d32101c12c852b0c6618fc32887e10b6a1634178817f10d60b1c34d886900c614240a686b311ce02dc45b8279012213dc2a4816306e5006e008801d00360b24058886b0ef61434240882b0e5d02c6058877a812714344314023853e0c2c1de802305ca0b8c4eb808b076e0164097810303f902162438042806303e401886f880370044002801d00360214164850d0ef620ac295872f0c66135c00b86510a9a0c7c20a88f100990216008801d05921dec29586330c7e18d432887e10b1a181c019850d143a1b7c178843503020ef439481030e3a142439683b3082a152c1f584f3097a122201ec50d0df9006e164886a800b004418582d505ae0b6400d80050d3e1cd436084070332143438c803d058e1bfa01ec6a511fa00ee2c48626800b00ec01e800505ae1a8414f82d5113a01fa002c03d003600ec16a8011000a12042438043053e226c454832b0f121b5c02f86a50439010e28486b2800b0b54028830b0a5618cc3f282c70216001414f889b11da22a403586a510e2010c21b809280870b541de804280d70a7c45488ed11361af436b86d1050e22c40428320800b1a5c34d86a513ee23f4474862f0c3a00140e684cd00d60e0a049c1990dce14241c180591176019405380d50e760e4c30b86031166179a035c25f11290146185886b053e226c28688a90e5e01ac26b84810c7601442be806985ee218a01ec01b00760b5c008830b007a1a8405686c30c7e18d431d840703321634303857d05ae143438d86e309220964284875b116e01a402480930e9e13a426b875d10fe01fe1de875680d30b5c286871b04b226740ec81b70ce61d2c3a882dd05b60b542bb894507b601fc14b811f0fd500f600d803b05aa004418580f90a5618fc31a863b0b1a181c2be803300d20b1c085803d0d321aec36e86a501e100f618582d501f214ac31f858d0c6a181c31d857d006601a416382eb003a0404076808d007a0a1c352828b11fa14241c18113800a180a01ec08d04e20bac16a81b7133a076403f8297007a040c07f80fb0242047c1de808b09f22222076c30b05aa0b1c085852b0c7615f4175894705ba0b6c07685768217101c20183f50d7a23a43b840ed858e0b5408582870d4a0a2c47e850901da180a085c2c70a5618ec2be82eb128e18d4303863f0b1a0b540db899d03b2042c089807f052e00f408f83f88227076414b810d82060ef4386410b856e1b144a283db052e03fc07d8140820309c415782910a1207644ce86b280d30bac4a382d5056a14f4435850d0cda1afc36f8407033227dc35288710a121cb4080808d0116088411184a70c3e01a4005410185d60b7416d82d905ae249c2bd859d0b860b4c08984bf035e06cc4ac40f9892225a2078c8fd0bfe03b600280d507f1033639186bf0cda15d4186808d09d60e0c37e84bf10c502c624888148037004400d80b0818319c4185852b077a11dc24787d10e8a1cfc066873881630b6416480aa815b14ac1de84810eae25f43ae401b8592006a035c52b077a12043db4033806600dc33282590922081a00dc03b0022006c16a886b11361434026c3bd0e51006e16b80110036143438d401b80760b54008886b0a1a1b7c3368a1d092214ac31f858d0036023416686fd11d221a447e82b704c2022c07f813d027e187c00584cd00d608ec0d5889f052d006e16a886b0a1a1c8c33582db05b2249c2b9859d077a1b7c248852b0c7e1634394810310820a5c23081d901a2006c1e7804c807700ec0084087803a048c008408580be0a7c43482b7076e127c4df80b10282022c44283e111f500ee00e86b705ae1d7c16c87470a1a1cc416a830b00761b6420382c70bb21c5447e85e280770074091403189160d62008c01d00761f3c1e9801d00761f3c008830b0d7203040438733109a0d7c29f806300621d2407687cd015a1d4c0cc80f108d618cc31885b700aa261c07581288063018c3a98695053e00c43e681f30b060184042860b0c6100c6230803081e31a54295834f08ee123c3e4878d019b017c4478325067a07c408081ce810f004401d80c10d7200743e7830b054a021c3a480ed0f9a033436d83cf01f21e32066c2cd058203343b040ed89ae120429586330b6e194400b85490a9a13dc20a8283075603bc3dd4087802200ec35c82a5003a021c05687ce81b7153400b84f70a720a0c1d58422819b1c5c0e582a5118e09ec06d80cd0c61030635c801d0f9e0b5416c8749113602b201dc2cb0075015e504823480871a6c44d870c807700ec1e9811b00ae0b3c00e87150e6200ec16886d90022072c3488111061611b4021802505321f1c51280a501e2030423b84790f9603b41c081f1049e11ba076c15902be1fdc0338274818300743988299004a1f1c0888531073603b42a083d1077e0e7c3c587b901821f2c24e810a8183243c22380c081db007429886450ca2243c2a487cb09a20f4407640f180fa0fdc20280850eda18a410f80670576276411940a580fa1a444fb82b50d4a086c10f8629070202943b640ed8f16127448383bf0f71015e008803b07a6015a052c06709e1015e16c82d7003a1cc43af874705320b4416780438e2a11b41be403b8022) (q (ReplayFast.packedGroup 6 0xbc40c3806880070b34008825304b2007c01180730bc218cc31a85b70c0e024c02680bd018a143438c871d00d621ec2a5854d050213cc271845b0346000a035c16900d60a0c25e830309f61162026c01104b2024c01185e10c6616dc00f82ef04a6051402683f1028e143438c86df0e3a01ac43d854d02d60a0426884d701ea076439783cf00de2222026c01104b2008c1de85e10c6a181c2fb86330b6e094c026850d0e321b7c38e888900d621ec2a6828109a2135c0ec83cf0e5e01be239872080d705cc20f81690506047427b826b0a92243c26a806e80d30214004830b0856001400882f10292052c0c080230bc20ef403486350c7613642fb857d00d501a604985e10c7615f431a86070bee18cc2db83bd02e60134055850d006a1c742bb857f07d618042f9806880d705cc2a6854909ce13a427a85370a720d841d1842305e6201a034c6070bee01342118343072e14e41e783a3071a0c14275853508a213fa026c303097a12e201ec6570ffa14ac011c50d0065007e008825304b60c2c055850d00661c742f086330c6a16dc30380350a121cb400f854b0a9a0fac27984e30911007e20a842b0bc218cc0b985b7006a15fc300800d0e5e007c20e8729019a0f3c390401f82e615fc30083bd084500362db84d701b6243a004c005007a002400685c90b9a19443fe801f057a02b43af401f802200743bd80ad077a143429d8943079e152c20a80b0801b002401e801f040609f40088005004609c429982bd0ebe006c006825b04a601343ae806900fd01363af80c71299006e3af84871299003600282f10012008c15e875f015a18ec2be86330ca21f943a587510ce60c2c2998271007a007c00d842b00a21d74034875700d6108420e800d00e213640c784e909ce15242c8836103c50036026800c80d707cc3c0854c80d307cc14f8103114e20d4499404d82ca151405f84e8801b07cc14f854909a20032011c009007a007c0028011003a1434398871b004600ce2438862804714ec14f852b0c6619442a48a0f09a207cc006c8910ac9002601e801f0036004400e830b01da00342e687fd0bc212042438009058e008a006c30b003a0044002803d0036007c076829f040600cc1638009009a096c129800d00d21b9c4348095080e21c4035409590521b5a034c29f0e2607cc14a8103077a273a006c27d018e0034145404d8616004401e801b003e007400280ed00660b1c004804d05e1002614f8481090e123c00687110e0e1af4389805f00120712026c17f04e20a7c215839b0a5618cc31d87e50ca215f4028804d080e21c4034807d10d201ae03581f30b06275c14a80610c16032c081835509be1592035c68d011624fc45d4069853e1c4c0f9810d052901460b984d7121e13a427382f50a9a14dc29c8361012a05942b3404d853e1af403588f30dae231c43482e5011607cc305829501f6184a019c30b003a004401e801b003e03b402882e505c61434336808b00b200cc23b84810e5e208c4224033807a007c008830b003a006c076850d00660a7c295863b0afa01a439781f3052a040c026406989ae01a2019c50d0dfa1afc336807d0706101c04888ba803f001400f80f1006617242e686510ffa02b41de85e10a76250c1e784770922152437b86e907921bc2019c0f1003e006c0028011006609c415e820b0ce602b424886330c7e18d432885b50b1a181c025c03f129900ce078801f000a004407c82f10a1a082c24880110616006c00f871b0a761c7407c80f104fa10ac002852b0c6618fc31a863b0fca19442c6857d02e600cc02582e102c602fc04784eb04122584068859b10c604060dc845304de156a07cc50d143903c600f80b7802200c600e893a803f004400e8031003d02c6394872f0e42040c4374085802200743bd403d802200f44a586a0807b007435b8011010a004400d86970616101c00e86b704fa001405885e10406143401e86330c7e1a74128825b04a6095432885b50d3621a428486b3018e1ad40f980f1016e13dc13c88f5079e06ac353831d09be11ca078c54901df134407840b7816e03bc46c838081e30f3c353847311e9031e2f086350c0e18fc2da86330ca21f9426b8447121e005c4e4854d0a6e14e4078827708b6067c25e80c681e313dc13c81b107520f3c0f285db064503be03e814c80b7149402d40e98a3e03ba066c5230485031e01c8970817f0ddc18640178a3e005a030c9d700c102ee27688bc80b711fc02d400f801e0832059c05d0ccd024606b84a680c710ac059402786da009a01ec697003a1adc295863f0fc218ec2be86330ca20c2c20382f102fe00f435a83cf068e23d201ec4d709d225442a6401f80360044002853d003a0c2c05880ed0a5618cc31f86350c7619443f085b50b1a181c2be8033007a0244006803f0d76101c031887907060ce445d400d8a7a0a1c20380630a1200341c188bb0196007a006c00d0225012e49e804a807f06dc01f82f305f21172048c30b003a0044002801b016203b4295863f0fc218cc32886350c0e18ec2be858d006600f416385b50dba1c0c145803f84b20bc40b9830b085606dc4ce88b70122033413c80c7017e02ec0b184f30a7211744a28301007d033627b84fb04ce058c12480ba807b14f4066803d0a1a1afc203819900c6129c09940cd8856143436f825505e2) (ReplayFast.packedGroup 6 0xc1678715004a11b403e87c7144a122c0838629038e019c1c1808d07a21e2c029802f05fe116430686090fc2192c31282f10a82139c0c183e90621000e008851700ba009400080110a2e1f3c28f87c7144a0f3404440018002017428b8003000a00262808730800b1434001c0030002145c291851f00ba002439880050e8d002600180010a46147c02e85070e661c64397823d0546040c48d846901221fc2001c0010a2e000a002c507125e037c3e5400380ba210c35b40018022001400680010b9217342db86510ffa00c41de852b003e0d3c1e784810a1a00f414481d9057a1d743ad89bb0e9d00060068011003a24ec286800100660af400d400180220074002830b0856000c006893b0bc218cc31d86510afa05cc284800100e201d412982e1132a13640c7874b0eb61524273859112620132000c30b000a0034004801d002210ac011893b0bc218cc01f82630b6e02cc00b803b0a120a240ec865102e600d431a8607057a1d743ad804304b600040b480f50a9615343ab84f309a2138c23989ad08b1010e1858005001a002400e80110856000c49d85e10c6600fc13185b70166005c15e875d00760a240ec8651006a18ec2be82f100de02fc27484d10aca11cc1e7874e802f194426b891d002e15341d5841501d21d5a01fc005001a004400e893b001200ec28685e10c6619442db871b0a760b7c43a854b0a92283c0ec80eb082a13441d9856480130044004800d0e6a0af4055403b8022008c006850d04150036011800300120014008801d061601a401d800d007e17242e685b70ca21ff444183bd0a560d3c0cc8407079e1434240803d016603ac163806b05160d4403e850900e6180a01fc00d061600740088009000601a40218199080e00fc243804b010a0a2a025c2c7012500fe00880430616101c00681990076007400280090006008c034842b0bc218cc31a85b70ca2181c01a8173007e012c12d825300a202cc14480eb03b201ac03b835100fa14240398603000205a407a854b0a9a186c27984d109ae138c22c8617060211cc2f3407783b2178431985b7016618d4303865100ee05a407a854b0a9a1c3427984d109ae138c38984730ff607fc22c89cc80ef178431985b7016619440b98035000101ae36e835100fa16242ff40518332143403f404b80220014185842b0006007400480690076010c01f85e10c66194431d857d0b6e0bc4037804b00e213640c784e709d216541b085df079e0e32025c005061610ac001801d0022002401180690bc218ec2be86330fca1944028803b0b6e01bc0b980350c7a16040068199017e023c27484d10a12143403f80b3051203ac0ec804b00d60d4403e807305fa11d430b407380aa035442d406b8e26159423a8473063e1c1c0ff833280971b74155835100fa10e42ff403f8bc218cc2db80350c7615f43288255058e0bc4025803f09b2139a025c4bf0125010e185801d0022002400180690086121c143404380760c2c00e8011000a0024001802300d2220c31985b70a1a1afc14480b30856010c12d8253050e076444186350c0e18cc32886bb0cc21b2c000816901ea152c2a686d109e6134426b84e30dae116423983010d9100063288000808700ec185801d002200140048003004601a444186330b6e1aec28686bf0512076431d857d0ca21b14365842b05e201bc28486d5126201ac21588830c7615f431987e50ca2014436b85090daa16dc037863d0b02198436580bf011e13a426884750aca0c7c19286c906020cca006c03b061600740088009000601a400685cd0ffa0d3c021400d8006008c34c803b061600740088005001201a421585090d660d3c24386330c6a16dc32886070a1a1a74059828903b2012c12d8253001a05a407a854b0a9a1abc27984d109ae138c35a845908e60c04353400d8ca2121c354865d000301dc2bf857b0b3e18042c3800d03ce00041de80f6809700ec185801d002200140048003004601a428486b3069e18cc2db86990a1a1a7414481d90c7615f432887e5090e1a8c354842b05e224c403780510d6a012c035c07109b2063c2a484e70b22013629c895a8097197405f80ef09d100fe2f086330c7616dc2be806f017e13aa01dc30b0022002400186c10d3e066420380ab058e1bfc1a8807d0075008e001830b085600140088259007e013403584910bc218cc31f86350c7616dc32880230fc216d42c686070afa00d40b982f100de02fc04784eb041225842868073057a012a039c71b0e3a09a429d887510c6114c08084ff0b0a0e52035c0b7007f0964101800300120c2c215800500220074026806909221784319863f0c6a18ec2db865100461f842da858d0c0e15f401a817305e205fc037808f00d60824286807300fe00fc1458287080e02161a8807d0a121624301407f8d7e1bf420382b901aa04ca039c69d0a12239a037c16102c613dc141406b817e023c04e84ea80d31adc36c8199080e14340bb835100fa178c050404d8022000c0048005003a1d1c337801f092218cc31f86350ca21f842da858d0c0e143438c803f09a5000e0028011000617242e685b70ca21ff404383bd0a560f3c240801f0a1a0b2401ec7290e421284397401f8a561244004801e804719442db84d903be0622001c2c90005007e34f80c10dc1000e0088085007a021400480050006)))) (q (q (ReplayFast.packedGroup 6 0x2b2034c11100871444037402f84ba24aa00dc05f00d2092c03a801a80170c54033802f0086029400584cb012622bc44a809f067d01de04180768163095c4c140ad81f6032c48081050115014e2be87e308be014c27540a9897a0052043c5090f61006e04380fb0035028e05b808a807b00f438582cf120500f6407831b101e14443d5800d090e003401e87dd07ca0b4403886ce80f7232c0064063811222fa020c13b13ee010438582cf006b00d43d84041812e01f4031807b0e4e0a144f482bb0152086c02080a300ce054c032806d0c86022c32f817d07c5028e18b80a302b502a64f4803307fa028e207865280f7018c04b807d0a22039403d8111005501ee03d880e80c7025c03e82e505c627a4045806501461c9c28880e50056055408880628147019429482850a1200ac0518653099a103c2a1815b122602da051c111062e018e03180b6812f1d5428d82c3058901ee29482cf05860b2c38587550e4e01f4038807b056605d409c81510c86074c119827b01560ab203dc2c30eaa0b3c385807d0576086c03d808b012e05e40aa80b50fd901ee1618755059e1c2c15d821b00f501c603e80e5006e01c4018864303a602a40338137015a026411d823306d6086c115809b8136022a04cc09913d6028a056c6530cbe23a404c823280e301f40ac815f02721fb201cc071121d00de09d8038802b00dc1c4401380260054005806a806f02b4063800d0a2e02c401b88f70bc1031e2878799090e14143cf40b1800a02c202bc44500ad03160ce80568187064c02b40c1832a015a05fc40100ad02f60cc8056816f066c02b40b3880e015a058c50b0f1d01de0408076815b00143c740ab84be097404540398072025c0ac405780ae001420487a8814b087c263823880a70d74183805307190186040806080af1f0c02b80f280e701a403988a080af203402b407191ee204202bc0710f51012e02b804a803f015c00f403380ae00ca051c05708a9028602b82fa813b015c417409980ae109204bc0570709025602b83828117015c04540938626289a035c50b00d5023e00286430a16001432186310a261e6a044c5170019006e0e2801a810f166400d4085918e006a041c1ed00350206192801a80ff07cc00d4079893a006a03bc471003501d6230832a80e71184194405780ae1a5403c808301020014285874c80af01e40418081000a1d3429e851300ad01ae0028642803701ac39781670a16006a038c05d061501be289802a80d7144c00d401d80ce0072025c139009501a602f829f0206228441a81f70259018607e83b480af149c33640538bae17ba008c01100a30014356404d8a520032007c1eb001d001e0ce8006809700e41c2404387f6279201fc067005e1b1c10f8232807b12ec3d5403b85320df201cc15d0132056201bc5470a621e8a019c15d02b201941c2403193ba01b4147402b8056001435680310d9e066401984070a1a1c9c163851b00761c2a019c00500661bbc01886cf0d5a1ec414282a6806700ac00286ad00621b3c0cc8033080e00dc38580390e4e146c01dc07d0fae057c08487ec8073143401940378066001401ac2c7114900ce00680050f56145c246852b0c6a191c01586ad00621b3c0cc87b10a620b3c385828505861c9c3aa80d700fa0424321806703a6057c0aa843107ca0fdc20281370536150432f84b500ae0ad2018c005021e00b628688568057003428b800706161ab2014c0050e15008e00286ce803b038c0af401b800a1eb2006c01d0a16003400d88ee803f00b417d401d803600143d7401b8a0a006c02e801d0a020a1200dc00d00330014393401788160fec14740118a161ae2006c0050f0a09c44e24009807200dc2334005800a0024008836e801300041e9800d0012000a008c00107a60034001801b00220034001800102220e6c185801d0e621b6400b8709080e1a4403e8019004618a4033801f04be09740458381004b04dc0ad40238d2204e435282bb048e087c1c082e902b604240be806d07c61db200fc691039a019c18e82330476086c2668381062e1db200cc4070d220e0c00c819b00ca097c0ad815f02720acc07380290e3d005e001830b0022007436c84070002003439880c30d22005c37c8259058e1c54284887707a21e2c00f82f10b960f2c2d8841510661d1c1c180e1033610f200fc01d000600040068731002e1be428487c704b21a3c3bc879f022a046445b40178006003400b801b80ba002200bc2d905aa0044001800d00020444185801d0e621b643a380c310e21a9415a8509002e1c2400cc9f70d4a1a441c1807d014a23a412f862909fa10ba00bc7c705b21d1c3cf87790d221a3c39882d50df20abc12c887709160a440ec8555048a235c208808b04ca099c00c808d0715004600083d30006140404b800d8a1a000a002c3d30001000e00187970006004402e85170e62140c001801100ba1ccc16886bf059e1bf403e823d0a3e1cbc33685230e32145c398839b000a25fc39083251302187c1c18053067a0d8c19d8393014600ac10a400587a20002001c0110a2e148c00185070e8d000e00885170a3e000428387cf125e1f2c00186f903e60a6445386ab02360a640f98061041e12741e8878a8007004428b85070f9e046c28380110a2e000427687cf05a21b6412c87790d221a3c497805d09de) (ReplayFast.packedGroup 6 0x1400d8007091a14ac319865100461f7416585130e320b642168062800f00bc0088003002e001400d802d004200741e18729000e075a017c3d7002d008e00584bb00550086002881e8033144c38e4017804a003400f809d0a52002c29e8551005612ec00c848d0a2623ac00b863b0afa0964275838700ae028c011401f85a2002a00bc019005612342f086350c0e14c40db84bb047e13ec00b4019945600840058003003e00ac25d8531001a121c016851300021f74168802f07ca027c051808500310086055800a803f144c4c84019815a0e94010801f00320282014c00105b200a2016c2cf0015007602582a5003900ae05780030e5900a601c80a4803b007413d400b8052002c00187328053144c012402182b2026200fc0610131007606b8098803304e404c4017836e0252009c0490161000e001800b8a160092001c2c901320b2c163853f00f2005c3a9800b00261d2416c80030032007401981bf0049007603c8139026e18c40458061008600c200cc0790ea6019402c8073032e013c0aa80a702760d944aa400384e228341658259001614fc1648099002e0b1c03c875300ba000c01b895500be057c0bf82f10b9a1ff403d400385960b2400580030461004e04c80790ea6000c118807300dd002e29f82c90132005c16582c700f21d4c349877d00ba09c41a6835700d2020403a807d026e0b5431880610062283412c8019011a01cc00680291196000c319863f0c761ff400986510fc215f400580bf05e21f24112814f030a136405489a6803309c41648099058e14fc03c82cb069a0d5c03e863100d2005c040813700c200c4506825900ea0b543a9805d011601bc048804d00a2008400682ab0f9217440bf81308017014400540178592026429f82cb058e024c01680790056005c318806102ba007400c80790056005c318806102ba00740b6801f007a00fc021809a803f007c1d2402d859202641658093109e02fc28283d70f9d00ae07180d30c610096002801b80260b2c01d4013806a004c04c802d0f61004e04b87550f6200ac02286ef016601c439380530026017c0448083011e006c0124013812e1d543d8802b016601c4393804100f2011437780770026019c0234041812e1d54020800c80a7015402d806b0592026409c82bb008601b400d815a8057021c01583d70019011e15a82bb02ea0b24047809900fe04e40354045901e00a400685170a52021c295863f0b1a1f8401581110f56080c39382af036e011412c8029040a1fbc0ec80b4808b00a400685170a5618fc2da80b9036e18d4303858d0fc218ec33f825907b222dc4ce8045008e076402984bd016a0bc408b827909f609942ab845c816b0b5416c82910e79025e1588096815f001428987aa815b057c04c40ab8596144c01140a5809a1cc2018c08f00b600f200bc0170061028e05e8098813f036404c403f81c600fa04ec0bf0133026435f80050d9e142c1af4099800a144c36740958b62181c3238279137a08042a04093800a1ec2048c247048200f2018c0370061006604c801880e301c400c403180620062005c00b0031023e0558018810b021400c401d803a0062044c8ab003100fe01f80188107049400c4017802e0062019c033003102064f4801880ff10cc00c407d851e006203cc07d003101de32f801880eb23a400c407391760062037c09500310196032801880db08a400c4069843e0062033c4c900310186033801880bf01b400c405b839a006202ac1c1003101460ea8018809f097c00c404b83960062021c21b003100f61198018800f0184040805f00f2001c440809c8047008c34e4027890a009c02d403b807a1c9a013c7e5004d004600880510a7a213c40c4039811200e2017c0af0019000600087188053124400640278c662412011c04d0e620f4c393850b0f2e009c46886bf0f42013439883d90e420f4c0118726804f013439883d30e4e0f5c05f87f4804701f44f1813300960e94187808e8037030c0514019803200a4285884c80331bf400285130e15003e26e81e105b6274405d854c800f01e403b4001800204440158007053e006c06e80cf0c3e006407f800f01b2212200cc00700760a7c00c83ff025d001e003805f0e420f14006401b80760a7c00d80590046022c07f80c10255008e00d80550076000414f81ef004e212401181ef038208640d4402780aa017c14f80bd017e04ac1d280270632055c041834b0285006e01d829f025a05bc09880fb017a006c30f800f1091006e14f803b026202f400d81cd1091006e14f803b02de04c4062808b017a00bc4244001801a001c08880010e4e006c1e287208077001c02683c30e61008e255861e800f001c034401980b203140974007853e040c41a800705620af416082c3057e006449a879d00de064430f40198a1a1c5c027803a800f0444021829f020620d4003871b0f3a14cc03781910ce9001e14f8103106a226c4f0829505ca022c03f8073003201d4165800680330b2400c4007853e040c14a807f00e6226c17289e10116016441a807500ba001c0938023053e040c41a806f01aa01ac3a940758d7e0244480406980d21ed4287807480d301a439480930da20444227802b01b20b1c16582bd0e1a1eec3ab840d11760252049c1110592010c3944083853e278203ac0050f4d01be14f889103de)) (q (ReplayFast.packedGroup 2 0x5c42c80630e52105446940018a260002003c0170a2e001400d802b0016001c223847b0046004c06487dd059618cc31f83ed0fca163428980090e32009c26d800e8027002c1658007001614c4016802f0022008400e8028801f1f94328800f002e00ac16c890d03922374009898a800f002c00b85170056) (q (ReplayFast.packedGroup 1 0x1400d800700020084011802b091a145c295863b0afa18cc32885130fba19ac1f3800905ba0b6c1758014800309f4000400f802e0f5c00840098a62) (ReplayFast.packedGroup 0 0x12850f003e003400080050036000c00c400180160b2c00b800b001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2331741 : (runProg 6 (evenMask 217) (s2331741,get4 s2331741 0) p2331741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h28 h30 h32 h44 h56 h58 h63 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2331741 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z968,Z2368,Z3757⟩,⟨(R u71 Z327 71),(R Z1363 u28 28),(R u56 Z2652 56),Z3922⟩,⟨Z526,Z1726,(R u122 (R u121 Z2973 121) 122),Z4001⟩,⟨(R u32 Z761 32),(R u101 (R u71 Z1997 71) 101),Z3410,Z4104⟩⟩,⟨⟨(R u65 Z64 65),Z1060,(R u63 Z2401 63),Z3826⟩,⟨(R u71 Z368 71),Z1429,Z2689,Z3944⟩,⟨Z578,Z1773,(R u63 (R u57 Z3011 57) 63),Z4022⟩,⟨Z811,(R u44 Z2132 44),Z3506,Z4127⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1163 71),Z2485,Z3866⟩,⟨Z455,(R u32 (R u30 Z1503 30) 32),(R u56 Z2767 56),Z3963⟩,⟨(R Z647 u69 69),(R u37 Z1875 37),(R (R Z3179 u58 58) u64 64),Z4043⟩,⟨Z891,(R u44 Z2228 44),Z3599,Z4150⟩⟩,⟨⟨Z188,(R (R Z1233 u96 96) u120 120),Z2594,Z3897⟩,⟨Z483,(R u63 Z1568 63),(R (R Z2857 u120 120) u127 127),Z3982⟩,⟨(R u7 Z710 7),(R u37 Z1908 37),Z3323,Z4063⟩,⟨Z924,(R u101 Z2317 101),Z3661,Z924⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z996 u28 28),Z2372,Z3778⟩,⟨(R u71 Z332 71),Z1372,(R u56 Z2659 56),Z3927⟩,⟨Z538,Z1735,(R u122 (R u121 Z2977 121) 122),Z4007⟩,⟨(R u32 Z774 32),(R u56 Z2025 56),Z3439,Z4109⟩⟩,⟨⟨(R u65 Z69 65),Z1108,(R Z2434 u127 127),Z3830⟩,⟨Z387,Z1440,(R Z2699 u120 120),Z3949⟩,⟨(R Z594 u108 108),Z1814,Z3052,Z4026⟩,⟨(R (R Z859 u89 89) u113 113),(R u44 Z2175 44),Z3512,Z4133⟩⟩,⟨⟨Z160,(R u71 Z1171 71),(R u57 Z2493 57),Z3875⟩,⟨Z462,(R u32 (R u30 Z1512 30) 32),Z2788,Z3968⟩,⟨(R u30 Z664 30),(R u101 Z1890 101),(R (R u63 Z3233 63) u64 64),Z4048⟩,⟨Z897,(R u44 Z2234 44),Z3614,Z4156⟩⟩,⟨⟨Z291,(R u57 Z1248 57),Z2619,Z3902⟩,⟨Z491,(R (R Z1604 u96 96) u127 127),(R (R u56 Z2884 56) u64 64),Z3987⟩,⟨(R u7 Z723 7),(R u101 Z1936 101),Z3331,Z4085⟩,⟨Z943,Z2335,Z3670,Z943⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1020,Z2376,Z3787⟩,⟨(R u7 Z340 7),(R (R Z1389 u89 89) u123 123),(R u56 Z2665 56),Z3934⟩,⟨Z546,Z1754,(R u122 (R u121 Z2981 121) 122),Z4011⟩,⟨Z785,Z2052,Z3470,Z4115⟩⟩,⟨⟨Z88,Z1121,(R u44 Z2442 44),Z3854⟩,⟨(R u65 Z418 65),Z1447,(R u101 Z2742 101),Z3953⟩,⟨(R Z598 u108 108),(R u44 Z1836 44),(R u63 (R u57 Z3106 57) 63),Z4031⟩,⟨Z873,(R (R Z2218 u105 105) u108 108),Z3564,Z4138⟩⟩,⟨⟨Z179,Z1182,Z2547,Z3880⟩,⟨Z472,(R u32 (R u30 Z1516 30) 32),Z2806,Z3972⟩,⟨Z687,(R u101 Z1896 101),(R (R (R Z3312 u96 96) u120 120) u127 127),Z4054⟩,⟨Z906,(R u44 Z2238 44),Z3619,Z906⟩⟩,⟨⟨(R u7 Z305 7),Z1288,(R (R Z2644 u113 113) u123 123),Z3906⟩,⟨Z503,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u57 Z2922 57),Z3991⟩,⟨(R u71 Z739 71),(R u101 Z1940 101),Z3352,Z4090⟩,⟨Z950,Z2347,Z3692,Z950⟩⟩⟩,⟨⟨⟨Z35,Z1050,(R u63 Z2388 63),Z3810⟩,⟨(R u71 Z362 71),Z1422,Z2681,Z3940⟩,⟨(R u44 Z564 44),Z1761,(R u57 Z3001 57),Z4017⟩,⟨Z797,(R u57 Z2074 57),Z3495,Z4120⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1127 u94 94),Z2469,Z3861⟩,⟨Z443,(R (R Z1497 u94 94) u125 125),Z2758,Z3958⟩,⟨Z631,(R Z1866 u108 108),(R u63 (R u57 Z3117 57) 63),Z4038⟩,⟨Z880,(R u44 Z2224 44),Z3574,Z4144⟩⟩,⟨⟨Z184,(R u56 (R u32 Z1200 32) 56),(R Z2562 u58 58),Z3884⟩,⟨Z479,(R u63 (R u32 Z1560 32) 63),(R u63 (R u56 Z2815 56) 63),Z3977⟩,⟨(R Z701 u94 94),(R u101 (R Z1904 u69 69) 101),Z3318,Z4058⟩,⟨Z917,(R u44 Z2243 44),Z3645,Z917⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1312 u28 28) u58 58),(R u56 Z2648 56),Z3916⟩,⟨Z520,(R u37 (R u1 Z1678 1) 37),(R u57 Z2926 57),Z3996⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1971 7) 37),Z3385,Z4097⟩,⟨Z958,Z2361,Z3710,Z958⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z970,Z2369,Z3763⟩,⟨(R u71 Z328 71),(R Z1364 u28 28),(R u56 Z2654 56),Z3924⟩,⟨Z529,Z1729,(R u122 (R u121 Z2974 121) 122),Z4003⟩,⟨(R u32 Z764 32),(R u101 (R u71 Z1999 71) 101),Z3412,Z4105⟩⟩,⟨⟨(R u65 Z65 65),Z1064,Z2404,Z3827⟩,⟨(R u71 Z369 71),Z1430,Z2693,Z3946⟩,⟨Z580,Z1787,(R u63 (R u57 Z3012 57) 63),Z4023⟩,⟨(R u1 Z814 1),(R Z2142 u58 58),Z3508,Z4128⟩⟩,⟨⟨Z141,(R u71 Z1165 71),(R Z2486 u108 108),Z3868⟩,⟨Z456,(R u32 (R u30 Z1504 30) 32),Z2770,Z3964⟩,⟨(R Z651 u69 69),(R u37 Z1882 37),(R (R Z3208 u94 94) u125 125),Z4044⟩,⟨Z892,(R u44 Z2229 44),Z3602,Z4151⟩⟩,⟨⟨Z190,(R u57 Z1239 57),Z2615,Z3898⟩,⟨Z484,Z1590,(R u56 Z2863 56),Z3983⟩,⟨(R u7 Z713 7),(R u101 Z1932 101),Z3325,Z4080⟩,⟨Z926,(R (R Z2325 u105 105) u125 125),Z3663,Z926⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1004,Z2373,Z3780⟩,⟨(R u71 (R Z333 u69 69) 71),Z1373,(R u56 Z2660 56),Z3928⟩,⟨Z540,Z1751,(R u122 (R u121 Z2978 121) 122),Z4008⟩,⟨(R u32 Z775 32),(R u56 Z2031 56),Z3443,Z4111⟩⟩,⟨⟨(R u65 Z70 65),Z1109,Z2435,Z3832⟩,⟨(R u1 Z389 1),(R Z1442 u96 96),Z2700,Z3950⟩,⟨(R Z595 u108 108),Z1817,(R (R (R Z3074 u28 28) u58 58) u64 64),Z4027⟩,⟨Z864,Z2188,Z3515,Z4134⟩⟩,⟨⟨Z161,(R u71 Z1172 71),(R u57 Z2497 57),Z3876⟩,⟨Z467,(R u32 (R u30 Z1513 30) 32),Z2798,Z3969⟩,⟨(R u30 Z668 30),(R u101 Z1891 101),(R (R u63 Z3234 63) u64 64),Z4051⟩,⟨Z901,(R u44 Z2235 44),Z3615,Z4159⟩⟩,⟨⟨Z292,(R u57 Z1250 57),Z2630,Z3903⟩,⟨Z493,(R u32 (R u30 Z1608 30) 32),(R (R u56 Z2885 56) u64 64),Z3988⟩,⟨Z728,(R u101 Z1937 101),Z3333,Z4086⟩,⟨Z945,Z2341,Z3689,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1021,Z2380,Z3789⟩,⟨(R u7 Z341 7),(R (R Z1390 u89 89) u123 123),(R u56 Z2666 56),Z3935⟩,⟨Z551,Z1756,(R u122 (R u121 Z2982 121) 122),Z4012⟩,⟨Z788,Z2055,Z3471,Z4117⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1123 u94 94),Z2444,Z3858⟩,⟨(R u65 Z424 65),Z1487,(R (R Z2748 u113 113) u125 125),Z3954⟩,⟨(R Z623 u5 5),Z1841,(R u57 Z3110 57),Z4032⟩,⟨Z877,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3568,Z4140⟩⟩,⟨⟨Z180,(R u56 (R u32 Z1191 32) 56),Z2548,Z3881⟩,⟨Z473,(R u30 Z1525 30),(R u56 Z2807 56),Z3973⟩,⟨Z696,(R u101 Z1898 101),(R (R (R Z3314 u96 96) u120 120) u127 127),Z4055⟩,⟨Z907,(R u44 Z2239 44),Z3620,Z907⟩⟩,⟨⟨(R u7 Z311 7),(R u30 Z1293 30),(R Z2645 u123 123),Z3907⟩,⟨Z509,(R u37 (R u1 Z1666 1) 37),(R u57 Z2923 57),Z3992⟩,⟨(R u71 Z742 71),Z1957,Z3353,Z4091⟩,⟨Z952,Z2353,Z3696,Z952⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1051,(R u63 Z2392 63),Z3811⟩,⟨(R u71 Z365 71),Z1423,Z2682,Z3941⟩,⟨(R Z567 u28 28),Z1762,(R u57 Z3002 57),Z4018⟩,⟨Z799,Z2117,Z3500,Z4121⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1128 u94 94),Z2481,Z3862⟩,⟨Z444,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u56 Z2764 56),Z3960⟩,⟨Z635,(R Z1868 u108 108),(R u63 (R u57 Z3118 57) 63),Z4040⟩,⟨Z882,(R u44 Z2225 44),Z3575,Z4145⟩⟩,⟨⟨Z185,(R u56 (R u32 Z1202 32) 56),(R Z2563 u58 58),Z3886⟩,⟨Z480,(R u63 (R u32 Z1562 32) 63),(R u63 Z2817 63),Z3978⟩,⟨(R Z702 u94 94),Z1905,Z3319,Z4059⟩,⟨Z918,Z2276,Z3649,Z918⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1335 u89 89) u94 94),Z2649,Z3918⟩,⟨Z522,(R u101 (R u65 Z1692 65) 101),(R u57 Z2927 57),Z3997⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1973 7) 37),Z3386,Z4098⟩,⟨Z961,Z2362,Z3742,Z961⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z992 u28 28),Z2370,Z3775⟩,⟨(R u71 Z330 71),(R Z1365 u28 28),Z2656,Z3925⟩,⟨Z531,Z1732,(R u122 (R u121 Z2975 121) 122),Z4004⟩,⟨(R u32 Z768 32),(R u101 (R u71 Z2000 71) 101),Z3424,Z4106⟩⟩,⟨⟨(R u65 Z66 65),Z1076,Z2415,Z3828⟩,⟨(R u71 Z370 71),Z1434,(R Z2695 u120 120),Z3947⟩,⟨Z583,Z1799,(R u57 Z3014 57),Z4024⟩,⟨(R u65 Z840 65),(R (R Z2165 u105 105) u108 108),Z3509,Z4129⟩⟩,⟨⟨Z155,(R u71 Z1167 71),(R Z2487 u108 108),Z3873⟩,⟨Z458,(R u30 Z1510 30),Z2778,Z3966⟩,⟨Z652,(R u37 (R Z1888 u5 5) 37),(R u63 Z3225 63),Z4045⟩,⟨Z894,(R u44 Z2231 44),Z3604,Z4153⟩⟩,⟨⟨Z287,(R u57 Z1244 57),Z2616,Z3899⟩,⟨Z485,Z1591,(R (R u56 Z2880 56) u64 64),Z3985⟩,⟨(R u7 Z714 7),(R u101 Z1933 101),Z3327,Z4082⟩,⟨Z938,Z2329,Z3665,Z938⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1017,Z2374,Z3783⟩,⟨Z334,Z1375,Z2662,Z3930⟩,⟨Z541,Z1752,(R u122 (R u121 Z2979 121) 122),Z4009⟩,⟨(R u32 Z777 32),Z2033,Z3460,Z4112⟩⟩,⟨⟨(R u65 Z71 65),Z1112,(R u44 Z2436 44),Z3833⟩,⟨Z410,(R Z1445 u96 96),Z2722,Z3951⟩,⟨(R Z596 u108 108),Z1818,(R u122 Z3089 122),Z4028⟩,⟨Z866,Z2214,Z3519,Z4135⟩⟩,⟨⟨Z163,(R u71 Z1174 71),(R u57 Z2499 57),Z3877⟩,⟨Z469,(R u32 (R u30 Z1514 30) 32),Z2799,Z3970⟩,⟨Z683,(R u101 Z1892 101),(R (R u63 Z3235 63) u64 64),Z4052⟩,⟨Z902,(R u44 Z2236 44),Z3616,Z4160⟩⟩,⟨⟨Z293,(R u57 Z1251 57),(R (R Z2641 u113 113) u123 123),Z3904⟩,⟨Z496,(R u32 (R u30 Z1609 30) 32),(R u57 Z2919 57),Z3989⟩,⟨(R u71 Z733 71),(R u101 Z1938 101),Z3335,Z4088⟩,⟨Z947,Z2343,Z3690,Z947⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1022,Z2382,Z3792⟩,⟨(R u7 Z343 7),(R (R Z1391 u89 89) u123 123),Z2676,Z3936⟩,⟨(R u44 Z553 44),Z1758,(R u122 Z2998 122),Z4014⟩,⟨Z791,(R u57 Z2067 57),Z3472,Z4118⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1124 u94 94),Z2450,Z3859⟩,⟨(R (R Z436 u89 89) u105 105),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2753,Z3955⟩,⟨Z626,Z1850,(R u57 Z3111 57),Z4034⟩,⟨Z878,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3570,Z4141⟩⟩,⟨⟨Z181,(R u56 (R u32 Z1197 32) 56),Z2551,Z3882⟩,⟨Z477,Z1553,(R u63 (R u56 Z2808 56) 63),Z3974⟩,⟨(R Z699 u94 94),(R u101 Z1899 101),(R (R (R Z3315 u96 96) u120 120) u127 127),Z4056⟩,⟨Z909,(R u44 Z2240 44),Z3632,Z909⟩⟩,⟨⟨(R u7 Z314 7),(R u30 Z1294 30),(R (R Z2646 u113 113) u123 123),Z3908⟩,⟨Z512,(R u37 (R u1 Z1672 1) 37),(R u57 Z2924 57),Z3993⟩,⟨(R u71 Z745 71),Z1958,Z3382,Z4092⟩,⟨Z954,Z2358,Z3707,Z954⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1054,(R u63 Z2394 63),Z3816⟩,⟨(R u71 Z366 71),Z1424,Z2683,Z3942⟩,⟨Z574,Z1763,(R u57 Z3003 57),Z4020⟩,⟨Z802,Z2126,Z3501,Z4123⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1148 7),(R Z2483 u108 108),Z3863⟩,⟨Z447,(R u32 (R u30 Z1501 30) 32),(R u56 Z2765 56),Z3961⟩,⟨Z637,(R Z1869 u108 108),Z3158,Z4041⟩,⟨Z884,(R u44 Z2226 44),Z3577,Z4147⟩⟩,⟨⟨Z186,Z1209,(R Z2565 u58 58),Z3895⟩,⟨Z481,(R u63 (R u32 Z1563 32) 63),(R u63 Z2824 63),Z3980⟩,⟨(R Z703 u94 94),(R u37 Z1906 37),Z3321,Z4060⟩,⟨Z919,(R u37 Z2278 37),Z3651,Z919⟩⟩,⟨⟨(R u71 Z321 71),Z1341,Z2650,Z3920⟩,⟨Z523,(R u101 (R u65 Z1698 65) 101),(R u57 Z2928 57),Z3999⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1974 7) 37),Z3388,Z4099⟩,⟨Z964,Z2365,Z3752,Z964⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z995 u28 28),Z2371,Z3776⟩,⟨(R u71 Z331 71),(R Z1366 u28 28),(R u56 Z2658 56),Z3926⟩,⟨Z535,Z1734,(R u122 (R u121 Z2976 121) 122),Z4005⟩,⟨(R u32 Z772 32),Z2011,Z3427,Z4107⟩⟩,⟨⟨(R u65 Z68 65),(R u30 Z1094 30),(R Z2432 u127 127),Z3829⟩,⟨Z386,Z1435,(R Z2696 u120 120),Z3948⟩,⟨Z593,Z1813,(R u57 Z3015 57),Z4025⟩,⟨(R u65 Z849 65),Z2170,Z3510,Z4132⟩⟩,⟨⟨Z158,(R u71 Z1169 71),(R u57 Z2490 57),Z3874⟩,⟨Z460,(R u32 (R u30 Z1511 30) 32),Z2786,Z3967⟩,⟨(R u30 Z662 30),(R u101 Z1889 101),(R (R u63 Z3232 63) u64 64),Z4047⟩,⟨Z895,(R u44 Z2233 44),Z3613,Z4155⟩⟩,⟨⟨Z290,(R u57 Z1245 57),Z2618,Z3900⟩,⟨Z490,(R (R Z1603 u96 96) u127 127),(R (R u56 Z2881 56) u64 64),Z3986⟩,⟨(R u7 Z722 7),(R u101 Z1934 101),Z3328,Z4084⟩,⟨Z940,Z2332,Z3668,Z940⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1018,Z2375,Z3784⟩,⟨(R u7 Z339 7),(R Z1388 u89 89),(R u56 Z2664 56),Z3933⟩,⟨Z545,Z1753,(R u122 (R u121 Z2980 121) 122),Z4010⟩,⟨Z780,Z2048,Z3469,Z4114⟩⟩,⟨⟨Z87,Z1115,(R u44 Z2440 44),Z3835⟩,⟨(R u65 Z415 65),(R Z1446 u96 96),(R u101 Z2729 101),Z3952⟩,⟨(R Z597 u108 108),Z1831,(R (R Z3103 u108 108) u123 123),Z4029⟩,⟨Z868,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3563,Z4137⟩⟩,⟨⟨Z178,(R u71 Z1175 71),Z2541,Z3879⟩,⟨Z470,(R u32 (R u30 Z1515 30) 32),(R Z2800 u120 120),Z3971⟩,⟨Z685,(R u101 Z1895 101),(R (R u63 Z3236 63) u64 64),Z4053⟩,⟨Z904,(R u44 Z2237 44),Z3617,Z4165⟩⟩,⟨⟨(R u7 Z304 7),(R u57 Z1254 57),(R (R Z2642 u113 113) u123 123),Z3905⟩,⟨Z499,(R u32 (R u30 Z1620 30) 32),(R u57 Z2920 57),Z3990⟩,⟨(R u71 Z736 71),(R u101 Z1939 101),Z3339,Z4089⟩,⟨Z948,Z2346,Z3691,Z948⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1044 u5 5),(R u63 Z2385 63),Z3801⟩,⟨(R u71 Z361 71),(R (R Z1393 u89 89) u123 123),Z2677,Z3939⟩,⟨Z557,Z1759,(R u63 (R u57 Z3000 57) 63),Z4015⟩,⟨Z795,(R u57 Z2070 57),Z3475,Z4119⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1126 u94 94),(R u44 Z2453 44),Z3860⟩,⟨Z440,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u56 Z2754 56),Z3957⟩,⟨Z628,(R Z1865 u108 108),(R u63 (R u57 Z3116 57) 63),Z4037⟩,⟨Z879,(R (R Z2222 u105 105) u123 123),Z3572,Z4142⟩⟩,⟨⟨Z182,(R u32 Z1199 32),Z2560,Z3883⟩,⟨Z478,(R u63 (R u32 Z1557 32) 63),(R u63 (R u56 Z2811 56) 63),Z3975⟩,⟨Z700,(R u101 Z1901 101),Z3317,Z4057⟩,⟨Z915,(R u44 Z2242 44),Z3635,Z915⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u30 Z1305 30),Z2647,Z3912⟩,⟨Z515,(R u37 (R u1 Z1677 1) 37),(R u57 Z2925 57),Z3994⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1962 7) 37),Z3384,Z4094⟩,⟨Z956,Z2359,Z3708,Z956⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1058,(R u63 Z2398 63),Z3823⟩,⟨(R u71 Z367 71),Z1428,Z2687,Z3943⟩,⟨Z575,Z1765,(R u63 (R u57 Z3010 57) 63),Z4021⟩,⟨(R Z808 u96 96),(R u44 Z2128 44),Z3505,Z4126⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1161 71),(R Z2484 u108 108),Z3864⟩,⟨Z450,(R u32 (R u30 Z1502 30) 32),(R u56 Z2766 56),Z3962⟩,⟨Z641,(R Z1870 u108 108),(R u30 Z3178 30),Z4042⟩,⟨Z885,(R u44 Z2227 44),Z3579,Z4148⟩⟩,⟨⟨Z187,Z1220,(R Z2567 u58 58),Z3896⟩,⟨Z482,(R u63 Z1566 63),(R (R Z2856 u120 120) u127 127),Z3981⟩,⟨(R Z704 u94 94),(R u37 Z1907 37),Z3322,Z4062⟩,⟨Z922,(R u101 Z2311 101),Z3658,Z922⟩⟩,⟨⟨(R u71 Z322 71),(R Z1362 u28 28),Z2651,Z3921⟩,⟨Z525,Z1712,(R (R u57 Z2929 57) u58 58),Z4000⟩,⟨Z758,(R u101 (R u71 Z1988 71) 101),Z3390,Z4100⟩,⟨Z966,Z2367,Z3756,Z966⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2331741 ok2331741)
