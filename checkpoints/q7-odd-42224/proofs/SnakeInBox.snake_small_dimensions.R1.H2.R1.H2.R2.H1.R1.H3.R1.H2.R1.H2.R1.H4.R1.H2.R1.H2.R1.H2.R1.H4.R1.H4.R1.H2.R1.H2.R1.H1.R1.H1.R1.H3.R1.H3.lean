import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2483658 : Store4 := (node (node (node (node (node (lf 1204357) (lf 106114751766673) (lf 1153045214564942032) (lf 117657945423896)) (node (lf 117108257235077) (lf 1126002723126591642) (lf 68727060930661) (lf 139650191573046)) (node (lf 106113677910169) (lf 15436677319) (lf 2007251) (lf 106113677910169)) (node (lf 97318121824393) (lf 6510272585) (lf 141304359002353) (lf 97318121824393))) (node (node (lf 92919001325701) (lf 12550856883) (lf 23891583012) (lf 94569274638376)) (node (lf 118208171548823) (lf 69823350956087) (lf 130307497500845) (lf 138551351017536)) (node (lf 15235063971) (lf 1925339) (lf 16443547861) (lf 15235063971)) (node (lf 102815948431523) (lf 16846135515) (lf 3162383) (lf 102815948431523))) (node (node (lf 918828892453707908) (lf 855784546461073558) (lf 196819964190758) (lf 100067101294636)) (node (lf 87971199090824) (lf 140200551866543) (lf 131407411994799) (lf 138551887888456)) (node (lf 125905692598437) (lf 132506252353737) (lf 16980599003) (lf 125905692598437)) (node (lf 1062946280693907620) (lf 139103322218709) (lf 3424613) (lf 1062946280693907620))) (node (node (lf 10134659219) (lf 4362510361) (lf 132506789388457) (lf 125356405981236)) (node (lf 990879889489035404) (lf 1153027620231053472) (lf 132507191877809) (lf 139653010145376)) (node (lf 100617059377319) (lf 1098999269653364932) (lf 1153060609606910172) (lf 100617059377319)) (node (lf 8781505959783715651750) (lf 123710025195735) (lf 3473789) (lf 8781505959783715651750)))) (node (node (node (lf 10000343173) (lf 132504104607913) (lf 1153045214564843680) (lf 131951596797976)) (node (lf 117110136348821) (lf 68723570860085) (lf 132507057873125) (lf 117660227125306)) (node (lf 106113677893785) (lf 128107132035271) (lf 2023635) (lf 106113677893785)) (node (lf 128104447385737) (lf 712729) (lf 141304358904001) (lf 128104447385737))) (node (node (lf 110511187435657) (lf 12550824083) (lf 130307766132933) (lf 105564391079976)) (node (lf 819742003801809042) (lf 106115691405495) (lf 9298240007368015970476) (lf 1753174)) (node (lf 1351717) (lf 15906513101) (lf 17114783975) (lf 1351717)) (node (lf 837765199746654370) (lf 14967070875) (lf 3178801) (lf 837765199746654370))) (node (node (lf 1433759) (lf 1107989974220062870) (lf 9076870068535266394278) (lf 109962706092076)) (node (lf 102814874558611) (lf 7084410014100092207262) (lf 1144046262788374702) (lf 125358553464916)) (node (lf 99517413499013) (lf 1080978823225868432) (lf 17114816699) (lf 99517413499013)) (node (lf 1062946280693858444) (lf 139103322218653) (lf 3424615) (lf 1062946280693858444))) (node (node (lf 1220629) (lf 4362412057) (lf 1049465172316979368) (lf 139650057355316)) (node (lf 10805829783) (lf 125907840344261) (lf 141303419347153) (lf 139653278580836)) (node (lf 127005875298467) (lf 9003002017000365523092) (lf 1720444884832075870) (lf 127005875298467)) (node (lf 62126769446957) (lf 140202833862815) (lf 3408255) (lf 62126769446957)))) (node (node (node (lf 11074117765) (lf 8855301943827497287824) (lf 15369789603) (lf 100066027552796)) (node (lf 7822230220957885309074) (lf 68723839311925) (lf 130307900350637) (lf 1572928)) (node (lf 123708011454621) (lf 1044949476249747652) (lf 2056371) (lf 123708011454621)) (node (lf 8560081976655523119240) (lf 696393) (lf 141304224555201) (lf 8560081976655523119240))) (node (node (lf 900803498022609028) (lf 134152566751396) (lf 8707908163813707907236) (lf 117659019165736)) (node (lf 88520954929301) (lf 106115691372719) (lf 69826572574767) (lf 1966192)) (node (lf 95119098552483) (lf 15906611405) (lf 16577781943) (lf 95119098552483)) (node (lf 1417261) (lf 68725987057693) (lf 3359035) (lf 1417261))) (node (node (lf 11879456909) (lf 450613) (lf 9076870067985174806694) (lf 138550008840236)) (node (lf 1286173) (lf 1581121) (lf 1657386792662171728) (lf 123159664394326)) (node (lf 8412526040113757855906) (lf 14295916691) (lf 1711436586065690716) (lf 8412526040113757855906)) (node (lf 12819243183) (lf 9298167940976811344076) (lf 3482023) (lf 12819243183))) (node (node (lf 117108257235091) (lf 94905178124558541550665770) (lf 15906726115) (lf 109963377180726)) (node (lf 12819095707) (lf 125907571875973) (lf 9445818464107210014896) (lf 12819095707)) (node (lf 1035927981531660455) (lf 1108007568553951430) (lf 141304358887615) (lf 1035927981531660455)) (node (lf 106114751783085) (lf 1144036915530088606) (lf 94568200896536) (lf 106114751783085)))) (node (node (node (lf 13221798021) (lf 12282405043) (lf 1876069) (lf 117658213859356)) (node (lf 87421443301523) (lf 68723570810909) (lf 132507057823917) (lf 123158187999296)) (node (lf 123708011454609) (lf 1044949476249747592) (lf 9224480056518695862450) (lf 123708011454609)) (node (lf 1400875) (lf 794649) (lf 1157563658807279808) (lf 1400875))) (node (node (lf 95118293049477) (lf 134152566636692) (lf 1892455) (lf 131952670539816)) (node (lf 720660063086346376) (lf 140200686117023) (lf 140203907735783) (lf 117661166649416)) (node (lf 125905692565667) (lf 1712209) (lf 8389615675) (lf 125905692565667)) (node (lf 97318390292645) (lf 123709890977949) (lf 3424597) (lf 97318390292645))) (node (node (lf 11879587985) (lf 3691323417) (lf 132506789404873) (lf 1474612)) (node (lf 720662262378037388) (lf 141300197744817) (lf 132507192107241) (lf 139652339056726)) (node (lf 1368103) (lf 1744981) (lf 1711436585126035516) (lf 1368103)) (node (lf 16040452267) (lf 9298154428528259072156) (lf 3375485) (lf 16040452267))) (node (node (lf 86321931657349) (lf 855786745484361882) (lf 16846282987) (lf 125356540198966)) (node (lf 14966841503) (lf 1026932878649892996) (lf 24831279154) (lf 14966841503)) (node (lf 3288670247) (lf 1108007568553853078) (lf 9445881521099733975230) (lf 3288670247)) (node (lf 132504104607919) (lf 123710025212065) (lf 105563317338136) (lf 132504104607919))))) (node (node (node (node (lf 1335429) (lf 132504104607917) (lf 1013431976714698912) (lf 123155503644696)) (node (lf 117110136316053) (lf 35738222026797) (lf 62129722662957) (lf 105565599039546)) (node (lf 123705863954585) (lf 15436792007) (lf 2007219) (lf 123705863954585)) (node (lf 128104447402121) (lf 794711) (lf 141304359002337) (lf 128104447402121))) (node (node (lf 110511187370117) (lf 12282388643) (lf 195720318328868) (lf 98967321215016)) (node (lf 118209782161559) (lf 69823216705591) (lf 139104127393965) (lf 139650862661696)) (node (lf 11476983971) (lf 15705260236) (lf 16443547829) (lf 11476983971)) (node (lf 129204227498147) (lf 14832853147) (lf 3326223) (lf 129204227498147))) (node (node (lf 148437157003280) (lf 1107989974220161190) (lf 131407277777095) (lf 102266124582956)) (node (lf 1269787) (lf 140200551866527) (lf 140203773485231) (lf 139651399532616)) (node (lf 99517145063557) (lf 123709085524113) (lf 16980598971) (lf 99517145063557)) (node (lf 8707655931444491223180) (lf 123709890928797) (lf 3457381) (lf 8707655931444491223180))) (node (node (lf 10403094675) (lf 532533) (lf 128108474212521) (lf 126455917625396)) (node (lf 6375596059) (lf 1153027620231053472) (lf 141303419347177) (lf 126459138850916)) (node (lf 127005338443943) (lf 990909030104334484) (lf 1139548161054703836) (lf 127005338443943)) (node (lf 1450033) (lf 140202833862875) (lf 3539325) (lf 1450033)))) (node (node (node (lf 11074084997) (lf 132503030800529) (lf 1153045214430625952) (lf 138548666662936)) (node (lf 117110136283269) (lf 33539064438813) (lf 139104396091627) (lf 125356808634426)) (node (lf 123705863938201) (lf 128106595147913) (lf 2023603) (lf 123705863938201)) (node (lf 128104984289417) (lf 6510256201) (lf 141304358772929) (lf 128104984289417))) (node (node (lf 110512261177481) (lf 1482805) (lf 134705543946405) (lf 1376296)) (node (lf 963857191877664914) (lf 106115691405487) (lf 9298226494919463764140) (lf 1835104)) (node (lf 55528357437477) (lf 14832738501) (lf 17114783959) (lf 55528357437477)) (node (lf 1053937981860438178) (lf 14698569883) (lf 3424565) (lf 1053937981860438178))) (node (node (lf 11678236816) (lf 4362526773) (lf 8781695141208057757862) (lf 116559775957036)) (node (lf 120409073885339) (lf 9371810785588751483038) (lf 1144046262788341934) (lf 131955623329876)) (node (lf 125906229502117) (lf 1080987069898653840) (lf 16846250171) (lf 125906229502117)) (node (lf 7449468971) (lf 139103053717709) (lf 3375473) (lf 7449468971))) (node (node (lf 46732801187861) (lf 532521) (lf 1080992019110232232) (lf 102266795671606)) (node (lf 12819112095) (lf 112713432342661) (lf 141303419347121) (lf 138554572243056)) (node (lf 127005875364007) (lf 1098999269653250196) (lf 1720444884832075838) (lf 127005875364007)) (node (lf 62126769446953) (lf 140202699612375) (lf 3441023) (lf 62126769446953)))) (node (node (node (lf 13221601413) (lf 3691421747) (lf 15772475619) (lf 102265050841116)) (node (lf 7822230218758660702340) (lf 68723839311917) (lf 139104127639725) (lf 109964048269376)) (node (lf 106113677861009) (lf 936859236700815496) (lf 1859795) (lf 106113677861009)) (node (lf 1044928033423917192) (lf 5704851481) (lf 141303419248833) (lf 1044928033423917192))) (node (node (lf 900812294115631236) (lf 134152566751380) (lf 9003056068993060733092) (lf 123156577386536)) (node (lf 84122774184073) (lf 106115691372703) (lf 132507192090855) (lf 2064508)) (node (lf 99517145063587) (lf 14832738445) (lf 16577650871) (lf 99517145063587)) (node (lf 33538393350181) (lf 68725718556701) (lf 3391803) (lf 33538393350181))) (node (node (lf 10805715081) (lf 4362526761) (lf 132506789404901) (lf 100067638165556)) (node (lf 121506840682651) (lf 4362592317) (lf 1657386792662171696) (lf 125358687682646)) (node (lf 8412490009117514285188) (lf 14698602707) (lf 1711436586065690684) (lf 8412490009117514285188)) (node (lf 16040468655) (lf 8265136760400524181660) (lf 3359091) (lf 16040468655))) (node (node (lf 99516339626131) (lf 94905178124558541550665754) (lf 16846266603) (lf 116560447045686)) (node (lf 14966579355) (lf 125908377247941) (lf 9445818464107209818288) (lf 14966579355)) (node (lf 1035927981531652258) (lf 999917328870719638) (lf 141304358756543) (lf 1035927981531652258)) (node (lf 132503030849709) (lf 1843297) (lf 98966247473176) (lf 132503030849709)))) (node (node (node (lf 7231862348606289805445) (lf 12550840499) (lf 23891640421) (lf 123155772080156)) (node (lf 100615582834835) (lf 68723570745373) (lf 139104396091597) (lf 125357211287616)) (node (lf 11208532131) (lf 1044949476249731208) (lf 16980549861) (lf 11208532131)) (node (lf 163830319906859) (lf 598041) (lf 3416479) (lf 163830319906859))) (node (node (lf 112711552966797) (lf 1499191) (lf 24025874535) (lf 138549740404776)) (node (lf 87971199107220) (lf 105015911309487) (lf 132507192058031) (lf 123158724870216)) (node (lf 125906229436579) (lf 123709085556937) (lf 8523833403) (lf 125906229436579)) (node (lf 130304007577765) (lf 139103053766869) (lf 3342687) (lf 130304007577765))) (node (node (lf 14027071633) (lf 450601) (lf 132506789404841) (lf 109963242962996)) (node (lf 990879889489084564) (lf 106115624206496) (lf 141303419363565) (lf 126458870415456)) (node (lf 96218610196643) (lf 186923151433748) (lf 9445872513900345131228) (lf 96218610196643)) (node (lf 12819226791) (lf 9298167940976408625308) (lf 3391869) (lf 12819226791))) (node (node (lf 99516339658901) (lf 1126004372998078634) (lf 16040943787) (lf 126456051843126)) (node (lf 8191210140627843104918) (lf 1026937276964839556) (lf 2023669) (lf 8191210140627843104918)) (node (lf 3288670245) (lf 6510272597) (lf 9445881521099197104318) (lf 3288670245)) (node (lf 106114751766697) (lf 141302345474257) (lf 1245208) (lf 106114751766697))))) (node (node (node (node (lf 1335443) (lf 132503030833297) (lf 1153045214564941984) (lf 125354526933016)) (node (lf 99516339626117) (lf 68723839311931) (lf 68727060930605) (lf 1523770)) (node (lf 123708011454623) (lf 1646665) (lf 2056439) (lf 123708011454623)) (node (lf 97318121808009) (lf 6510272537) (lf 141304359002305) (lf 97318121808009))) (node (node (lf 110512261111941) (lf 12282388627) (lf 125909316706469) (lf 100066832859176)) (node (lf 118209782145171) (lf 69823216705583) (lf 9298240007368016167116) (lf 1638472)) (node (lf 12013854883) (lf 14027432133) (lf 16443416757) (lf 12013854883)) (node (lf 129204361715875) (lf 14967070931) (lf 3326251) (lf 129204361715875))) (node (node (lf 1302673) (lf 1107989974220161174) (lf 131407143297191) (lf 105564659515436)) (node (lf 32437673631771) (lf 140200551833775) (lf 1144046262788374758) (lf 117661971955796)) (node (lf 125906229469349) (lf 132505178546321) (lf 17114816747) (lf 125906229469349)) (node (lf 1062946280693907596) (lf 139103322218701) (lf 3359079) (lf 1062946280693907596))) (node (node (lf 10403111059) (lf 434217) (lf 132506789159081) (lf 131953475846196)) (node (lf 6375858207) (lf 140750441808032) (lf 132507057856721) (lf 131956697071716)) (node (lf 127005875314855) (lf 1098999269653364884) (lf 1153060609204256988) (lf 127005875314855)) (node (lf 62125695688749) (lf 140202833862871) (lf 3359103) (lf 62125695688749)))) (node (node (node (lf 13221568645) (lf 132504104607889) (lf 15504023779) (lf 139648178307096)) (node (lf 6641530511650192507012) (lf 68723570860077) (lf 132507057873069) (lf 138550948364346)) (node (lf 106113677893777) (lf 128107132035269) (lf 2056419) (lf 106113677893777)) (node (lf 792726454291169416) (lf 794709) (lf 141304224686305) (lf 792726454291169416))) (node (node (lf 110512261243017) (lf 11363464594523139899412) (lf 9003074085041039229124) (lf 109962437656616)) (node (lf 963870386419851410) (lf 106115691405471) (lf 1957999) (lf 1867876)) (node (lf 55528894308389) (lf 15906480325) (lf 17114783927) (lf 55528894308389)) (node (lf 1053944579064430763) (lf 16846119067) (lf 3473717) (lf 1053944579064430763))) (node (node (lf 5436219409) (lf 3691421737) (lf 9076843046387410583718) (lf 117659287601196)) (node (lf 981871590655615122) (lf 9371810785588483047582) (lf 1144045712696983726) (lf 138552693194836)) (node (lf 125905692565637) (lf 14430150867) (lf 16846119099) (lf 125905692565637)) (node (lf 11879702699) (lf 121510330736797) (lf 3408241) (lf 11879702699))) (node (node (lf 86321931657363) (lf 532505) (lf 1080992018976014504) (lf 105565330604086)) (node (lf 14966595743) (lf 125908377215173) (lf 132507057660081) (lf 14966595743)) (node (lf 819750800968704162) (lf 1761367) (lf 1720444884831944766) (lf 819750800968704162)) (node (lf 91880723694654925561987088) (lf 1008928926708973726) (lf 85772107743256) (lf 91880723694654925561987088)))) (node (node (node (lf 11074183301) (lf 3959857203) (lf 15504007331) (lf 1277980)) (node (lf 7822230220957683957892) (lf 68723839311901) (lf 139104396091621) (lf 116561118134336)) (node (lf 123705863905425) (lf 8560226109437932765320) (lf 1859763) (lf 123705863905425)) (node (lf 1044931881915957384) (lf 696345) (lf 1157564759124345056) (lf 1044931881915957384))) (node (node (lf 95117487743109) (lf 1098977826827436180) (lf 9003074083391570215076) (lf 125355600674856)) (node (lf 88520954929289) (lf 140200686117047) (lf 140203907735787) (lf 2080894)) (node (lf 125905424130211) (lf 15906480269) (lf 2056315) (lf 125905424130211)) (node (lf 59927477723173) (lf 123709890978005) (lf 3350935) (lf 59927477723173))) (node (node (lf 11879456905) (lf 4362526745) (lf 128108608659657) (lf 102266661453876)) (node (lf 121506572230805) (lf 4362592305) (lf 1657386792661942320) (lf 131955757547606)) (node (lf 8412526040113556504708) (lf 14430134419) (lf 1711436586065559612) (lf 8412526040113556504708)) (node (lf 11745452199) (lf 9298167940976811344028) (lf 3449251) (lf 11745452199))) (node (node (lf 117108525670547) (lf 94905178124557991190806554) (lf 15906726059) (lf 117659958689846)) (node (lf 12819095703) (lf 125908377182341) (lf 9445818464106941382832) (lf 12819095703)) (node (lf 1384489) (lf 1108007568553951382) (lf 9445881521099734106334) (lf 1384489)) (node (lf 106114751783081) (lf 123710025212113) (lf 100065759117336) (lf 106114751783081)))) (node (node (node (lf 84122371432581) (lf 12148170915) (lf 195720318328868) (lf 125354795368476)) (node (lf 118207768879251) (lf 1564735) (lf 132507057627309) (lf 126456722931776)) (node (lf 11476967587) (lf 1794253) (lf 16980549845) (lf 11476967587)) (node (lf 96218878664867) (lf 14967087323) (lf 3449251) (lf 96218878664867))) (node (node (lf 918828891648401540) (lf 105015642841255) (lf 196819964190758) (lf 139649252048936)) (node (lf 84122707067016) (lf 105015911309471) (lf 140203907735727) (lf 125357748158536)) (node (lf 99517413531813) (lf 132505178579145) (lf 17114833147) (lf 99517413531813)) (node (lf 130303739076749) (lf 121510733455517) (lf 3375461) (lf 130303739076749))) (node (node (lf 14027202705) (lf 450585) (lf 128108608430249) (lf 116560312827956)) (node (lf 990879889489084556) (lf 140750441922736) (lf 132507192107217) (lf 131956428636256)) (node (lf 100616656707747) (lf 121510330785941) (lf 1153060609606975724) (lf 100616656707747)) (node (lf 16040452263) (lf 1826911) (lf 3416479) (lf 16040452263))) (node (node (lf 117108525703317) (lf 1126004372998078618) (lf 9224444023324234498218) (lf 131953610063926)) (node (lf 106113677910173) (lf 127008023060679) (lf 2056437) (lf 106113677910173)) (node (lf 92919941079177) (lf 712789) (lf 9445881518900173848766) (lf 92919941079177)) (node (lf 97318390276241) (lf 123709890896033) (lf 109961363914776) (lf 97318390276241))))) (node (node (node (node (lf 10872832132) (lf 106114751733905) (lf 9445746397716005126304) (lf 126454038577176)) (node (lf 117108525670533) (lf 33539064504365) (lf 68726792429613) (lf 109963645616186)) (node (lf 88521223381137) (lf 128106595147973) (lf 2023651) (lf 88521223381137)) (node (lf 128104984289445) (lf 712777) (lf 141304358904033) (lf 128104984289445))) (node (node (lf 92919001391241) (lf 12550824099) (lf 134706081112293) (lf 102265856147496)) (node (lf 118209782210711) (lf 69823216705567) (lf 8855504637150434525356) (lf 1736788)) (node (lf 8338730055520019054755) (lf 14832771277) (lf 1135041811574325428) (lf 8338730055520019054755)) (node (lf 129205167055019) (lf 16846151899) (lf 3457325) (lf 129205167055019))) (node (node (lf 1433745) (lf 1107986125593821334) (lf 9076870068535266394310) (lf 1409068)) (node (lf 102815008792731) (lf 140200551833759) (lf 1080995317913796782) (lf 123159530176596)) (node (lf 125905424130181) (lf 132506252353681) (lf 17114816731) (lf 125905424130181)) (node (lf 1062944631225090188) (lf 123709890863261) (lf 3408231) (lf 1062944631225090188))) (node (node (lf 7748434236364146507923) (lf 434201) (lf 1080992019110461640) (lf 138550545711156)) (node (lf 10805829787) (lf 117111747322053) (lf 132507057856689) (lf 138553766936676)) (node (lf 100617059360931) (lf 1098995421161226388) (lf 2089087) (lf 100617059360931)) (node (lf 62125695672361) (lf 123710025162911) (lf 3383707) (lf 62125695672361)))) (node (node (node (lf 10000375941) (lf 8855234388183685070992) (lf 15772459235) (lf 92369446043676)) (node (lf 7822122132367603810436) (lf 68723570860061) (lf 139104127639781) (lf 139650460008506)) (node (lf 123705863938193) (lf 114912455598217) (lf 2056403) (lf 123705863938193)) (node (lf 1044931881915957412) (lf 6510256153) (lf 141304224686273) (lf 1044931881915957412))) (node (node (lf 756688309946753156) (lf 99517749035156) (lf 9003074085041039229092) (lf 116559507521576)) (node (lf 1253401) (lf 140200686117051) (lf 69826572574823) (lf 1884262)) (node (lf 55528894341157) (lf 13758931085) (lf 16577781975) (lf 55528894341157)) (node (lf 1053944579064422562) (lf 1810525) (lf 3522869) (lf 1053944579064422562))) (node (node (lf 9731940489) (lf 3691421721) (lf 9076870068535266164902) (lf 125355869110316)) (node (lf 981886983952621714) (lf 9371806279240076607646) (lf 1974385) (lf 139652204838996)) (node (lf 125906229436549) (lf 14698586323) (lf 2072701) (lf 125906229436549)) (node (lf 11879702695) (lf 139103053717661) (lf 3457393) (lf 11879702695))) (node (node (lf 99516071190675) (lf 335897) (lf 16040960235) (lf 1490998)) (node (lf 10671579287) (lf 117111478853765) (lf 9445818464107210014928) (lf 10671579287)) (node (lf 1035923583082487970) (lf 118211661586583) (lf 141304358887647) (lf 1035923583082487970)) (node (lf 97318524526761) (lf 1144037465621479582) (lf 92369177608216) (lf 97318524526761)))) (node (node (node (lf 13221666949) (lf 3959873587) (lf 15772442787) (lf 109961632350236)) (node (lf 7822230220957885309060) (lf 68723570810925) (lf 132507057823949) (lf 117660629778496)) (node (lf 123708011454617) (lf 1044945627757707400) (lf 1728691) (lf 123708011454617)) (node (lf 1044931881915941000) (lf 794697) (lf 1157564759124345024) (lf 1044931881915941000))) (node (node (lf 95118293082253) (lf 1098977826827436180) (lf 9003074085041038983332) (lf 126455112319016)) (node (lf 88520954912905) (lf 140200686117039) (lf 132507192090799) (lf 116561655005256)) (node (lf 99517413499043) (lf 8707854109071898083468) (lf 8523849851) (lf 99517413499043)) (node (lf 90673421238059478307651620) (lf 139103322218715) (lf 3547567) (lf 90673421238059478307651620))) (node (node (lf 14026940553) (lf 532535) (lf 128108608659625) (lf 105565196386356)) (node (lf 121506572181645) (lf 4362575921) (lf 1657386792527724592) (lf 138552827412566)) (node (lf 8412526040113757855876) (lf 981902380739747986) (lf 14020088513050138345532) (lf 8412526040113757855876)) (node (lf 12819226795) (lf 9298167940976811278492) (lf 3187075) (lf 12819226795))) (node (node (lf 117110136283283) (lf 138001528610971) (lf 16040943843) (lf 123157516910646)) (node (lf 14966579351) (lf 954875284611965060) (lf 9445818463007429755056) (lf 14966579351)) (node (lf 2751782949) (lf 1108003719927611542) (lf 9445881521099734106302) (lf 2751782949)) (node (lf 132503030849705) (lf 141302345490653) (lf 102264782405656) (lf 132503030849705)))) (node (node (node (lf 92918464454789) (lf 12148170899) (lf 195720318328868) (lf 131951865233436)) (node (lf 100615985504407) (lf 69823350956091) (lf 139104127590605) (lf 131954281152576)) (node (lf 12013838499) (lf 1925325) (lf 16980549813) (lf 12013838499)) (node (lf 102816082665643) (lf 14832853203) (lf 3383707) (lf 102816082665643))) (node (node (lf 918828892453732493) (lf 100617327796375) (lf 24025817126) (lf 98967589650476)) (node (lf 87971199107208) (lf 140200551866551) (lf 140203773485287) (lf 131954818023496)) (node (lf 95119098552453) (lf 132506252353741) (lf 16980599019) (lf 95119098552453)) (node (lf 792728653582860428) (lf 123709890928845) (lf 3391845) (lf 792728653582860428))) (node (node (lf 7674638256168252833928) (lf 4362510377) (lf 132506789388489) (lf 117659824472116)) (node (lf 990878240020267148) (lf 140750441922720) (lf 132507192107185) (lf 138553498501216)) (node (lf 127004935774371) (lf 121510330671253) (lf 1153060609606975708) (lf 127004935774371)) (node (lf 16040583343) (lf 1576312652513853470) (lf 3441021) (lf 16040583343))) (node (node (lf 99516071190661) (lf 1126004372998013082) (lf 1941613) (lf 138550679928886)) (node (lf 123705863954589) (lf 14362935495) (lf 2007267) (lf 123705863954589)) (node (lf 128104447402149) (lf 5839167513) (lf 9408965512754617893054) (lf 128104447402149)) (node (lf 132503030833321) (lf 141302345474209) (lf 116558433779736) (lf 132503030833321))))))
set_option maxRecDepth 524288 in
private def p2483658 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfe4171457d8b0e221c2bdc57d0a0a15ea443c4bd0b0e22162ce8408910708242c3834707fa21fa440c3910bf921fe3db82e28f8721ec1ca85f90f860d0443ec3910d251f0e2c3839106fa1a4c34b846507ca1f0c38b84088b570c7c2d5487b871a1aaa21bc7b5000d10c621b84ff086121e624384850dc921de013804a87b7117c21643d587b60c741ea4807804a201a43ac20905c521ce299851890e304c40d081be90df0684093486d80560652116c215051208b2435c5370ad921a601b810701c1219e128866c90cb00b40ca486386261f5c18d48618a0a13ec24d855a86a70ddc1bc835307dd02de0298009016e00c242fc3b10aa9215e42b837490bb086c11b485b8e52091242cc50906c1215e28b82448f03091c12281db0f012156120824502fa13ec11a48538566012a0abc54b02ad1e4e144879290a3145c11b484f8a4a08d41b5c51706cd0d8e1b1850106d521362828242909700b408480c10f6a212603c806d000d211e2e1841c908b00b418b484385fa1fb42238413064520be291882e9083154c41fc74509ad1d2e0ae874a907b0ab40638278907704343c445a1840207c402541ed83da1684021478f8836170e3c785c2907312042a9483780ee1cba41ac083046516b62d6822c906714f435a483181e6033a382c5110a0a00140308705048e076c122482f828a08c2416c32f086920ae229842e90530294123481d80ca2072413c50d09fa118c217482581460912411c20909ed02d605a818c9043026c00347df8f7a14fc28784fd0fbd207e0ae824285e70bcc21a481d81de033a40dc2f1086520663fc8147032610bc219832d001a0bda40bc1470eed1c5e0818716902b028c12380bb017e204e00487289023028c1234239881a14bc17e8455089908be117850304711f463e8855d101f0cac3de415784420aa413e415182a2000c0ab480d80c60e8c066480b8226081c1714809843608c2403c147032503b6076880580b2012a401c14d0272001a3fec50f0ff9200617983608fff1034176845508651ff61b0853f0a821fee17983228ff314840a382f508651fde05083748feb03e402547f3896a1fc624584ee8fdf12cc20984468fdb0f841a983708fd7027c02547e9869e0d823f3c1f700951f9624487e3881e10b23f0c08106cd1f7e1e582e706c11f7610681f900951f6e245849b06451f6602c81d300951f5e181845d05fd1f5629b855283930854144822d0392154a2b8c4db0ae213223e9c46f0992077c0ec827a8fa315842af848b09361eea3e1c4bd03ee13d234cc10902161a622b2c1fb0f8515862b084fd0ac91f3e1f3804a8f931f2402580c7057a09f23e4c19f0f911f36176842c8f9712bc26847c9857609ea141c2830d191f1e296824485830b04161804a8f8b0f9429585788e53088c39447c3826206323e0c1a105011efe1a683648f130aac3c447ad81ce09f414080eb0f5907be0f7804a8f7b14fc3ddc54106451ee639d85d88f6f0adc15c804a8f6b065408d81968e9b1d342e247b382ba091a3d8c161009507060d081c08f5f042c05f42298452089c00347ad83ae012a3d5c13503251ea609b82368f4f147c3d2c13704611e8e09e81ff032d1e86196832b0ab51e7e0b281928f3b147c118479b8a7a156a3ccc2fd0a5e0dda3cbc537090e154a3cac0710e130d441b3443f8e1210fa3c9c5390aa91e46282827c8f1f17442f0478d8a420bb4219478b82ba088c1234789855a012a3c3c1610eff1dfc15887858a1609223c1c1d10f0303ac025477f856209023bec1f502c206522d3c5e10ba2169a3bdc1f50095108e21187798b9a16fe2ee85be8eef04d40034775826608c23b9c21d04611dc61a783648edf15742b2853f07951db6290851308221d7c1b3476b8932080c1a0859309ed1da610f806f04651d9e0fd813d03191d9603880bc8ec70d0418c47618682102a3afc071000d019e1a880668b8317542e0475d822e02fa3adc62d0d7a118435f4759810602f23abc51f0a4a1b323aac463028a064a3a9c20909e91d4624787268e9f020c28582328e9b179c2e5474b8486091c07a80aa8e930f3c2af4747869a0dda3a2c70d0b991d0e39d85ca8e83087c03b82328e7f01dc00345c98baa172239ec2330472087c397473b8bce179239cc351000d1cde206845708911cd617a8733843e0874003473186ea0dcc29783008e5f04ec0a780068e5b01dc395c08b000d1ca611280068e4f127c1914725878e0ee4191472387121ae2390c07106a20d9238fc37d0d711c76291808300fe01bc00384110e3310cc38c842e8e370ecc2aa4719865a0bda38bc11500951c56104810105c51c4e04482368e23149404182388e1f0404089804a8ba7048c0b9459f821a012a27cc59f0ba613e22cec1050232012a0e4c59d0bbd06be0e481c5023a06ba386c5dd0bb51c2e0a48137000d1c262de87078bce1712382c00702de01841234703800200140a9470181461ae22d6c5ad0dff17442e143cb87760f2c19145d7808a011c164459b8b3616fc20d45ab86420f622cec59d0b5516a629c85528b4316842eb85a888d304f40a58468821f15142a3832281ff043c07f804a8dfb04cc37dc143000d1be622d816503291bde08e80068deb01bc00346f387060e6430046f18d8a0e0c36346ef85da0d82376c133000d095612582550be5) (ReplayFast.packedGroup 6 0xe542f6806b06b51306133860c806b153c1ac86db006a0b6a1bcc6b90a661304051830106f100d611583590a9e0f543e18035113a153c1ac86db07aa08ac013803507220df438080be8d3312f4279410f8bce171421d40fb801e1a643d7810f03f607c4100885301f61676133859c81f7044416f83f701f6012a451c0a306e503ee04f80fb01aa02ea087c11105b604441d7829d04ce099417283fb021e085429c82890f2617642f385b104e609c40618199114614e406c81c5037e01a423f81290391043e15485f70c4e043c3e148a3806e1f0a450c81d01751ebe34c800f04ce09942fc87af0c511f5e01680c08f5f0e441be86930d2e00b405187ae8dbb1f5c2244699801e1a4436e8699040207c4267854f00961f0c07e88991142165416f48a18a5a027c122872900f202ea36ec6910dba1a660078691071a221444c827f01461a6416d87ed817e1cde01487c28dbb080c1c686dc8c2704b43724125824a14622ddc2990512184a007c00f04a20e4433845b58b6a16ea392c13f000d09fe1c8838d0d7506462978736801f010c34887ed001e1daa06bc047008a0b3a007c6470a9e0d640c886db045621fc0fd802d01821d7403080d70b560254001813f001e065c0c6846308ba05cc0ea81c30662129206bc02d03f6035c03c82db000e09fc0ed8564888312bc220437386e614241bc468f875e1e4c392868f0532227e29b8554806b1b6c1a1802900be00dc01a875d0182018404a47ed9132010c32386910fda07ec1c682650c651fb62a783590d22010c0c887ed0db60b6a3f6c7ed03f621fa3f6c7ed0a9e0d6436d87b70b2a0b923f6c54f06b20f5436d8047040200a401b805f064e0f441d180d900da01e4003887f04ff04c43da8565037e11742e9419183221fb444c427984fe144413c4899871a0e5430147ed86b206443f6887e910b0e341be86d08fdb153c3f683d48323191c43f8191005a1dae12882670be906462c983410406119427a876b113204fc3e78191073a077444248998682119427b833106b20bec18d47258e4a184a1ecc0d107b11b8604e8374821f00dc4414043872a043c02186910dc2226444ec39104ca18b244cc3590a9e08241c8838d0bfa1aec36d859305c9225e1228243013e1ec2370c2970dc2183444b859d0682164c1d785370aaa17642f385e508ca082427a84ad0ad60a7416e48978dc20e34301488b8f86090a425c02b004a012c394884382c2090a370c54f06b21b6c132837d071a210c2c9834108121b84172484387aa18cc3f6c4650412212a3e7c4f509ee0cc423783228dc308240fc820d0f9e18c236dc109022e0f522edc0150129010e1ca80430d3e18241c886bf071a0df436e86d504a2099433e86390b47028c016875c8087010c2bec3910d491306297857c88ef1ca412341e5853a12b42b5404386fa010a072c0f50095010e1d7810f01ca153c1ac8043071a1b440f2826508ba18ca0f2c52f05fa215c1e88157873e0e741b84043852e12142ac85db0bba17342ec85e70bca0df41c684850dc21b6c29b804281cb0ebc14b84850ab2176c2ee85cd0bb2179c2f2810f072a0fcc07281570d4614dc0f2869d06fa010a0f2c395021e03940ab82650c5200b422e88950a5e0bf43f688570632210c19183f506861304445837881cb0fcc1d78297090a15642ed85dd0b9a17642f385e50c1a14dc13285ef06fa180402184770c0d010e25785690ad6134426980e5009a079402185a30b6a16ec1ef44778a5e117417e87ed10ae210c1918477089a0594444485786560c9c188477b8ef6181c29782fd0f320de428983dd0ad212b422e84468ef712bc2b4856b07ba0a7412885f50a66215a0abc359112e0df41d78297090a156408b85e30b6e16bc11582650c6200b406080bf00c2055c04a801710c60fec1a183c785be0b9407a877a82af00b408b80bf0182018403483c70772035403c8323000e094433a815d02ae1a241168129025e064c23186d2912f0ebc14b84850ab2176c2ee85cd0bb2179c2f2810f112e0944016875d0146045c24286810a6e22642b584d3053a226e0f182da913312b4257867b0a5e117417e884306560c5a44bc11710fe224e29980a3017602fc00480290e5209143e1c2b30562012a087c10f0f8621fe12882650c4921ee1ce83228f87043c43d87c310fe224a44ac37d0d2d224e132862890ff162c08b82b505bd1f0e08783950b3b09942f7410f90f60e54087852d10fe1f0c2fc82b5112615e4288824302c2167416f489387f20fa41718887840e1dea3e1c887022e0ad440582e3041207d444983f50f85224e296857b0af2144423c824302ca131a448c2c5058e012a447c3430811221e296839106fa1a4c34b802d07ca028c05f8375022a145c3c0487f8b160ffc2fc839106fa1a4c34b8867805a205605180be8afb059440a410f90f6043c2c58866821f221c193887b07ea0ff42be839507220df4087887f0d2e1ae41a187b705bd21fe43383fd10fe223610382e490ff0c9c1fe887f069207d4016875d11170284025410f8bf217f4300810f068614ac3db8578910f0e54443888984a217d2443c87b10ce045c443820703ea1f0e20483e9009515f643d83950b0e1f0c104857d110f045c1724883804e017a2bec8830b0e221c2be82b71109221e1f2837d0c0115f610485870afa)) (q (ReplayFast.packedGroup 6 0x186a47bc8f50c52092c31248f584be093433646bb801a0bea1c9c6bb0c060e4c36348f3831e01540c9420583a2081242fc53710bd20a611288288f0b086c13e42418f0a0902416c1d703b6049a19ac33510591dce291813b0ee51c4e29287128493081c0fa87c30096027c12448f181361d92477c1130f8522be29888ae91db020400348eb813e02fa474c0c101d202f2473c1650a62090a472c51b0859238e104818e91c312cc20984488b3f03f42cf40978a3a025a3e8c51b0fa1237e17e87468f9b14843e648dd8b7e221246dc0b7046923662e187d48ec31b0c257876091af1cec36148d58a120d9a41fc83f0ab1234e1b1836505de1ce2468c009002a064a21dc4af0875233e041884e919b0cac17d48cb80fe001a1a9c37306ee0d4c28b80f90ba9232609e879c918f0d341b048c588261462461c08106ce003405e476f85de1f8226ac1e309a9043e08785bc8eab15041dd855e8e9b1d3421d40978ede122c24d83cb0ea902460488001012d230624583228ebf02043af443185ea005421848bf843a1d2a3e8c4950aba1f44286842c8e6b08d439a884e917b103422648bb8a2e0d9245cc145045d1f9e0ea87e68b73089c2dc47e7824606aa105c20b0fcd22de09e8808916b03a405448b386ca22c600b82f8915f1f0c121824502d61faa456c219048d1d1e29980a30e8d2176292808310b922ae29082ed086613fc289836691531f54453c74509a51bfe44284870dfe17842a948a58aa61d14268489d84060b92442c4870c3121a624281e7108109a605283550f31096612c82690cd9219e25685688d771aec17e86d090c70f7443544b7896e13ca42dc2030069212e298841502d21122424c523029608c2422c2850512195a2c9c5930d551f1e15a87c690270e54353479385ca1e4c16f480d882210d23ffc0cf0d4d1fce28f855e8c7f124c31f47ed825a10723e4c21904611eee0398085000d16462c886aa8f5313e410b866e8b0b161435a44b1843208ca152c53b054a12c42b547a7829208ba3c9c2b30fb91e4620880068ef712bc2b443db85d20f6a3bcc2e908aa10b23b0c74309a51d7617282df056616823aac7bb0abd1d0623784c68e4f1074391c77909a51bc629d86c28ddf074c26346c3895e15aa251c53f0a821c9a249c4a309260c8a347c21d0f4919de17e84470a260dc230dc73b0ad51866095841c89af079c26b420f808a083a308c0ef00ca02b22f6c037037d179e27e850f06c912fe25f841308f915ce2058573080507be0fe81ee8bcb0aa42f182db03e2168404f85dc8bc707ec16d45dd8442090412285050a6209ec0d0816e834706840d183228ba70d0c02f45d18ba21c8c2fe45d1870e0e6c30045cf87320e5c2fe45c58a421bba15ec0c7057a09e22ddc221057e16de2a4827a8b6b007c02f45a583e208042d245b38a161e422d8c521086916be31a84810c7116963c4804b018e09e2260c2270501113e27e850f06cd112e281851706d1109e2258507089d0f7e2468322839314e40e443d58ba2173a1bcc2210f9109fe2c087f284e308743d4422d805a1d520d7c5210ffd066e10e87a6818b14943a040c383aa174a053c8850de101ae06a880c806b1a440d8800f018600d42dd826707220e341be819b0ed616742f688990c1a17dc2fe83b300d616cc29982150a721e4c26085d90bc6179c2db85b10b8a17942d7822d0252031414e82e30b2618243bd80a71096065c0c6845d07a9066e1be838d072209942dd822b035e109c1d9819b0c62224c31641cb8fda17720cdc37d07220d640cd85b3039614dc2aa85d90bce17941388379005a09fa1bcc5dd0d7109fe06080bf00c2028c04f80950d72005400b818d10c605841a1804a84e30a7443583dd08060de41a187c283971b6443386c283372214433827e818b14e4138827310d615ac0e580c503360f7c2da85a48b470ad42c482e2884f183c30b861b0b4618620d7c25106b208ac43f86110cd619c433b867507661e4c01681af084e17643ae80c10cfa1a042f3809d0b8a025400a8197031a11740ac84410cf5177629980a3017e02ec40982448b670ad42c582e28ae3009c3e144278b160f94202403581861a44007825105b60a7415482ab055a0abc308804b0d020a641d985370aaa17642f385e510d60f741c8838d0ce200d433b427585fa21120d7c5930ec1030e06180cf872a17ea061c691001e0b6c14e82e504ca153c34788530f860ad415882b3006e21a406e806d00f2030c067831d06420eb41d581af000e1ca42b8885b0b2612944018411037e06640918849084e18f431386390c6e14dc10a84af04ea15ac2d985dd0bd1216e01b82b50a9e165427488830c55214e128866e8d1f0b6c15487890d1e21fa213c5310892109c28c4849804e15923d7c5e70b611e0e02c87828e03104409346db814a0912347c03710d221c4424420583fa012a0f9c20503e6012a2dcc1a104f5068e2a5827a81f7068c09340438942124419140358686100a007c0430c8e003c07d8691006a07ec2dc859c8c1b0df41ca86008bab14cc05382448b730d642a7803503f607c436d820110a6012c04f826506fa02fc05d8631001214cc42d45ab86620ccc0e243d58c0e0d6e0ac8440806b00d41ad854f06b20f5416d83ff05b90d6e15482b50a9e0d642d583d5075e1a3c2ef85d50b72) (ReplayFast.packedGroup 6 0xdb41c7839306e10e3e2fd838f0d4d1c9e240854b08fa12b439344bf834200dc0e2800304520c8c0d184bf12a9094e47a82528e27253c3f646df8662037221dc707087516662a58549099115ce0e984c8880f101c1358572880f101c098862a880f000c11481a1006e101c0e345738d22000c11481a1006e16940e2840789261aca129c65304a6195a179c4070d55081633382510cfd035611387130cb200dc06a829104ca081201bc003045200ec01b81a28523057c43742058342089c389862301fe089c3898623034203540df811b04c618a443f8531126107f62dd88f681ff16944b440d5840a089c38981a1000608a407f85b9034609e428684fd0a9200ec17980c703fa093c31186350c6e18f406a82910c750356001822901fe068c01d81a104f2031c12781fd0b7213f428682f30a9208141138713037e0f7c09480d50e7d0a460f185a503e618a431c8291065b12bc486424f83de21c20fec0ff01aa07f4135869c83fb03fc2dc84fd0a1a000c11481a305e61ab407f85b901aa15240fe826b0d4507f6113871301fe16e400182290346081401d81a104f2031c0fe807d01aa0cb4282824f0486046c0df81e303e6245c358432d84ca199a0fec3cd0bcd03560d08279018e000c11481a3007616e428784fd0b42071419680d481ff00dc10281fd000608a40d0895f044e1c4c07f81c5037e0f7c23f812912c60aa40dec1bd04b6099432941bd8c46094431240ff81fe068401b82050f0607442d281bd04ee03c44ae804b00ba16642cb83c30ae5081628e895883fb00dc43881fd0f0607444ad81bc81ff00dc3a480ff037a03c436f820510e11b7e1138713006e068436f8129037e16944b5c83b0c4625a613186289077099432c46138c72184c33246df844e1c4c01b874901fe06f413b895d01e2000c11481a112be25a423f81c50b4a20ec36f86389077000c11481a1006e257c113871308fe07142d2883b0cc218d412f869a9077068401b847f038a1694240883b0c7525a63a489630b420b924b1c29d12c60afc4b289678c52095c312496584d6099432b49638e7e16fc41dc26b0d411b7e33285ed84be1a7a0f5c1eb12c903fe0018229034200dc4af82270e261e0c2f681c5037e0f7c23f8129107603fc16082bf020e093a07fc6df021603fc15d824e8dbf1cfc075829d0dbe041c02582bb0b7e23dc33345bf8b7e25923a4c5430a3a1d2236fc73f0dbe258c4b2c6a304be19a236fc6df0732182a4b1c73f0b7f1ac40f582650cc507ae29b86c30ec217a40f585bf04c21a6a39fc6230c6a18ec31c863d0e7e18a24b0c6350c7218f42d3863692bf04e402181c692bb089c0d0827b050203c401b8003045207cc1ef42f38272128417941bd8342000c11480dd09820f3419140378342000c1148227007600dc19187890582105c260854b01e20de4166882d03be06f423e45ed8342000c1148227026221c42f6803b0646105c260882d12b703c40254959800608a42a183cf0926158a389c1370e2518ce319862d070218c24abc6650d86198a39fc2910e7d25560e885a5059903561b080d506cd254e260832292a31574198855e8f83086c11942298196153411487c08b6f0abc2db494f895e1c8a4a6c5110c05112e17a844a87bf0f7c0e2494b891615820d3c2ab034e09ea4a4c26f0c4913062a584c0928f003c33940e585ca0b7c0e8805501c91b861aa86e083af0954121812703ae0b2a437c227082a04c443743df893a0f7a45fc02701711b1e29286c69033001445f47358a421cd20d1c2270345201e40388188e0b000438247e38a421f8a48ac4631229180e2c4860290571034415473d8a461cf23bcc40d0ef10f6e24b83da8f5b01143d648298a6620a249ac26f126912fe2a284be8ba700dc2e94945824605ba0cfc19f04f5250e1ce83f0928313e42de493f80fe050c11a493d91d202b249dc0530065170e17683668aaf170c2ab493985560a0408e81aa8a0f141c27d842e917b059429888bc920b081c48249378552088412149038a66240a403c463100d1f8e17684630fc522f622b88bc926b099c3114933891e15722eac7c30baa012a479c8f30062064a498c2a9048524be11081610576090a496c51706e124ae09784830839007e103801f032d24a631a8661049a19e2493c0030012234400b81970866073c20681728f731ee43784925882a057c224474b800a1d2a12ac24701ea090a127c24f04aa17e22d6c483025e16b420e485186a21bf4428492386ca0ebc490c41b123f170c2ac491d86ce0d9419582f89237063c00581948e97088c3a5413f83fa007c09f8196903f088c40f4919890a1f52481c0651205245e25784810b4e134c14e85cb04861c1c0ac843c922b0094489c147032d169e29b84810ec106de2d381b69223031437e490f800e1dd610e8774921b1204454490b8a861e12484c2930f2d236619682fa8e7f120446c82608da30b6c0f0859e8d8f1cfc1b24603856e12f42bb42618902107212ac2550be9093e130824f0cd909861308908870b12bc2ec870708790dfe301837f0d8e0e14362437f871e0dfc36846038bfe180c1bd8600849f195c12785f8921309543294907805a065a482c02b032d240e07780aa9203230c00348ff844605a412348fd806602fa47dc0bb001202fa47cc537095e1f5445485d905aa))) (q (q (ReplayFast.packedGroup 6 0x201a201c02111f602f43c1801503190f7e36e84508727059448d872886ff115c20687f90e5214621bcc3550a310dbe28e855e866f0e54317432985de0d8a185c49b067a13ba184c2e706450c1e23f88a4857b0d342e242bb881a12643e6424f88ae093a12cc361002e0d92129c36106ca1e84458424f881a205c40388f2849b014c017422985da0d8a109c53304422092108c1fb006907a60f48485115107f6242855283d724e413e41d38486240c12041c782120b6a0e2c07b096106fe03f822e8377086411a41a38a662092096c13d045d048627d855c81bf149425840d581061cd2069c461028a238a049c51f0ee9016624187231255015612a892f009500de01b80d306fe0a444b3803701a60dfc1298259026e08bc03d81d30bf100de0d0803701be089c09082bd038a04b414e85b909fa1e9420381a1024216ec01b80df057a071418f84c503d606fc001822912be093c0d181a1000608a401b895f024216ec15e824f01be07140df80d5063e13140f5812d053a16e42868227000a04a40e381bb11b20cc4194804700aa016407080930bba028c18183f10626100c4b286328347078c2a7873f03461ac412f86610cc619a424081f3929e10720d1c69b0d3a1a8c34f81a30cad06fe0d0803701be048415e81c5025a0a742dc8505044e06fc08d8242838b07cc24e81c4825b00dc0d08121057a093c2dd80df063e101c001822912be13140f5812d026e06fc0f182bb04d6084a096c54f025a1cfc0fe847f038a078c10882138d361a7435185a70d3d0846358848104be1982096c1290c2606fc0f182bb042204b20fec54f0b7e1cfa0f5c2a903f9048606f831f080e000c11481a1006e257c11381210b4a16dc43881c5037e11fc24e8129026e13140fe829d03d619f4185867883d707ac494824d0cca198c33484af083a14dc30d85bc83fb068401b85a5037e046c36841eb8c7a18d431286230a6e107410989408243037c20380030452068401b895f03d60c1c1848783024204c412781c7018e1b7a090c307006e000c11481a112be101c06f81eb024212740e3813711ee188a090c629044e07f427f812111ee08c43114309834221c40e281bf0c52127409081fc860f07ac06f84070a9e000c11481a1006e257c2dc82790a92031c12786290c4a18f415082bb038a06fc24e8129026e1cfa15dc1e303e625820f5c175034200dc1138253026e06fc0f5812709fe08c20f5c1cf02e1068e240871281bf000c11481a1006e0c8c0d184170982152c06381eb038e071423e81370b4a07cc0e880df05760dbc26542bb83d6068400182290646130406380d3097d037e0d0800304520c8c26080c7006e07ac0e281f30b4a071c09b824f082e068c203895f0c5207f406f862283d700dc0d0800304520c8c26080c7049e068c14e840712be089c15d830703d618d431485a50b6e0dfc0df863d0c6e04a418441eb806e06840f58137037e169415d869083d700dc0d0800304520aec4af81eb025b04a40df85a50d3604b432b41eb860e0aec23f80030452068c14e8407034200dc4af83370cae037c34e81eb06df16ec1294337860e000c1148323006e068426080c7049e068c14e840712be089c2db837f055224a412d830b8cf61a04184c2610a6e235c2de43078576000c1148323091a00dc0d084c1018e093c0d1869f0c72169415481bf0cfa04dc12686648577000c1148323006e068426080c7049e09de135862a83fb0b442a781a104ee04a409b862303fa1cfa13bc29d0342089c0df8127105a078c0b885bb12c10846108825f0cc2169c33442118dc604b433141d384ae034c33741bb837e049c0e78210820f0f7407fc4030d55037e069837f052223da06ec00f0d29034e14881a101a6037c07f81a1000608a401b895f0d5a037c0d082bd01a607cc1bf85ed080e153c06a80030452068401b895f044e10540b48127026e14c406981bb0a4e037415e81f303c604a42dd80050e4e120419185731096114418382fd06120cdc1ab83af0a3214d4423855081bf0684113841502d2049c09b865881bb068415e80d303e6089c20a8169024e03540018229006e257c09b85310522101c2a7852708da212c22681d305fe166428c836f048d034e11381a102d214c42dd8291000608a401b895f038a0f7c069846d01ba212a069c00304520684113841502d2049c09b803707be071429885bb080e153c06a895f0a4e034c17e845101bb1f4c2cc81df0485034e06e80d3044e068420a8169024e04dc29882bd01aa00dc0018229000a0d5c28c8749057609dc02580df020e024a069c1a1000608a42d580d312a503760d08037038a14c40b48415080e153c06a8003045203742d583930646152c2378379109611443f6830b0ba51fb60018229034200dc4af829107be03742d58323038a11bc236884a81bb000c11481a1044e10540b48127026e00dc1ef81c50a620af42dd80d5000a037407080930e920aec13b804b0fa6212c2288247014602cc17f830900bd1d26298816904850dfe06a80370342000c11480050b4a06fc09b837f0e920aa42f281a3012616ac0704749834200dc06a84070b4a06fc09b837f05a2196412880350ce5167e317800f0c450f462ef85c104c10e4e2d583d086ff000c11481a101aa089c41e85b7022204242cf83ef055616e4287850506fe) (ReplayFast.packedGroup 6 0x8b621c85d90e7621ac1ee822c85a70b54181422d84320df4116802d0f560b4c16ac533014621bc02942d386061b5414fc4650ec508b618088a30d71071629b82190d8617a438682a105a6071414f82d5028a148c11a893f00f601bc003839102ba08b430b429f89020a7a16ac61d0c9e084e09e8928838b084c29181c485a70a4c48c42a1852a1c6a0e2c26b038a183a109c4cf04260a7e29b88f905ae1d82109c26b0b5d033600a800680c7018c15080cd0333098c32940cd80c6033414f829d033107ce01080c083331b74109837d11ad04fe24284af1151033603182630be5018e150829d0332018c39285f50cfe086c28f85430f4d018e0cc829f053a086406680630c0e04fc37e826b0c4d04fe3038219027e12c433d84fb048609ac08d86fb0c7504fe00a826b0dda18ec0038543023a09ea031c5f70c161cfc2a1890b002a09ec03186f6819b08640cc813f03620a7c14e80cd0f0a08c428f868c836f0df436b419b8256120c0f940cd819a17da0ccc2a10cde066c09f82d305aa0a7c14e82190c0e09ac32085f1096213ec27e8243033209ec3dd419982361cbc0948199000e050c31a8797090e06da41ec37d0c611eee37e86268c8309ac14e8219033622642f8823509f60914051837d0c62225c0138115018117c610c829d00fe01bc1be883d048a028c31882cd903e001a0cdc13f053e17dc15085f503620b4c14e80cd025209ac2f781450c0a03be3cb8487108d033610d8231045e13ec27e826b048a090c13e827b0bde0184077815d0fce1eec19080cc827f0a7c14e813f059a250415087250cfe19043ce873f0336052437a42cd854217d42f8860b119209ac2f7413f85420a7c14e856705a204fc4a087650e4a190431288b7027a0b3447a49418432181c4a08231045e1e1427d807f000e090c135815d0c4d2506303826b0c431bf438586208f0b181c10c8231045e13ec27e807f048609ec09180068c0f086404d876909f6091209fc29d053e0a8416a85f70bea17c4135821b0bde22dc09e84fb09fa148c1178245048624bc40f87850c0a01840b280ef000e181c0258391027e245c2fe84650c1124e6136860a8f3b086c3ce489985a2159c02a8898814b0d54052837492631eec30a48c984322322496c5430abd24a603d822e921b001c03f814f045d1f4e17687d3035d240e17687d3109d2406040876c80ab0154355424b843e01bc11a40558d221cd402a88ff04952146292885091ff020c459c525045e03143ba86fa90e3020c43b83510cd308d40a286688497092c32c45b99166231a125c24b10e10b3627e850309fe06842dc8281105a03c416648ed8eea23b40a188f78e6623da476c8ed046123de37a823291eb1a7c1174059895e0162479c06f06aa027405e802d0e6123b60df873291c7147c10d88d98eea19ec49f86f491970d4c11748c584f6231414043cf879e1852321c019000d0a1632882850c85015631580550ec9231607880cc8f4f19ec13d823100de01fc37b41c180fe1e9a09bc137038122c6285892c90e3015433747e180260be23b2c26b04b619b239fc21b0cf51c96150829f0cd50d4e48e801906cd075e0988724814f086439f87ab10ed01563b282190fda029c01080270e7e0d4c2988165115a015404d81d7000d1cfe01680210106149411a8133028a1ce448e435390e21fb4053802d06020d4a053c76504321fb43d588770e7e08643d587e1014e21de0418525046a24fc376473f90e21fb43b287ab014e028c437873e90e314cc053435386a6029a437c78b11951eae037809b01791d9635587ed0eca21bc3f688c50a66028c1a98301116221da3b2c7ed10e21d943d548d784c6197a3b2c7ed0a66028c39f83530f160c0401687650e6921be43788c587061a5a458c02d0c791d963b288ec90ef0e3434a479f88ae205c3cf48718e4621be0b28531014620a42e9878b0806001a41ec5330d512096016831785da118c18b438b8716001a403c465100d1d2613187488f57098c3d546d387061b4a403c34506310e061c086c486a7028c1a947ed84ee1a423f0c2190146014c340869e8fa7053c09d873906cd1ece1cb86a48f630e5c32d473f8a66028c1a98053017a1cfc18047ab8706197a3d2c2ed08be0c423bfc3830d891d261c6865c8e7f008c3944735871a1a9a029c533014602f405d80530f011c9e1c186308b8714842e1472387061aa2389c13103de0632371c6fd000e01fc11a46df8f62090236ec2630ca91b4629288348d47088413d824303aa251234fc06f11951a76131826b0c451a0629888fe8cf7147c1194033808a03ac05c800b006519e62a1855c8cd3149411a81431239075e0b28219082a04cc0eb46638a7e2312265c415099518f63b280bd01021ca43d980068c73028c48044078a0614540b284070e5118de1cb862c8c670e34317461b87221ae2309c951064517b61cb86b68b7f14842df45dd892216c224ec70f02d61dfa23bc165093a11da2e9c165048116fe17a87e08b77059412445b7841a13da2d5c165049206520a6c2f5029a16c22d3c3670b4b003448e457385d210ca2a9c0bb0182028443b453584161be2265c169089913064488896871705743d5437b89820dec1c586b889831b141c086b6803b007406044bf8052012a24ec02102ca0904123839311a21e0c05c440788ae)) (q (ReplayFast.packedGroup 6 0x190610c8640897312e42ba447d8a7e104c259847c91b3116c2c78209091612cc27842498a2e14241ae82490182009c44bc7c3112d092628485170e1e044c158889680af057440f824905621f0c3da870f009e015c44148d78e1e02fa462c4150a62088c28c463d8c7a0c043a348718f2623bc16e45718ae221c2156c2b5055906d628d8932836706d40d984d285b30b644438805813e09020f2c1690f3a079412140e985be073c0748804806f081c4414005800a068401b88c4906b147441a48c9869a14bc28c48c18e52028c47d46ef82be109a357c4bd056e15ea21cc4390ddd076621c81d887bf0f7c357427384e61aba418c8310d5d21c643886ae835f06bc357474188721d020c8c1910d5d1a7e34f86ae8fdf1fbc35742d585aa1aba334c6690d5d22fe49286ae917b22f4357460f8c1e1aba351c4390d451e7e3cf86ae916f237c35746818d021aba331c6630d5d16ee2dd86ae880f101c357439387261aba2e9c5d30d5d127624e86ae86ff0dfc35744cb89961aba13ac2750d5d16ae2d586ae88ef11dc35742bb85761aba127c24f0d5d22be21c895685230a44357484b91c21aba415c82b0d5d202e45786ae84d309a435747798ef21aba3cec84b0d5d1c1621c87048f331e64357416b82d61aba0b1c1630d5d111622286ae82bf057c357416982d21aba17ec2fd0d5d12ee25d86ae896712cc3574415882a1aba0b2c1650d5d110e22186ae8a5314a4357452f8a5e1aba22dc45b0d5d115e22b86ae88bb117435745318a621aba22ac4550d5d116622c86ae818710e40614171887205c20b7c43902dd131e21c84c682e710e40b9445188a21aba213c4270d5d112622486ae889b11343574447888e1aba262c439098912e625c86ae8827104c357440d881a1aba181c4390605133621c84cc88cf10e4233430188720c0237cc6f90d5d114e22986ae88d710e42354469887211a239fc51f0ab917760a5840f0bb91cae103878883d714e40f545a3805a028c40a87870e1d16061af80c084fb0b7c26b82e4818f1e2402580c704f9135e1068788855b08242c485a30a5a202c387894d0981071e15481c6851b008448942858b021e6a0fec48509ad07ae14681fc80d7086c39f879d055a01ac14281ea8e170314292870b0d1e0736395822e8373086c41741ab837207340d548b585ca0b7c1598886915b1e1c38780b891331e3c3cb488f8e961cb2021c043101920c6016845d032518f60168533014618f2197c3a91061004e009832f05f5007e0a3801e90e3116c1c988e686ab0d5404e837690df0ad436e485987620a9a2abc55711091d3e27d874e90230b9416e81130f11201e47d88fc8fcf044c1724557890e155a2b6c91d06ce00042b647e1843e01dc30b47d389f621623e8c0b100c222d23bbc67708c61fe43bb43df82a2046c1ef474d895e1d34269456d801a1e9a2acc21900a50a9e242829b0ab109ce297834d0a32087412c419f89fa140c155819e81c70a9c13980e30ad91f1628d83910ffa17fa3ddc92b087616f23d5c31d0642129a3d4c31d064212aa310c5250c421f223d3c93d0179191634d8645025618a23d0c5ef071218c2141c2830d4219141468682835f1cbc0d747858236047c1214055822a1c3c02a47638432090a310c0c50c411b6e11286da885b1fec216476181d60b2209ec219027a08c23adc7c50d55076623d81d9098d1bee4a886fa8e4b086429a45498a921ad2342c5230e310a4e23d87e6850b152c3424283850a0a4c141471f88be1f4211cc2390d5d1c7601087288e370df430d46e388ca1b8a38bc37d0d511c361c8865a8df723042ae46f788ca13d2376c0630d4d1b8e01687a28dbb08640d146bd85da14842318145086622ac208872c8d3f144c20a82588d1b14dc41c468588ea0a02097c12f01dd10b624b842c8a9b153428c467b86a22472328c70b0ca1096612c86c68cef0bb4231878d120222aa194c081065119a62068453105610b42658642803b020400e4649805a008448e464180fe053c11a460b8dae028c30546398d0a14ec3d44635897e0c4a30fc8e30ca5066e0f3819a8b5714c42d5461d8a4a21c21bfc52106fd11de2988476898314b4260427588ba09d230bc5250cd1094e28e82528c1f14843e9403381ea00ca1bfc53106fd181e1a6863888ef115c23b45f1828e249a2ddc5310b7517a6015880684fb150c13e42bb88a60aea2d7c113117d029629980a4899714c42654599865e1f8229ac8e70d5d106609e8646871714cc40841e9852607a2031c26d00c50b5e3d082fa85ab14bc33b406380c60b4e12b866e8597095c33842a184ae19d214fc2570cfd08b612b85f48427009c06041c588061ca2031c063036f098c32c40638bf622642b3835905a20864031839104ee0714357853102ca090c1238255013606dc1ef81df0e2e0b2c02580270a6a13242cc832106ae0fc428c851f0b2e223c38f41b789fe105437140638bf6018c10c8213036e147c46c41b7838a06da109c26b0c7620f428f82190a66028c02988ad00fe01bc003811b0461071610c85330146014c3c5869e80c708642fd8063038a09dc0ba839104260514291893f046a01bc116802d08c60e2a116c4190eb61c72109c5370872086444c822d0542084c01687ab05aa0b4c14f42d58c3e1bf449442138d7a185c48482130c91) (q (ReplayFast.packedGroup 6 0xc098841507be12b4264831f064211bc23c835704920304034807d0082220c19c86bf03920dec30583870d810dee240842309a1072633086e70d16193c43c81c8849314c428e86630492158a1abc5ab06ae2314293837b12ad25b60b2896f0a62091c04d896c92df0894111896d8162044c4b640b190161f0c2818517044a088c2e98643016225b606680c08d7f16ec2b885ab0d7e0e1c36a40b1814616ac08b80b106ce0dea4b4c39707061afc2d186d49157118c455475b822a040c02542c18a561d6c2ba805b0582101247ec51d11f9224627d85750af20b0644882c103be1d824b3c11506861022480c41502be24024b1c341081521d62c988748e430f04390421b84361b424b0c1f50e1d206e0a3881a92bf094432c495d8b26045c17149578b2222d44ab895b820a221c16e4959841225642c982dc92b3164c4ab48ef82ca23ba0c8c4570232216c0828341009612ec0b1842703220bfa1bcc21f06f1210e3b481c10d1e001a3c6c4630f19175629987c3108617520e6c525018a1dd437e81cc927b073c0b9489d8b26227240ac46506820c6a02ac815014601543c0490d8a3e1f22404c45b02ca212a0c9c1450a46000c010828d0c82064c0fb81728b5f01bc04d85ae8f3f148c49e455b8a3a0f042ad447788ee026c3cf47cf8ee6148c3b4890c89730f8c25c47cb820a0f9c204474388ca08243e7454b880a0c9c2044279878a156a0d5c7cb0e861bc2073c21b05ba0b7c44387ad01ce13f42a5827910121dd40d54955871e0e0c4aa49578f86046445a49558dba1b124a9c2fd08d9129618e83210949252e29782fd02ad069e08281190095031e245894b0aba0f4c28181a7018d253e1a38408924b1194492494d841613d249bc3890d89249e1db83c5064508e643d840882d7028c11c82fd06e605ac49b4807808a201a0e5c0a3022e072a472c0290f86068a44bc083017521c629c85568b4b020c292835301821694427485b8b260464082885a904f0d3c1da85c48ffb0bb415e87e50f791f1610c85310a3112e629484b886e314bc1a683708d3f020c13842738d3e09ca3dec3bf0e1b0ed4191433587c60c8a0a7c14f066a1a42319c70d0cb90cd641987fd0dd9053e0a7826506690ac61238245056218ca0a7c14f0cb11c161be865e8c67046c0b745ed853a0a8c121865289470cfc2054335866a1ef21c0c8bd02ca20a417f4335829e18cc19a8147026a001c251869d0ffa1434382838111ca0ba42f6438188c605fc4a286b710520e02382c4a3071a1a72319c4a30d3a1ff4319469d8b22249a0a7c7050722053a34ac1190f85053e3828695066a051428d814f0e5e1da41ca85ee829f0cd428d813b029e23dc09d814f028a0e5400385fd08aa096c34e85f48e0b0cd409d814f028a1ff428d862f000e1da413785fe8d3b1c142584695866a04ec25187fd0a1a146c47286430ed21ffa19ac8710cb2150429f83230d2a146c2868335093e10d4192832b04ca099c12882e9104e1ff41c887c50c5e1a7433948278ce217f4316869d806e14142888896841f012410746958ffa150429f850d0a361a741918695093e10d4174887c8d3b209c438869c904f21c43fe8833104e018c131865c904f1ff42a0853f06461a5424f882710f9251632e82510ce521c628d88709283018c43e48718a2208c2046c0d101191ff628d853f07961ff21d6c8710f250eae1d583ad0a3124fe1a181190811095610c813302ba207c12a87c3110e00ac0c647d18fa208d249ec145049524de1f3804b097e0d0c18c493389ea0604213492b822e02ea1d2c39d074a0d822dcc34d0b7124a61a387b68f9b115420687cc86e30bf41b8405b880a016c2004927878a15820dfc143037d12561e084010682125426e82530a1215d2492c34109ed24761f2857492331f7c47ec3c10abd216e02587dd097613d2357c117081514ee168885a81c714ec071421185a20842216c31d08591aae23288fc806f044c01b45958b121aba02ac04700a90fce1f9859487af0fcc1eb43d387e60f4a1a5c3f306950fbe1f983ee87db0fcc1f6440988121aaa202c4050d55100620086aa8817102c3554115822a1aaa08cc1190d55040e08186aa820b041435543e187c21aaa1dcc3b90d550ede1db86aa87ff0ffc35543b5876a1aaa08bc1170d550fee1fd86aa87fb0ff43554347868e1aaa1a1c3430d550d061a086aa87f30fe435543f587ea1aaa1f3c3e70d550fa61f486aa87c70f8c35543e587ca1aaa1fbc3f70d550cfe19f86aa877f0efc35543c5878a1aaa19dc33b0d55161e2c386aa87870f0c355410b82161aaa1e4c3c90d550f061e086aa8b1b163435545838b061aaa2c5c58b0d55044608886aa8fe312cc3f84913891e1f32485c51b093e1de2484c58f04122042480c52f05fa113247ec20910c923561cc85fa8edb0bb43b646f989f6235205ac70f02c202d43c345718ae21be247cc1fb05b923d6232890691df14c449b4855843a04cc11a483182be20c240dc4631035084e08982128b5f08643c385af0e1e1f0c42a80b8825f0a5c09745ab88ba00b42d5482586560c9c18d467785da148433b8825026a051c1818007069a01c41b346038c06012a473c40d0a31201e04f880691c70a242d448e18c860d9a0d7c1af00ee183a438c87111bf04043ee435585fa0d52415c4951055) (ReplayFast.packedGroup 6 0x117c27b45738a42144c3b7876c8087010c323457181061cbc42742d785d60b5a1f0c3e10809101e0598406830f14740c345638682116442d45278a4605142b9443588fe121429184350297052c32345098a4a2322269c5dd0c8d07161a683510e720bfc40b81c48933126432344d18782158a210c34108410b061f282c08283118c0a089068893045c1a685a48827104c297848b08de11444a98448898b0e7420444c186821aba254c55d09f6212a09cc1390c8d11ee0f3813e88ef0504323446b8f6a05ca221c32b104a110c189443d854e1d14217c48509a5101e203853488470d042c3840088431d6c2044411814613ec28182450f8e1cdc02a438186760c8a127c75d0c8d05961c08165049d080e10186468807078c19c883e87bf07442bb40d785be0b9406b80f503a2012a1d4c1170b220b7a058c62b0cde02c42fd42f5817624ec05e42b58432144c284834d06a20d3c397842f086a1fec17682f5000e0bfc2358169056a1c021c2c671002618b21bdc13503890c363b58658836b14fc0da42fb82c60632173c51d05cd0bce28684130aba254425342ef82c621920abc1570f7d0316062800685cf164448c42d98a4a0bbc045836681e70ea407983ec859b020c3eb417d805a05f215ac47b08a10ab62c88560850f1034219843508a612a2129c50311750136269804d09a1092628f84b08357053c0d5423d8b260b7c11e82dc80bb045c0e582df05ca0ad415987c300ba259c4a1840a81d303a416e423d820a1f72059c16508ba02ca0f6c5931249013602681ec846b164447e41e18b1216540d382f283a7056421e816483930d341a885090a4a086437e82350106223a0e3c45d12010716208878c8357146c4734189877615041a78252830f0eec3f4417f81461d1c299834d0602230c1ba872903460e2c02a81db01f212fa0bec463032d047e2c981a705c5043e1c2868c819b074c2d940b58f7207aa059c2b30f86221c43640578d52015c1c581650c7a1cd4058405780ae1aa4051823d038902c602b86a90a66028c0588729071605840b280b30f02012c11f80f90602228a059c027022a02fa058c6a900ae14cc05188fb0806045411e878080af1aa429980a30346145c02b872906ea23ec1f381150dbd015e35480a30ba618f436e874900261a42023c07100cd004e009802d02fa028c05980b5008e047c09a818900ae142427d835300d20df41c8842280d315c435b4047816a004c0be809b0016001a009c0b5021e004c0518533105222b43c580cc8027004c1c6810f0032221c0ca80b5008e045c0bf813500d2119c156847712ba164c1f8839d0f860d1c2054069821e006444380b5022e030416c809b00260d640bf81330bb6071c09a813100d206540948465035616440c381c90cbe02c436a41ab822e22d20c3c37d002505fe05a81170182005441082d8821f02d40b0810f02ba026c06683de823b00442da410f82c2235a01bc2b50d69004e009877d0e1e00dc0878007013602fa087c0130efa02d400a83de806f02d408d87b5110e006615988048027011c05a81870a4e168c23284630606006400988f1006e0c4c19c811d021e05fc00380b50252011c09881e1053a0aa412481ab0da625a424183830c9906ae20e86e90dca06ac34542498b7a1cec1c1824883c3044c16d417f8f860d2c00383270fa6207a08ec0470b460c0c18988f1022e0d0c3e1828707f61f4c166410f856a14b4166403791e2118c23285a3016a05fc0c38643061a0b9c08e813105f6168c02380b5025200dc089870f0f86078425686d3021e108201bc7d700fa010401b837a81631934344821501610bee023811706ae23ac2c0807d081603fc020858b07e200dc19087c3009613140f04013808e02d429385a308ca118c00c86c50706045c11f85ab013e1ca4186801305f600dc18e832b09820fc407f45ab808e02d429385a308ca118c00c8303022e08fc04d83130dfa001c1a1811f026213042d586ce80330c0c00c80150b5a1b141c181170fad16b6194835704260c4c193834a8b571b2c364865d0f76192a293c0b502fe1a9429385ab0b5a005445680a30ae116b605a817f000e047c1c585708b5720a42b8c3870d89149e02383010e8e1a9423cc3870d5111de08b895d0b26253c3e14357822e030216cc78711ad05f605a817d004e1f0c120423f805a02fa05ac23f116a258405a428785c623ac443423f847e0e1c16c8161050e0f7c04d815d000e020416c816107be0a1c059809f0096026c023823f06da0c0c0ae837d0d6e001c00b831307060d0a143c23f05b205841ef870f02ba02fc47d802d06ae001c038828686af0e1c11fc35705b205841ef870f02ba08fc0238423017e23ac04d80a300960c0c35c80070102005c3628313071a0d0a211c02d004e175435c435785b20584387823f06ae02fc01385d50d510d5e16c816107be057404d80a3000e02041ab43df8e1e084c3f580ba85b30b6405a818d004e0dee3e182da86af0e44362428786fa1ada124c6d50db21bc43444247873a0fb211fc71d048e063405a823f017d091e38e8887020223aa058c2870b59011e0b285bb008e063401080270e52202a023c5bb008e009c0c483931015011e02385af0df9011e0588113008e11dc09485bb0ae223bc0b285310b5602bc4b785350716091c15a809b12da))))) (q (q (q (ReplayFast.packedGroup 6 0x672002c227000905f60a2817c83db08240f64661881e244a12cc52504b10ede39c86c686ef0edc1bb46418a3a1c8230dc5311011185e29186408c07146c415447d891611f22dbc5330db51636136858c8a4f118c293458d84ba19b22c3c65712ca09442d741c9814e072440c872d0c2d160e33a83870ce1158e02d86b086ff15cc1bf455b80ae22f41b682fe85eb01c417a43e387c61ad21d3c3a706e110b62c186b481d308643b180e904890dde2c88376863f148418f842c8a9b161c35a43e587ca1ad209bc137052114f6104859304fd129616c825390aa001a0cfc5111099050e0a1822e829314941b28253029104de27e819f000a07ec2528136833f13fc0d0819f02e2049a070c0e10c2904560148115018113ce0fc82dd0976076c21340db81b61852260c5930f261a5411e44b7868a16da25ac045068600a418c80bf00c20bf405644a38cc2031224ac5930ac5108e292834f0a821f121dec2210a990dae1de8614803b020400e80c110160034281836a882f0944132838487c314841df880087bf0a6432c42738a4a09ca19fc39b0d4908d633a8671000e0d3416c40d787861efa02dc23500b61ffa034c33f0bf5016e2c680d7076e016c11a811709820f8438d8068846b035c2a0823500b7163406b854111fa016a1bbc5410fe50cfe057833e866b225435340d78b1a1f6c06b83c10ac1035e06b805a858322fc377852f05fd016e02d86e2850b1f7c2ad40ed8ab21a5a06bc0d701d90786460880a81af1634245856101ae0a1417240d783c2035c245858d0a7e157439f87dd126a17ec16082650e0a140427d83e70fed0b06245853f0d821a9a0f0c0d7091614fc360862f0b1a0e5436785fa81af122c29f86c10d4e1634245853f11b20784180855d0a0213ec06b4285834e0ff425b427f822e0b9206bc95700b616341c8837d072a1ae42fd8377022e242406b41e184122492076c7db0d3a0c8a02dc0ed050a126c19a82c100b616340f0892904fd0b060768926850b016c29e80ed0b1a0b041a387b7124e0a1413f84fb07d2180a160c05b01da163416081a7124e102a19fc0cf126d0b060fc869880b714f42c682c10d7e016c1e2833f10c2128c1ef875b0ffd0f7e25e83df09e5016e0768323058214f42c683e3076e101402d889105090b0624d80ed05820cd449384228583126c076833501da14f42c684950d4a0e1c1c8892705821b1213fc53d0af215ec27d84dd0f3503b625a848b0a7a1afc353837d0b1a14f420b861b0b1a14f420b834101da122c13f84f308ca18c437483e90fba09ac34b46e98af61e0c20440ed924e108c1a0853d07c60c8c2c6849b078a13cc251886107be03b2373c1f505b5037632b80dd0d411b9612882630cd91b8e36586b48dbf1b7c0ccc1990cd91b7e12b82510cad0226044861485eb026c17a46d9869a170a021c2ed104e010a16bc31106320b5c35d4055843221bc29980548da70df40e58630897312e435a46cf87221a941c6811709820d04204839d0e8618aa365c6ed0d21015647280548217042c30a46c983f60b9203ec07d0c290f861db83e084eb0bc413a437f8a420bb43ca877686ab14bc1aa41c5917a115c206837f0ff207121e1c3c30c2906760b3819d0e01158e2b189628223044430a44d189a2037a2d4c28f0b511b062c8855a84fb164c13e823c8ae30bb429080830e1215c235fc5830ab51a8e1a68798828307ec0a04355838e0d5400341f380fe07ca2f2c1170bc91a7e28f892c8d1f106428f824b0382243a346c5930981135e0ef875a808704e402144d1811601dc3308006892f1474268446b8682148422f82ed0f4a209c23587e506460c0c24b877888d714843fe427d8f12046413e435f83b60b8a138c27109ae2042138c2df11be204211bc0570ce906562358194802f0d7c00b88cc829309c411b81490e71191e326824a8b5b16b432341418282191a0d8c1b10f550bce0d882f2850f06c4143468b8e16191a0a6c14d0c8d083e0d8820e838307043234005800a191a0f7c1ef0c8d198e47c86468cc31a3c32342918522191a035c1b100d514ee29d864685770aec323419f833e191a327c1b10f5119360d8870281f703ec323428383620a0a138c2710c8d19160d88644827b04f4323429383620a4a325c6e30c8d075e0eb86468c871c4c323412d825a191a249c4930c8d18f640186468c17212432345e38bc6191a2d0c5a10c8d17962f28646806b00d432345658aca191a2eec7a30c8d176e3b38646833b067432341f183e2191a020c1b1008112462488646895706c425544a78362129a01cc0390c8d06860d0864683f707ec32341538362054a01fc1b1007d00f60d8803c835306c40d441ad836206b20e1c1c30c8d00ee01d8646894312843234151836205420aac1b102a91236246864688d311a432341318262191a0a4c1490c8d07fe0ff86468403080432345d388da1e7220bc52b12390d2615486a281cf204439580e684230d242044137826e191a07dc41701f50696108864682b7105c0ad81a5024d154e02481010aa516ee0c6818f005a119a2dac38d072e0e0c13288d504a2098c2d785b38cde05fe02b862f0c6218b41a680a3116e1044461817f0e521f1a2d7c66d00ae18a22d6c1c10d3e23da2d5c6470a3e210a030c0bf00c203022d1c1170b2b227432345818682) (ReplayFast.packedGroup 6 0x116c00681910b2613a427583ff0b1a17ec0d4809903a6009c08e8196835300b43eb80170351074e2c685fb05820264003802700c106460ea845b02aa016c0c884ed07fa0d1c1a082e50131058e42885a681330b042c685fb0132001c01080c1002a065a04cc06f0176026404e804b05fe058c213406f80de01c406e419188b613d410481f7041616342fd875b081203dc1f3823f017e0bfc22140f1834e1652063c2050f7a18cc128894680c70c3429e80478e1a0372006c1d5001a051418e859304120644172400d8662075422d8489018e12640aa805b0462065c0c7815f008e164c2c6800d0a46148406e400d850e00340038323076a1a9c06e8063049617e2023c45b031e057c0b18197081a031c02d84f503a60fd41fe834706820b8c02580f501e20904223850b09f60a1c00680310e32011c003424186460bfc1cf8730818f153406384b9064508c624481d502aa0cc4104820b09d6074c1f4852905d5074e2c6832300b60ed435380dd00c6148c47685f882ab016c26081550662074c2448323076a037410c85230461074e0ea824100b60c542608155066211fc1d7834506560c8c25583a1076a07fc16b84ad09b2063c0e9859b0b8d0b5e35382d70dda0c9a195c05b065611fc239846f05ae14dc1b1c78f0aa10b5e2a682d6868b1814136869a806313d40cb83470061090618a81d506620fdc1ce83f50646186c237834509ea082c07c80f707ce0904181818106320cf21a2c1d5062a119419ec33f0bf50cae49c86a0858f164c204415583aa256409483150662016c19583b507860c8c244848d02aa072413685fa83931a8434d829b01dd0556296854d062a0754244847308de12342bb8575058a0b1c1fa83f907ca012c10583d30e9604740aa821903910cae18a81d50662016c35380dd08320514255847308de0cac2a6852d0aea0f94306432b80c60c9e1ca85f8862b0c540ea8013014e0c760db8690862b0754353830b86fa015a175c0c70ae90b5e296857481bb06dc06e4281870e1a920eac62b03aa1fb412d866f047b164c1d641f98a4610343e24033822e08f417281f900661f720eac1510bf506b629680370af106a61a0845906350546137862a816f119406984ab025a02dc2ed4125824625242fa412384b609742f7403381f2108403d8033045d03ae2be86a6818f151c2a28322812f0444172402f86c600bc17e8096805f00bc2978097812e0bac02d402f86c6116406384ff088e12ec075870f005e0c742c7871f012e0b9427083110d760c62075c097071e016a063c02f0a82025c2c7855f073e031c07581210246016c2c783ad071d048e1b1858f08b213cc0b64121882a0492075c0c7012e0d8c0b180eb0bd2012a075c2090b1e048407582e48243163c02d8715071d031e017858f0a82157404b83630e3e116421384dd05ad00be1b184590b1e048c063800103aa0484191833d09360c2c25b8561050212ec1958315005e0eb40b681510aba1434282844c82a313fc27d844c824314fc24581210fdd048e1b1858f0e3e116420a8327068a048c0d48323067a126c4a884b7050213dc39f8503040607e43ee8151024e06b43c487ad05bd048e22c8123088a11f41858322868b0c9c20a836308b2163c1a28427088e048c27d847d0c250d161b184590b1e12cc191849b10ae1582193c3630b1e116427e853f06460cf424d848f0622075604b836300b60bf417540c7812e0d8c2c78459000e031c0d481d506450bae1c6877e83ab0d8c19e84590b1e126c2b084ef012e016c1c78023064d06a629f848b0951031e22c858f05d60d1419e83230a7e12cc245847d018e13c40ea81a904050bae22c858f0fe20c8c24d82eb09de111418846a38d461ad41b840978b1e025a321c51d0ea90dae1c886a686c71a941cb805a8503116c411415d82ba00b4321818d013e23ac3c18240810f01f41e1836480eb01d4043800683430dac3b840cb80fa0f0c1b140058342001406582808d83152415f857e8d6b03dc1f74615895a15ea03cc02300f203022b3c33b05d60c6a151c34300bd02d615180b480db01b400343d384161bda068c0d107a50f5e06883d6811f0344047409581a20252020c0d1008100fe068803e8123034404840d981b218521e4c3c90c290ee61dc861481fb03f430a40398072185203cc0790c29021e0438614810b021430a410d821a1852084c1090c2901b6036861480eb01d430a407380e6185203dc07b0c2900ee01d8614879b0f3430a40cb81961852064c0c90c290fce2b383f2859f159c16745978ace165a1f7c56707dd13362b384cc8993159c26443f18ace0fc22bfc57f0d6915d62ba86b48af315e435a45778aee1ad22bdc57b0d690fa61f486b48b17162c35a44c389861ad2161c2c30d690ae615c86b4856f0adc35a42c5858a1ad2163c2c70d690fae1f586b4855f0abc35a44bd897a1ad22b7c56f0d690afe15f86b48b13162435a45298a521ad22a3c5470d6915162a286b48a5714ac35a452d8a5a1ad2247c55d101e1582063c0c700b5079611181e4856b140415a42f580020bd221ec1e70879104e247841282cb156c0b242f389fe0bca221c45b12650ac600982b0864f0c9c22145ad8a4a16b20c9c46103251afe1c6895482d711540b5469d86a21f8234cc5251205161e0db858680871484021419d8272)) (q (ReplayFast.packedGroup 6 0x1a9c34887ed051a0db402b829f0fda0a341f2839105261ac42a686a5044e07dc21042938d220e443f681b70d4a09d41d986ad090e1e3c153428d8d221fb4108c30b0421067e3ff86ad0fda1a4435982870d4e067c2a686b109020a3414a83b31241089e1a082271249067e353839107ca14ac370836d00ae095c0eb867107ca259c0cf852b06da015c0db827b0a2213f428785470a8a0dd419187d106761022146c1a7036d0a1e38b86a684230df415041a78832056a02fc05b085a20cc29583e5034e017c2bc83c503be1d842eb8210833f0f94295854900be067c2bc427b8a560f9402f857903be1d8416480f5047d09d6085807b0fad09ce1c486d4848319fc11cc08301bd08c62b186b2845b09ac34841ad851e1a0a0d3c42d10660f9402f840509ae15e2031c04b0986018a0cfc1df0586012a066c0130552178c06681a6815722d401b858b002614b408281a702c21e1c121819f044a06b41f280aa844f003420042218a5a162c088803705c6082444383e90af215ec2888545087214d2106c111055e21d2105c1110b16032e15782de81930b9416f82b90b4101961e1807d019602dc06080bb01b60c3c032832f01fd00e606d80e1019200e205bc3c300fa02da059c29d0de202ca002c227000907c605f857883bb0f8c0d6406b8a861a7c03586788353093c34a81a883b71f743f3404f822e1f0c154804f01b203841dc88a083b3162408482df05ca0ae43ee41d58a9215ec13d857903b214a201dc3cd0076038201cc039000d074e059872481d300dc29680e8821b043402541a985ba0b7c0f881a6832f046444640d1836203420c9c549057e1b0413d82930485062e292813c830b045c16341838b16045c01380bf05c6082444381f5031606141f4857b0e82131c28381738a8a15e20b1c0370a5a15da0adc07b045d05561f48886823f0f942bc411d841a162417141038ca208ba07bc0370b160b8a036c49d0d0202ec47d806c8007000c468893d051903c613a835481ab0bbc38740cd84420584066892e817b14943e040998a4a026205bc0b70195011e0db86ed0a4a1acc13b825704da17ec0418851008e00b4053876f06ca02f439983c110ee027406a40478dda09dc13685fb008e0f0405383970595011e13b86ed04da17ec04188510a4a0d92000c52500020d4c1a686fd008e18c206ec39b0bf5035e139894b0d4503561c1867481a7149404480d6818f02241e18148816f166407040998eea1cb2000c0010cf501be09786ac80c714b4162857680bf0f942958574808f0e1c3164031843221ca010c1170b49005e02d86b2801b0cc402d81d502aa003426c84db08de137c26e80170132063c0ee8021095603c40c887bd0eb6011c018807a808f00340ea805b066211bc00b8099045d008602d802103221ef40d38097006313141ec40218a46065c47a824b0042035405b4017801a11bc0aa81d50662016c031400d83aa0cc402d8017001a011c0548155001a016c1988017008e0b44063400d802e0754198805b00620264006859309d6153447a806e801b016c19881d5002e0264018800d11ea017c2d184ab08c20354146879f016d017e01881d500b60cc400b8099001a23d402f806f10f615ea037c7bd0205003602d833103aa005c04c8031001a07fc0fb84e70956148c0c9879f0f2210cc06a82f706460e74210405f80be0754037820b09da03e420440b78f221a12037c06f001a00c40ea805b0662005c04c88f50602055427a818f07ea0d1c0ed804b01ea0c8c1b983b5023902660a284ab083101be02f80170662139411c405f8062005c00681d50662016c1fc810b022e03743ad84e708ca118425584690f7a040c1ec857b0742076c2ba818d0a1613ec46d4031802e00340aa81d50662016c0c88593041200c40d383fd09ea118405b84ab03b6198a018c0a90412164c02d82e30b2a12ac230814501a600c40ed800302e5005e0aa81d50662016c190806f0322164c104809707b207540aa806f032208242c9830d0912005c04c847508e2123419883c30d3a0104003821d026600c4093815b09ca060c08f81a700be1fd4204406f89120cc404c81d502aa005c17c832100b603dc037810b03020f62037c33103aa12240aa801700de138c27280f70a7a026417c840902c60606041852510a20d4c46741638d4e040c1f2871a81ef05540ea853d0dbd02fe15c82b7009501be0ea853d03aa0554244801701321b7c03784eb0a9a0ffc05f8103010614940b1406f82aa122436f83310132075400b832100b601bc1fa80f7000e1a74479811d8d4e225412b858282071a9c376887c81ef0874099822f0c3a0f6403d40bf80c210da037c1d501ba026423a847102aa016c27a820b081203dc05d80bf00de06040c28007024e087436f401788ca02a40c8811d002d02a623283410b261d4a00bc02d0fae005c40a409983aa040c2328321001a05540ea833100b60c0405481a9013206420d4c191004200041fc810b07b202043d3836d116221dc2c340a9801a0c0408184e709c600040aa82e5020a0fe408b80a906e61742081c003001a05540ea81030b26082427a891b07fa0d7c0b9410382aa040c0ea41918b1a08b42fc41038b1a064206ec10301b9064602d85fb0132047608183ff01bb0ff44a64099804207cc060808101b900360aa81d500b6) (ReplayFast.packedGroup 6 0x16e084829e80670a6c37f40178d62005c19f807f002e01bc01986a70a4a016c0a840978b26082404b407f83ee005a019c395002f17ec03f80a70b2601bc08b80170afa1a9c041889701ca0d5a00bc6ad002e000403f806f017a029c2c98033053614dc34683af0aae18aa05ec5fb014e01fc2c98209012e09f400980010d5a005c14d87970c721762053c0a70bf502e647f86a6814f005c00086ad0a9e01bc05382770c8a18a407781c90eca0a0c03d8219017a014c19a40a780de029c05c86a70a4a020c42888ca8173250400040a780de1ab400b848700fe000413a829b1131005e00b86b080b701fc2c9805b00020d0405481ed001a193c237896308020c2408288c707e1027604188510c91005e00b807f8d6201bc04e838d0172029a025c8510a4a000402585fd00fe1ae2025c5250096180429786a305fa055a05cc6ad0536000442f85df0b82121c35383990bf623fc30c862a814f0e64037838d014e017c2fd80b900de0e343ab80d504821b3206ac58f0d4e190c41a85110df502e63ab838304b617bc32387570c7618bc318883501060d3410e88e1045d029e037838d039a1a9a049c1bf0a3e024c47b409d873201bc053838d0172027439a852501be0044068c1230be9027605c822f122202e411785ff0dfa04241c186c5013a02ea05cc07b011217fa053c38d00de1a9c46a88ff0fd901be32c806f052608c2037c06f0001017e00080470d2100be295854707d615e2000c05f0732029c00082bf00be02e42fd81c1071a0e0c12d87330da21b14017867281730afc000805f017217bc1c78099813204b205cc001057e07040ea85250945014612d85f4809302fc16f401988ba241a000c05f0d5a000406a80490032120c095884710b10066000826f0bf60064294805f00020354053825b057e19bc01b8219048a03a426781750022042403d86dd101613f416d80f300a215bc07080d9032603f2024c0b90d660afc29280a70b0a012205cc0b90d660afc05385850a3e034205cc001057e029c08085250112096c258867f0b0a02e2080c101071e017a080c00102ea0afc05380110a3e1aca079c2db0afe083c079824701b5012606a84cf000205d415f80190a52029c02f88330091034606a84cf00be20cc06840b99066092a008c10900f608cc3e0822f043a054c00580110172038406c80fd8746207206ac6b100020afc053858904b603a433740498e7e1fcc321816f079603a42bb857505720adc1f6834d082604840b64001800218aa017c0370db90006017800100320afc02f80490b9e11741c18399071e18041b881c705fa0d341f5825910ae0f5a024c0010d5a00bc02f80490d62120c359829b0762248203fc3530c92154c060888705f61c3a025c04b010601fc1aa86c4809711743eb870f03ea0352024c0a70b120122000c2bf00be012c15f805f00f6056c1c680fd072e000207ec2bf014e01ec08487d6805f0afc00c8529014e017c2c288330a3e1cfc3f9802f06620bcc074816f094e15dc2ba82b9056e091c1bc80fd01a2142410e80070116050c0b6841281fb0f3c39a40c581fa043202ac62f002619ca025c3990bde0e342ff80891165006600c88d500bd000600086b68093076416e88df05bd006602f87b3014e017c3568305023a0064241828b0c3217041c6838304b6177c024804b10b21b5c02a867e809701ec337803701be1afa024c5850a3e03a43538769106a087411a4019823a0314053805f0d5a068c145810100321bac243829b0762247c44240198b1209c412d81db0a5a00dc02a8019009615dc2bd80490a8e0fb20edc67f03b619aa080c5851066147c3f980e904b619f441985850df60e740ec82df05ba15ec08087d88517031431541db85160ec443841d98572076c05f41a3814e0764358411d818a029c02f85b5071a0e0c0de865d0cbe00dc20881a301460d344618728809712f400cc0370a5a1c3c08e80190095092e1e7836e818b1ab402f80a705420aa435882bf018a0b0409481d50a4a020c428824b09490b061c68483005a10742e083830bbe21643ab86cd0dae1d640418851013a1292062c0a700be1614419851f012606fc06280d0857f0a4c02f42a98d5a029c01680130412162423286ab11ea06540ac8129097a13c423f843f08390a860168109052601ec060429f80fa1f5a149c5b50cb1029e348805f0f66017c1cc85fb0fda06dc02f802d071a1a9c04180a70eb2214416c873310ee02741c182a0851b1064388420d88322172068c9510aba03442af4149810605220eac73500bd05562c581d502aa0a4a0b7c55d12a211bc253411f8a56047a02fc20d02de017c2c5895b041a0a3402f420d80be02fc2c5819702dd07562c58549041a15e428581d482df18ac137827b00be162c0b785f50b3a03a42f9416f82de017c08b828d8b160b7a0b7c27b051a017a00cc09f003205bc111824485270444170428d806e19ba13dc25b0c5503262c581170191095e1a186ae844f0fa430a42118b16045c01b82de83ef09b4348405f8d2209b402f419f8a4a0f0c044836480bf17ec34881b700be1fb4292808310a219241b280c10f7a1d6c1ff83f90a8a130c3a7857480bf1a443f686a7072a067c419842d0bf6098c0fb836d00ae017a0fbc7ed0d221a9c1ca82110bf5017e12b861f04f6017a0cfc7ff033e))) (q (q (ReplayFast.packedGroup 6 0xe601982e70d6500ce00086ad0042002c01980390a6e120402583af0aa2176402682390e7600040058021007214dc267801102ea11b432d8387008d0136008800b004205d42d681bc80970114356800b004200cc01c8481000214dc267801102ea11b40a4865b0caa06f42d485d9070e1cec023c65f0a66028c21d81e50ebe24aa022c00b004200440ba85e5043606f201cc5ad009d00ce1328010804f1494268402181c2004200cc071013624aa002c5e7000a00e2008c62b0066002c00086ad004e012c0168011003214dc0108045009a20e42ec80470106106416688e90eb607bc21d82fa808f06dc32b40458016083432c40218022011200cc0010022002c02380210d420f043208329000e04c40ae86e48023045c3eb802d00c203a402d84cf00160004049853700321d7c008856502b211042e485eb0bc60a744574019800214dc356800b03f6133c14c88390bb2075c383801906b616ea025c04b03ee17ea026c04d018e211432a404d852a06b2025c00b03f60b44013803300021ab402c848100d6012c310865904ce17dc144821511c617642f087af0e760f5415280e301660134257845d072614d2025c04b061901ae035800b0d161962035c00b019a1daa02cc00b0bf61a2c133804e804f002c19e8027051a0c72013c001067a004c037806b022e00cc26786ad0126120404c8653004e19542d480590bb1009e00581fb0bc61e2401382130ebe0a4423387b481330cf400988528127002c08b805f0026081202fc5910d91013e33385910782190c31f85608097002c04c40338c561ac4005803300be012c325831c8097013c02f800b0d6207fc02581b70a4a020c20c8181013a21441b285990bba063400681c30186116a035c10b016d017e019804f0321016629b821709f1013e005804b04c6062c32c404b80661a42022c2630d2100ce358853d0d62164c0058001067a07b4054800d091a125426681df0cc50086350868f0cad005e48285d48023057c2b2400b804209bc2fd80330042016400b84cf00021ab4022800b012623742e681fd067214940ba854f0786004408585970815011600580930d5a005c000802103360e5c1cc80450de617f435183a701ad01161c186ad002e008412d80930016149402c817504ee04ac041804500220f4442c404581da19b2005c02104de17ec01980930e6a012c08b802102ea01ec008805f045e02ec06084fb0c9a002c0a9804f0c2202b406c80db008a0ccc01e404f809e1e12019c6ad0002008402c85370065017e03d855901c9012e11680218c56017c035802100b20e5c025406f8a4a004c30e84490106145c2b6406b86d6008202fc021073617ec010839700d60c1402f80590172045c05b406b8042017c1cd83910cba01ac2ff40218c56008404980a700b2012e05c808910a2067a010c09300be029c010806f06b20e6437983830bfa012c0e3872c814f024c010805f0c56033c35b85ff00de074c03fc25d0ce501be000801700b210ec037402180be024c03f862b0a4a020c02c80170d5a120c42880a70042004c35680170906133c00080590106149442880a70ce20d64057854f07e6039c3438383016a012a053c05b0536248a03fc62b00be024c39a81170d4a016413a802d053601840f9807f000e04cc418407f8d5a000402c8017099e043c19686fd00fd021e31786d3037901ae128805480bf01ac02f8093010e17ec3ff80a704da0cfc1c48697069a071c16c800704d21632053c059002e000425780d503d20a6c1c480d30d2d021e049806b00be016405385250106214404380b985360352053c6cb0001024e356800100b204bc32c406b84ee18a202fc8d50b6a19641c680b880b3005c00086ad099e01640498305014e05d41cd819b08da0e443ab805f072e17ec035811704b61b3433f844901060bfc0dd8353003a132c39c40a7814e037404940a781be1aca049c093014e038613785fa814f017c35680170002024c0cd817501c20164359806b802e133c000851f0b220ea403587c90962017405380150ba6054a074c1170599024e359805f01c2016404986a705ce073431640938c56016404980ce81c3016407086b311aa0e0c0ba80e504322434124801502a6046c1c586a881cb096c33740e18d66235406fc62b0126016602c865904ca0374128839700020e44182805f00aa045c07080130c76201c2c883c10a3a0624202840b01be0fc2070c39704a20e4402f8055022e0c14312867f0b220f0428e840b01be0e1c11b40df918e0c942dc40598cb209940708001008e094402c80df01ca1a4a06fc0e900be037c00b84cf000201540098117039618ec2c883c1050a095c20281b10f860fc410782e281d3066433f82e70ce5016607082510002011c1ca85fb00b20e14349405980020e542fd804700b203a4009862a81d3033c1be85ae80b30664312867f00b2033c22e8591022e12d41e3823e80b316443568017000201640f1827f0ed5038641d80e081cb18b4338801301bd03864af805f0cb20e341c185b301bf099c2fd407f82b2078c2dd406b8b2201fc03583a881ab000429b80170d5a20e42ef85c10906106a05ec53710d615ac1ee84ad05a9029e00b84cf000205bc0ef853f099101fe2c8811707520b9410781d1059d01be3568017000212bc24185bd0b96176413081b30fa9) (ReplayFast.packedGroup 6 0x7403680f9021604540c38322803b009c02b801d009208ac4b5404980a6009a00ec027003a00440248210809b099439340498b6a009c00e803700ce004429486590106043410c81bb048a02b4410402780921b940134049803a0134013887f0022045c2c581970091013602686e50022196402787b2809b013443f801102b20e5c20b404d8022013432c402780221964337802704f5007602c801d00a608ac4b58057802205640af405380221964027808304321a940298478803b1acc02c810300ce004402580130a6214dc02b829704ca18c4032847f0faa176439d85b50032045c00e800703ca03e402f406580ce0044025801304ca18c4097805f870e105a02bc53700b2040c0338011002614c407d805f013602f41328057064617641a7873b0b6a00641da80e5000e0d8405c81e480bf016400880670096017c081801301f604bc0a382ff04ca18c41c18019000e088c09c80648207019c008804b0cb21aa40aa828080b319bc13d866f0022009c4af405788fe026c05e88e306460164313403581f6108c0678102802305ec033801104c61a4402b8034802300442fd41038252056c0b783510256039c08140658a6203ec003815302d201920bdc5fb0ed6004600886588007033405e83228003000c0004179830600020bbc791000103c6078800082df07e4000416d87c200020b5c46b00010596225800082bf156c000415d837200020adc1c5000105661bf800082af1b6400041558ae20002021c0430001054e0ce800082a311dc0004141828200020a7c5730001053631e80008297052c00041498b0200020a3c14d000105162938000827304e4000414389a6000209ec435000104ee3058000826f170c000413586f60002099c17d000104c60d58000825f1f34000412d836a0002095c2b5000104a60a780008247209c000412182d6000208ec78d0001046e4558000822b1984000411390360002087c6770001043630b80008217242c00041038c060002080c837000103f622b800081f7103400040f988aa000207ac2290001007e00f800081e7203400040ef8d7a0002076c699000103a618b800081cf1cbc00040e58b7e0002071c2bd000103863f1800081bf1dcc00040dd922a000206dc5f10001035e218800081ab22e400040d387b60002067c751000103362d88000818f171400040c3905e000205ec491000102e62148000816f04d400040b3828e0002056c13b000102a62158000814f117c000409d85e2000204dc4a10001026624f8000812f10940004093881e0002042c499000101fe0a2800080f7148c00040718a360002037c2e9000101b6176800080d7118c00040678a420002032c0fb0992114202fc0010a6210342908453063e0aec24c82ff029a19a439487ef00e2026c03383ab0645016e2c5854703b901660008521069e0ef202bc001080e0592027c0010106183a026c08300731cf400040338f9e0002013c0010106103429084570ff21e7c1294011800206bc19f400b855e0552000c0110016000434886a70072009c32c80330bf6004c01a403980221a9c005866f006617ec2d6895e800300041cc85fb00720b4c02b82768097004c45b80a305ea1a04303404580fe17fa01cc383000100d6132862a80670e640004011871a0002002c1130f01000600286a7000200143768691008a0044132865900220994005803304b619bc0d485930d621ab413780390902056c09480350b7a107a01ac01104ca002c019825b0cde06a42c986b104de00e41c8807b096213ec10c81c10e0e012c405811506fa00d2025c0010d5a11040bc8916808b03840084039835216442fd866700f6056c2588219020613ec04d82b100d90046008803900660444022862b0016069432c4045806604440058039009601140d485fb0b22099c333404b837a017c1024039802200cc01c86b1012e18aa01cc033001600e40d3862a8073002c01980390222012c1ca85ef025a04f4039808509f6001c12a88808097133c00580010cde048c0fd812d08320b6c0398085000e08743ba84ff09f61404025882d059e03d407c83750c1900e61e480388067001401986a68097140c0058419026d011e29b86c308ba02f201cc37709260ab2019c0cf00220004356800b0b461ac40198537076612041b14035800219c435c80a30ab210ec34086f48067002c01985ab0d6500ce008803302ea06f4132839106fa196c0e5865e8067004408b8001000a1bb40198659001600043568299006a14ec0d281e304021ac40de837d065a078431840338022002c01c800b002201141288032808b045c009863b0b22093a01cc1170c46017c3334033822e189402f867e8023000436580058022001411640218a4a0edc04588d2800b002c0198021022e0f0c03e800500c900ce0268033001600842d6801104ca08f4332403380221ab400580210b5a05d401980390902099402281bd0caa006414785a90bb2177c383873b0b82011c1da83bf0646013c1ab80230096001a027c00b004216b43568011007209940198175090201140de8655051e16a42ec87070e76177c2e08047076a0efc191875f00971074111800b000204a40bb80fb088205a2023c02100321ab4240800b0b5a00441948007083a088c00085370d5a120408b817702f61104420853102d20ce42f6886301fd)) (q (ReplayFast.packedGroup 6 0x3e00280030d1a0d040538857030a0e741ec400b800a1ac434683410b26002a006c16b0d610026004800f001a000c002858b0d4e0ecc00d801f0c1a0e541f2893f017e00bc08f857b0a1a15142568323087a05142f7400d801e00240088003001a1ac400a8395003e0a6c23d85ef0c1a057400b85f7016a17d200fc07b029600e409d87c90a2a087c0928113011d00562ff804504de18bc00b8068801b14dc0028003009e0d042c980a705361a9c1d985550bb21cec306801500171f2c006800a801f0014007858b061a02ac041401b80d200142c583e5127e02fc017811f0a8a0c8c04c86b0801f0024034800500060c34041806b001e01bc04e87290baa081c482811902a2025c0548040801f000c1ef801100d6000c00280090a6e003c0108091113e176432c873b04ce0944023877b0bea0a741ee8533014a207c00380dd003e02cc012856703f600fc00d4021801e14dc00280030d62013c1a080a70536227c2ec873b002a00340f68082802b164c200840b07ba04143ee886709e9003e004800307661a9a005c7dd0291002600880050246002c1818009001e00541df80ef01da022c03b835d02ee019c3998125012a0c8a00ac58b01de048c0368067018e1f4c07a80210a26145c287835101ce022c079801507020c4c126840a802b004423a846f024e058c2bb82b702e1003e008801500160014004816b00da000c01383af001e12bc21e803c804f00440028015001201b406380210a26010c018813d03ce1d3200ac00901de18aa007c2730c11002602b801100160c0c0018009001e1e8400283bf0b16048c036806b01d20c4401583f5017e15ec191846f01c1003e03380c701ea144c1a8808d022616743114009802200140b586b100160c0c0018537095e00241d78659053215542ec873b0d860a7400782670bdd003e2f083d502d61ac4036806b06220ce41fe83fb09aa0b8a004c01102d61ac4257853700da019c06380f50a260d440468009022600541898623019a0ce414c830680170044002816b024601b4001834d01c6055c0b683af004e002c16c807702ee003c3158031095e04f401e82a703ce229a01ec1430f7900c60b5826f0c11002e02b80e3075e055c03386b100161962013c34d02da048c2c583e50a5624fc19180bf02e5002e13385ef002214dc14c889f0bb21cec361829d06460c3404985b702260232002c7230016001439a401d871a02b2002c155069a039400e88930a66028c3948004803b004408781bc80171bcc001800b003a009c1c74017843201ac03f8016804f01ec036834d01c6055c16c807702ee00c41d083d70e5a0cc408080f2803b0e3c005834d05b2055c03b8177001e0e64068400f80fe0472005c38f0016000c041815701c601b4035800f011a035c01280dd003e0cc418d82090695003e03385b7014a0acc01b83a507dd002e32c83991111000e00e80330d6600f400e883b02220b4401386b100061214005823b0026072c3118631052e012c2c5805b041603dc031862703c600ec29c800f10820ce4357404b8022044429b84af0faa22942ec83390e761dec1ee837d01fe0f0c02a400b8cde004400180270d620444025858b001606f4128807902f201ac32a806103d6001c2f080b70f6a0f5448281e3110e02fc113842e8017002c315404b8022000c01386b1016a012c1288654809700440568111037a094411f806b005a01340ca888701421c12001c1410006021a013c2d102d61a341a0859307721d0c2cf401d807a014c03d801d004e01440398812804f012c0398027010901ce1e1808901e9018e1e180c7080a102c28783e906760d0c031832280a71acc029805782ea020a029c03d05a219641868053052e015c007862b00220444110853712b21ac424284af114a1f5419c85d90e76041c2b440578106099c2ff83c300ae04d403a4053861a026c041404f814e013a01ec073006601cc1c6803c80070424001403d80a60044056809f02ea042401d806700da01f422786f901ea068403c80bb01820d241e6881d005200f406c409f821202b411d805500ce01b403e83670df201e405d80c10a2e1ce404f8029097e059c44540ad837a05644a2405382120504001803b80a61972001c06700da01f40a78137007606841a8814d0005026e03581fb02a2063c48281610f8603142f140998a1a13f40694073871a01ca013c06b004d01ce3538073011203b2039c0730105025629685450a3101ce09a807280af04d4036806700ad01ce379807502ad015e08d836901661ce200ec7c9003a12c2025c21900f6015a00ec07301cd0046025801d00221a9c39a857d02421c5a042c3370bdd020e49a859d0be501c62c5854707c6259c0f84065825201c404c82788083044c020802b0545017e030809480b3164409480710792157a025c04b0cdd015e06f89310465012e13d804b01fa009a029c2650c5d012e02581bc809f164c1a08203010a13da025c04b002203aa026c2ab0dcd012e00e80f100220a1a01ac13b03821cca013c07b0186035406f821f01b6001a00ec7ff00230074094805900a6009c008804e804f00d400e4011804e1ec402c8011004e015c348825f0c6d0046033801100b2012c02b804d0cb1014e29881290022019c1a783bb118a04c4112800701020592027c0cf092d01260968322804f) (q (ReplayFast.packedGroup 4 0xc185800480071a9c000826b0006073431540058bf609b4000c0010d21000e18e8001800a00cc41d800300020a02001c0030cb20014057825101610016000833c80071ecc000c0030016164403280090016001c001859100ba002c0028007022e000c00080588017001c0198007001a004c005830506b21964132838302fd003600e800680170e3401d400986ee0122003c8d50bf6204c002c2e700071acc00480070016004400280c902aa005c181800f0d621214001858b0d4e0ecc14d811701960df43448539001a18ac12d88690cea0ce410c80370a5a016c07b86af0486083c0e783d900de18d2006c06b005a04cc20183188017002400380110006002c006862b006a0a6c23d400d802204cc0a081e3053604fa005c01102aa002a003c009000e001408b8003002a005c0068000802f00142c5811700060f9429584050a9601c41ec4015800a0d6410880ac800f002400281170006001c00081cb001b1a9c009883d04ca1c12000c011037a01ac01687d70002017a003c011001a12bc29b8005000601b400a8303002e0d5c18980810672001c14d84851149005e0088359015a00342578005022e000c01180290f86001c14d8485113622a2003c359015a00640218006802b0d6400281cb015900360088005001a002e00583030d62) (ReplayFast.packedGroup 0 0x14000800304ed001616980008007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2483658 : (runProg 6 (evenMask 217) (s2483658,get4 s2483658 0) p2483658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h28 h33 h44 h58 h64 h94 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u59 := (R u60 (R u44 (R u28 Z3062 28) 44) 60)
  have u52 := (R u60 (R u44 (R u28 Z3072 28) 44) 60)
  have good : Claims4 f s2483658 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1222,(R Z2482 u108 108),Z3952⟩,⟨Z481,(R Z1498 u94 94),Z2764,Z4049⟩,⟨Z790,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2933 121),Z790⟩,⟨Z1002,(R u44 Z2228 44),Z3292,Z1002⟩⟩,⟨⟨Z181,(R u121 Z1274 121),(R (R (R (R Z2565 u34 34) u49 49) u52 52) u58 58),Z3980⟩,⟨Z526,Z1560,Z2798,Z4077⟩,⟨(R u65 Z847 65),(R u101 Z1901 101),(R u121 Z2980 121),(R u65 Z847 65)⟩,⟨Z1054,(R u101 Z2310 101),Z3382,Z1054⟩⟩,⟨⟨(R Z298 u69 69),(R Z1388 u92 92),(R (R (R Z2619 u35 35) u52 52) u59 59),Z4000⟩,⟨(R (R Z598 u92 92) u108 108),Z1594,Z2845,Z4112⟩,⟨Z903,Z2054,(R u121 Z3137 121),Z903⟩,⟨(R Z1124 u94 94),Z2367,Z3778,(R Z1124 u94 94)⟩⟩,⟨⟨(R u65 Z415 65),(R u28 Z1406 28),Z2686,Z4028⟩,⟨(R Z704 u94 94),(R Z1656 u94 94),Z2895,Z4152⟩,⟨Z948,(R Z2164 u108 108),(R Z3208 u94 94),Z948⟩,⟨Z1177,Z2409,Z3877,Z1177⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1226,(R Z2486 u108 108),Z3956⟩,⟨Z485,Z1507,Z2780,Z4057⟩,⟨Z796,Z1850,(R u121 Z2937 121),Z796⟩,⟨Z1012,(R u60 (R u44 Z2233 44) 60),Z3299,Z1012⟩⟩,⟨⟨Z185,(R u121 Z1280 121),Z2579,Z3984⟩,⟨(R Z540 u67 67),Z1580,Z2803,(R u33 Z4087 33)⟩,⟨Z864,(R u101 Z1934 101),(R u121 Z3036 121),Z864⟩,⟨(R Z1070 u69 69),(R u101 Z2317 101),Z3545,(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1392 u92 92),Z2642,Z4005⟩,⟨Z631,Z1600,(R Z2856 u103 103),Z4134⟩,⟨Z907,(R Z2060 u103 103),(R u121 Z3144 121),Z907⟩,⟨(R Z1128 u94 94),Z2371,Z3787,(R Z1128 u94 94)⟩⟩,⟨⟨Z440,(R u28 Z1411 28),(R Z2697 u124 124),Z4033⟩,⟨(R u71 Z736 71),Z1750,Z2899,Z4157⟩,⟨Z958,Z2168,(R (R Z3232 u59 59) u64 64),Z958⟩,⟨Z1197,Z2418,Z3882,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1233,(R u121 Z2523 121),Z3963⟩,⟨Z489,Z1513,Z2786,(R u33 Z4065 33)⟩,⟨Z800,(R Z1865 u108 108),(R u121 Z2941 121),Z800⟩,⟨Z1019,(R u60 (R u44 Z2237 44) 60),Z3306,Z1019⟩⟩,⟨⟨(R Z189 u67 67),(R (R Z1336 u92 92) u94 94),Z2590,Z3991⟩,⟨Z573,Z1584,Z2815,(R u33 Z4095 33)⟩,⟨Z891,(R u101 Z1939 101),(R u121 Z3040 121),Z891⟩,⟨Z1076,Z2345,Z3589,Z1076⟩⟩,⟨⟨(R u71 Z363 71),(R u60 (R u28 Z1398 28) 60),Z2646,Z4015⟩,⟨Z652,Z1606,(R (R Z2880 u52 52) u64 64),Z4140⟩,⟨Z912,(R u121 Z2100 121),(R (R Z3179 u58 58) u64 64),Z912⟩,⟨(R u71 Z1163 71),Z2376,Z3830,(R u71 Z1163 71)⟩⟩,⟨⟨Z470,Z1469,(R u101 Z2732 101),Z4038⟩,⟨(R u71 Z745 71),Z1754,Z2907,(R u71 Z745 71)⟩,⟨(R Z968 u67 67),(R Z2217 u108 108),Z3246,(R Z968 u67 67)⟩,⟨Z1210,(R Z2434 u103 103),Z3941,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 Z1265 121),Z2541,Z3972⟩,⟨Z520,Z1519,Z2792,Z4072⟩,⟨Z804,(R Z1869 u108 108),(R u121 Z2945 121),Z804⟩,⟨Z1023,(R u60 (R u44 Z2242 44) 60),(R Z3316 u124 124),Z1023⟩⟩,⟨⟨Z290,(R (R Z1340 u92 92) u94 94),Z2594,Z3995⟩,⟨(R Z593 u92 92),Z1589,Z2837,Z4106⟩,⟨Z897,Z2011,(R u57 Z3112 57),Z897⟩,⟨Z1103,Z2359,Z3710,Z1103⟩⟩,⟨⟨(R u71 Z368 71),(R u28 Z1402 28),Z2679,(R u33 Z4020 33)⟩,⟨(R Z699 u94 94),Z1641,Z2886,Z4146⟩,⟨Z917,Z2117,(R (R Z3184 u58 58) u64 64),Z917⟩,⟨(R u71 Z1171 71),Z2380,Z3873,(R u71 Z1171 71)⟩⟩,⟨⟨Z477,(R Z1494 u94 94),(R u101 Z2740 101),Z4044⟩,⟨(R u71 Z751 71),(R Z1761 u97 97),(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59),(R u71 Z751 71)⟩,⟨(R u28 Z975 28),(R Z2221 u108 108),Z3260,(R u28 Z975 28)⟩,⟨Z1217,Z2465,Z3945,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1223,(R Z2483 u108 108),Z3953⟩,⟨Z482,Z1502,Z2766,Z4050⟩,⟨Z791,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z2934 121),Z791⟩,⟨Z1006,(R u60 (R u44 Z2229 44) 60),Z3293,Z1006⟩⟩,⟨⟨Z182,(R u121 Z1276 121),(R (R (R Z2567 u34 34) u52 52) u58 58),Z3981⟩,⟨Z529,Z1566,Z2799,Z4078⟩,⟨(R u65 Z849 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2981 121),(R u65 Z849 65)⟩,⟨Z1056,(R u101 Z2311 101),Z3390,Z1056⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1389 u92 92),Z2626,Z4001⟩,⟨Z599,Z1595,Z2847,Z4113⟩,⟨Z904,Z2055,(R u121 Z3138 121),Z904⟩,⟨Z1125,Z2368,Z3780,Z1125⟩⟩,⟨⟨(R u65 Z418 65),(R u60 (R u28 Z1407 28) 60),Z2689,Z4029⟩,⟨(R u7 Z720 7),(R Z1657 u92 92),Z2896,Z4153⟩,⟨Z950,(R Z2165 u108 108),(R Z3209 u94 94),Z950⟩,⟨Z1182,Z2411,Z3879,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1227,(R Z2487 u108 108),Z3958⟩,⟨Z486,Z1508,Z2781,Z4059⟩,⟨Z797,Z1854,(R u121 Z2938 121),Z797⟩,⟨Z1015,(R u44 Z2234 44),Z3300,Z1015⟩⟩,⟨⟨Z186,Z1288,Z2587,(R u33 Z3985 33)⟩,⟨(R Z541 u67 67),Z1581,Z2804,(R u33 Z4089 33)⟩,⟨Z877,(R u101 Z1936 101),(R u121 Z3037 121),Z877⟩,⟨(R Z1072 u69 69),(R u101 Z2320 101),Z3566,(R Z1072 u69 69)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u28 Z1395 28),Z2643,Z4008⟩,⟨Z635,Z1603,(R Z2857 u103 103),Z4136⟩,⟨Z908,(R Z2061 u103 103),(R u121 Z3149 121),Z908⟩,⟨(R u7 Z1145 7),Z2372,Z3826,(R u7 Z1145 7)⟩⟩,⟨⟨Z459,(R u60 (R u28 Z1412 28) 60),(R Z2698 u124 124),Z4034⟩,⟨(R u71 Z739 71),Z1751,Z2900,Z4163⟩,⟨Z961,(R Z2169 u108 108),(R (R Z3233 u59 59) u64 64),Z961⟩,⟨Z1200,Z2420,Z3883,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z1239 57),(R u121 Z2525 121),Z3964⟩,⟨Z490,Z1515,Z2788,Z4067⟩,⟨Z801,(R Z1866 u108 108),(R u121 Z2942 121),Z801⟩,⟨(R Z1020 u92 92),(R u44 Z2238 44),Z3310,(R Z1020 u92 92)⟩⟩,⟨⟨(R Z190 u67 67),(R (R Z1337 u92 92) u94 94),Z2591,Z3992⟩,⟨Z574,Z1585,Z2833,(R u33 Z4099 33)⟩,⟨Z892,(R u101 Z1940 101),(R u121 Z3041 121),Z892⟩,⟨Z1087,Z2348,Z3591,Z1087⟩⟩,⟨⟨(R u71 Z365 71),(R u28 Z1399 28),Z2674,Z4017⟩,⟨Z682,(R u28 Z1607 28),(R (R Z2881 u52 52) u64 64),Z4141⟩,⟨Z913,(R u121 Z2102 121),(R (R Z3180 u58 58) u64 64),Z913⟩,⟨(R u71 Z1165 71),Z2377,Z3833,(R u71 Z1165 71)⟩⟩,⟨⟨Z472,Z1470,(R u101 Z2734 101),Z4041⟩,⟨(R u71 Z746 71),Z1755,Z2909,(R u71 Z746 71)⟩,⟨(R Z969 u67 67),(R Z2218 u108 108),Z3247,(R Z969 u67 67)⟩,⟨Z1212,Z2435,Z3942,Z1212⟩⟩⟩,⟨⟨⟨Z87,(R u121 Z1268 121),(R (R (R (R Z2562 u34 34) u49 49) u52 52) u58 58),Z3973⟩,⟨Z522,Z1520,Z2793,Z4073⟩,⟨(R u65 Z840 65),(R Z1870 u108 108),(R u121 Z2977 121),(R u65 Z840 65)⟩,⟨(R (R (R Z1046 u5 5) u17 17) u53 53),(R u60 (R u44 Z2243 44) 60),Z3331,(R (R (R Z1046 u5 5) u17 17) u53 53)⟩⟩,⟨⟨Z293,Z1341,(R (R (R (R Z2615 u35 35) u49 49) u52 52) u59 59),Z3997⟩,⟨(R (R Z595 u92 92) u108 108),Z1590,Z2839,Z4107⟩,⟨Z899,Z2048,(R u57 Z3118 57),Z899⟩,⟨Z1115,Z2361,Z3757,Z1115⟩⟩,⟨⟨(R u71 Z369 71),(R u60 (R u28 Z1403 28) 60),Z2680,Z4022⟩,⟨(R Z701 u94 94),(R (R Z1653 u92 92) u94 94),Z2887,Z4148⟩,⟨Z944,(R (R (R Z2142 u34 34) u41 41) u58 58),Z3205,Z944⟩,⟨(R u71 Z1172 71),Z2381,Z3874,(R u71 Z1172 71)⟩⟩,⟨⟨Z478,(R Z1495 u94 94),(R u101 Z2742 101),Z4045⟩,⟨Z754,(R Z1763 u97 97),(R u121 Z2930 121),Z754⟩,⟨(R u28 Z981 28),(R u44 Z2224 44),Z3261,(R u28 Z981 28)⟩,⟨Z1219,Z2475,(R u33 Z3946 33),Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1224,(R Z2484 u108 108),Z3954⟩,⟨Z483,Z1504,Z2768,(R u33 Z4051 33)⟩,⟨Z794,Z1818,(R u121 Z2935 121),Z794⟩,⟨Z1008,(R u44 Z2230 44),Z3294,Z1008⟩⟩,⟨⟨Z183,(R u121 Z1277 121),Z2577,Z3982⟩,⟨Z535,Z1568,Z2800,(R u33 Z4079 33)⟩,⟨(R u65 Z851 65),(R u101 Z1932 101),(R u121 Z2982 121),(R u65 Z851 65)⟩,⟨Z1062,(R u101 Z2313 101),Z3525,Z1062⟩⟩,⟨⟨(R u71 Z320 71),(R Z1390 u92 92),Z2639,Z4002⟩,⟨Z602,Z1597,(R Z2853 u103 103),Z4132⟩,⟨Z905,Z2056,(R u121 Z3142 121),Z905⟩,⟨(R Z1126 u94 94),Z2369,Z3784,(R Z1126 u94 94)⟩⟩,⟨⟨(R u65 Z424 65),(R u60 (R u28 Z1409 28) 60),Z2692,Z4030⟩,⟨(R u7 Z725 7),(R (R Z1658 u92 92) u94 94),Z2897,Z4154⟩,⟨Z952,(R Z2166 u108 108),(R Z3210 u94 94),Z952⟩,⟨Z1186,Z2414,Z3880,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1228,(R u121 Z2516 121),Z3959⟩,⟨Z487,Z1509,Z2783,Z4063⟩,⟨Z798,Z1856,(R u121 Z2939 121),Z798⟩,⟨(R Z1017 u92 92),(R u60 (R u44 Z2235 44) 60),Z3304,(R Z1017 u92 92)⟩⟩,⟨⟨Z187,(R Z1313 u58 58),Z2588,Z3987⟩,⟨(R Z545 u67 67),Z1582,Z2806,(R u33 Z4091 33)⟩,⟨Z879,(R u101 Z1937 101),(R u121 Z3038 121),Z879⟩,⟨(R Z1073 u69 69),(R u101 Z2322 101),Z3568,(R Z1073 u69 69)⟩⟩,⟨⟨(R u7 Z344 7),(R u28 Z1396 28),Z2644,Z4009⟩,⟨(R Z647 u69 69),Z1604,(R Z2858 u103 103),Z4138⟩,⟨Z909,(R u121 Z2093 121),(R u121 Z3150 121),Z909⟩,⟨(R u71 Z1158 71),Z2373,Z3827,(R u71 Z1158 71)⟩⟩,⟨⟨Z467,(R u60 (R u28 Z1413 28) 60),(R Z2699 u124 124),Z4035⟩,⟨(R u71 Z740 71),Z1752,Z2901,(R u71 Z740 71)⟩,⟨(R Z964 u67 67),Z2170,(R (R Z3234 u59 59) u64 64),(R Z964 u67 67)⟩,⟨Z1203,(R Z2430 u103 103),Z3939,Z1203⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u57 Z1242 57),(R u121 Z2529 121),(R u33 Z3966 33)⟩,⟨Z491,Z1516,Z2790,Z4070⟩,⟨Z802,Z1867,(R u121 Z2943 121),Z802⟩,⟨(R Z1021 u92 92),(R u60 (R u44 Z2239 44) 60),(R Z3311 u124 124),(R Z1021 u92 92)⟩⟩,⟨⟨Z285,(R Z1338 u92 92),Z2592,Z3993⟩,⟨Z577,Z1586,Z2834,(R u33 Z4101 33)⟩,⟨Z894,(R u101 Z1941 101),Z3105,Z894⟩,⟨Z1094,Z2356,Z3613,Z1094⟩⟩,⟨⟨(R u71 Z366 71),(R u28 Z1400 28),Z2676,Z4018⟩,⟨Z685,(R u28 Z1611 28),(R (R Z2884 u52 52) u64 64),Z4143⟩,⟨Z915,(R u121 Z2106 121),(R (R Z3181 u58 58) u64 64),Z915⟩,⟨(R u71 Z1167 71),Z2378,Z3861,(R u71 Z1167 71)⟩⟩,⟨⟨Z473,Z1473,(R u101 Z2736 101),Z4042⟩,⟨(R u71 Z748 71),Z1758,Z2910,(R u71 Z748 71)⟩,⟨Z970,(R Z2219 u108 108),Z3258,Z970⟩,⟨Z1213,Z2463,Z3943,Z1213⟩⟩⟩,⟨⟨⟨Z178,(R u121 Z1270 121),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3974⟩,⟨Z523,Z1553,Z2795,Z4074⟩,⟨(R u65 Z843 65),(R u101 Z1891 101),(R u121 Z2978 121),(R u65 Z843 65)⟩,⟨Z1050,(R u101 Z2304 101),Z3333,Z1050⟩⟩,⟨⟨(R Z296 u69 69),Z1378,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3998⟩,⟨(R (R Z596 u92 92) u108 108),Z1591,Z2841,Z4108⟩,⟨Z901,Z2049,(R u121 Z3132 121),Z901⟩,⟨Z1121,Z2362,Z3775,Z1121⟩⟩,⟨⟨(R u71 Z370 71),(R u60 (R u28 Z1404 28) 60),Z2683,Z4025⟩,⟨(R Z702 u94 94),(R (R Z1654 u92 92) u94 94),Z2888,Z4149⟩,⟨Z945,Z2150,(R Z3206 u94 94),Z945⟩,⟨(R u71 Z1174 71),Z2382,Z3875,(R u71 Z1174 71)⟩⟩,⟨⟨Z479,(R Z1496 u94 94),Z2748,Z4046⟩,⟨Z787,Z1799,(R u121 Z2931 121),Z787⟩,⟨Z999,(R u60 (R u44 Z2226 44) 60),Z3262,Z999⟩,⟨Z1220,Z2476,Z3948,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1225,Z2485,Z3955⟩,⟨Z484,Z1505,Z2771,Z4053⟩,⟨Z795,Z1847,(R u121 Z2936 121),Z795⟩,⟨Z1009,(R u60 (R u44 Z2231 44) 60),Z3298,Z1009⟩⟩,⟨⟨Z184,(R u121 Z1279 121),Z2578,Z3983⟩,⟨Z538,Z1569,Z2802,(R u33 Z4085 33)⟩,⟨Z859,(R u101 Z1933 101),(R Z2998 u124 124),Z859⟩,⟨Z1064,(R u101 Z2316 101),Z3531,Z1064⟩⟩,⟨⟨(R u71 Z321 71),(R Z1391 u92 92),Z2641,(R u33 Z4003 33)⟩,⟨Z628,Z1598,(R Z2855 u103 103),Z4133⟩,⟨Z906,Z2057,(R u121 Z3143 121),Z906⟩,⟨(R Z1127 u94 94),Z2370,Z3786,(R Z1127 u94 94)⟩⟩,⟨⟨Z436,(R u60 (R u28 Z1410 28) 60),(R Z2694 u124 124),Z4032⟩,⟨(R u71 Z733 71),Z1749,Z2898,Z4156⟩,⟨Z954,(R Z2167 u108 108),Z3211,Z954⟩,⟨Z1195,Z2415,Z3881,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1231,(R u121 Z2519 121),Z3960⟩,⟨Z488,Z1510,Z2784,Z4064⟩,⟨Z799,Z1857,(R u121 Z2940 121),Z799⟩,⟨(R Z1018 u92 92),(R u44 Z2236 44),Z3305,(R Z1018 u92 92)⟩⟩,⟨⟨(R Z188 u67 67),(R (R Z1335 u92 92) u94 94),Z2589,Z3990⟩,⟨Z546,Z1583,Z2811,(R u33 Z4093 33)⟩,⟨Z882,(R u101 Z1938 101),(R u121 Z3039 121),Z882⟩,⟨(R Z1075 u69 69),Z2329,Z3570,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z361 71),(R u28 Z1397 28),Z2645,Z4011⟩,⟨(R Z651 u69 69),Z1605,Z2859,Z4139⟩,⟨Z910,(R u121 Z2096 121),Z3158,Z910⟩,⟨(R u71 Z1161 71),Z2374,Z3829,(R u71 Z1161 71)⟩⟩,⟨⟨Z469,(R u60 (R u28 Z1414 28) 60),(R u101 Z2729 101),(R u33 Z4036 33)⟩,⟨(R u71 Z742 71),Z1753,Z2906,(R u71 Z742 71)⟩,⟨(R Z966 u67 67),Z2211,Z3245,(R Z966 u67 67)⟩,⟨Z1209,(R Z2432 u103 103),Z3940,Z1209⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u57 Z1248 57),(R u121 Z2532 121),Z3968⟩,⟨Z492,Z1518,Z2791,Z4071⟩,⟨Z803,(R Z1868 u108 108),(R u121 Z2944 121),Z803⟩,⟨(R Z1022 u92 92),(R u60 (R u44 Z2240 44) 60),(R Z3312 u124 124),(R Z1022 u92 92)⟩⟩,⟨⟨Z287,(R Z1339 u94 94),Z2593,Z3994⟩,⟨Z583,Z1588,Z2836,Z4105⟩,⟨Z895,Z1957,(R u57 Z3106 57),Z895⟩,⟨Z1098,Z2358,Z3620,Z1098⟩⟩,⟨⟨(R u71 Z367 71),(R u60 (R u28 Z1401 28) 60),Z2677,Z4019⟩,⟨Z696,(R u28 Z1617 28),(R (R Z2885 u52 52) u64 64),Z4145⟩,⟨Z916,(R Z2112 u97 97),(R Z3183 u58 58),Z916⟩,⟨(R u71 Z1169 71),Z2379,Z3866,(R u71 Z1169 71)⟩⟩,⟨⟨Z476,Z1489,(R u101 Z2738 101),Z4043⟩,⟨(R u71 Z749 71),(R Z1760 u97 97),Z2911,(R u71 Z749 71)⟩,⟨(R u28 Z972 28),(R Z2220 u108 108),Z3259,(R u28 Z972 28)⟩,⟨Z1215,Z2464,Z3944,Z1215⟩⟩⟩,⟨⟨⟨Z179,(R u121 Z1271 121),(R (R (R Z2564 u34 34) u49 49) u52 52),Z3976⟩,⟨Z525,Z1557,Z2796,Z4075⟩,⟨(R u65 Z845 65),(R u101 Z1892 101),(R u121 Z2979 121),(R u65 Z845 65)⟩,⟨Z1051,(R u101 Z2307 101),Z3341,Z1051⟩⟩,⟨⟨(R Z297 u69 69),Z1381,(R (R (R (R Z2618 u35 35) u49 49) u52 52) u59 59),Z3999⟩,⟨(R (R Z597 u92 92) u108 108),Z1592,Z2843,Z4110⟩,⟨Z902,Z2051,(R u121 Z3136 121),Z902⟩,⟨(R Z1123 u94 94),Z2366,Z3776,(R Z1123 u94 94)⟩⟩,⟨⟨Z386,(R u28 Z1405 28),Z2685,Z4026⟩,⟨(R Z703 u94 94),(R (R Z1655 u92 92) u94 94),Z2889,Z4151⟩,⟨Z947,Z2161,(R Z3207 u94 94),Z947⟩,⟨(R u71 Z1175 71),(R (R Z2404 u39 39) u45 45),Z3876,(R u71 Z1175 71)⟩⟩,⟨⟨Z480,(R Z1497 u94 94),Z2753,Z4048⟩,⟨Z788,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z2932 121),Z788⟩,⟨Z1000,(R u44 Z2227 44),Z3263,Z1000⟩,⟨Z1221,Z2477,Z3951,Z1221⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2483658 ok2483658)
