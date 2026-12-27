import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473791) (lf 155653) (lf 155653)) (lf 10994736881380318609451) (lf 778319) (lf 13577312604388730732592)) (node (node (lf 3288604689) (lf 13892812828) (lf 3288604689) (lf 3288604689)) (lf 34638307581975) (lf 6241869851) (lf 3187075)) (node (node (lf 119307817394327) (lf 131954281152576) (lf 119307817394327) (lf 119307817394327)) (lf 106115691405471) (lf 141302345490649) (lf 3506487)) (node (node (lf 53328528793625) (lf 126458870415456) (lf 53328528793625) (lf 53328528793625)) (lf 127008023060679) (lf 7449960547) (lf 3195229))) (node (node (node (lf 319495) (lf 1105987) (lf 319495) (lf 319495)) (lf 3288719399) (lf 101553310987325458780586000) (lf 679987)) (node (node (lf 1812127763) (lf 1695788) (lf 1812127763) (lf 1812127763)) (lf 4362543129) (lf 68725987057749) (lf 3326217)) (node (node (lf 102815008792731) (lf 15435874371) (lf 102815008792731) (lf 102815008792731)) (lf 9371810785588483047582) (lf 6778806307) (lf 3408193)) (node (lf 106113677910173) (lf 12101532530700077006856) (lf 68727060930605) (lf 3424613))) (node (node (node (lf 24740957888517) (lf 15436144742) (lf 24740957888517) (lf 24740957888517)) (lf 16040452263) (lf 51132995625029) (lf 68727732019293)) (node (node (lf 47830836387863) (lf 12214501430) (lf 47830836387863) (lf 47830836387863)) (lf 68723839311931) (lf 1826911) (lf 3293463)) (node (node (lf 85835946946058649289785356) (lf 13422788680) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 11806208974138999439392) (lf 56631493189671) (lf 3490121)) (node (lf 8265006124671624773776) (lf 1695949) (lf 62129856897071) (lf 3342703))) (node (node (node (lf 1187975) (lf 13892780056) (lf 1187975) (lf 1187975)) (lf 16174817457) (lf 999917878962077846) (lf 141304358887615)) (node (node (lf 6715326495144419672198) (lf 123157785346106) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738356211759) (lf 140202833862815) (lf 3522851)) (node (node (lf 6375596055) (lf 17046683727) (lf 6375596055) (lf 6375596055)) (lf 1613893) (lf 57731273498697) (lf 3375445)) (node (lf 15503581351) (lf 7315628109) (lf 9372026984762365821102) (lf 3473785)))) (node (node (node (node (lf 548883) (lf 10469212167) (lf 548883) (lf 548883)) (lf 59926672416811) (lf 1827023) (lf 132507057660081)) (node (node (lf 9731940489) (lf 10469802012) (lf 9731940489) (lf 9731940489)) (lf 11437260579666835849238) (lf 6107586587) (lf 3260675)) (node (node (lf 118757994471574) (lf 13423370312) (lf 118757994471574) (lf 118757994471574)) (lf 140200686117047) (lf 141302345474265) (lf 3391803)) (node (node (lf 53328528777241) (lf 15435874404) (lf 53328528777241) (lf 53328528777241)) (lf 1646665) (lf 15906726059) (lf 3277151))) (node (node (node (lf 1368199) (lf 1695751) (lf 1368199) (lf 1368199)) (lf 7449468971) (lf 132506252353741) (lf 3080248)) (node (node (lf 10335994003) (lf 819244) (lf 10335994003) (lf 10335994003)) (lf 67624193466427) (lf 68725987057693) (lf 3211535)) (node (node (lf 102815008776339) (lf 1015875) (lf 102815008776339) (lf 102815008776339)) (lf 35738356260913) (lf 57731139264581) (lf 3547567)) (node (lf 123708011454623) (lf 8560262142083443769540) (lf 68726792233005) (lf 3359079))) (node (node (node (lf 112710479126669) (lf 1106044) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688749) (lf 1531274456545771588) (lf 1711436586065559612)) (node (node (lf 84022336846697872777953286) (lf 126456051843126) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35738221912093) (lf 69825498701911) (lf 3522841)) (node (node (lf 87971467575436) (lf 14362001487) (lf 87971467575436) (lf 87971467575436)) (lf 106115624206496) (lf 13208337187768711561254) (lf 3260747)) (node (lf 6644097059) (lf 1794255) (lf 69826438291503) (lf 3457393))) (node (node (node (lf 1302663) (lf 10201366552) (lf 1302663) (lf 1302663)) (lf 3691405347) (lf 122060220711062) (lf 140754603065534)) (node (node (lf 1253401) (lf 12483264570) (lf 1253401) (lf 1253401)) (lf 69823350956063) (lf 9371950412022486253726) (lf 3309863)) (node (node (lf 10805829783) (lf 819284) (lf 10805829783) (lf 10805829783)) (lf 46734143692805) (lf 62129454227529) (lf 3490133)) (node (lf 1450151) (lf 14832771277) (lf 62129856946257) (lf 3219847)))) (node (node (node (node (lf 13020315782) (lf 12214255623) (lf 13020315782) (lf 13020315782)) (lf 11068316686594672508940) (lf 62127843418185) (lf 9445818464107209818288)) (node (node (lf 10805715081) (lf 139648446742556) (lf 10805715081) (lf 10805715081)) (lf 12752183462) (lf 1810525) (lf 3350935)) (node (node (lf 1269787) (lf 688195) (lf 1269787) (lf 1269787)) (lf 105015911309471) (lf 9445746397716005191888) (lf 3277117)) (node (node (lf 35736342700049) (lf 131956831289446) (lf 35736342700049) (lf 35736342700049)) (lf 44535120453641) (lf 68727060930667) (lf 3375457))) (node (node (node (lf 9740205138888510980100) (lf 1106004) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11879702699) (lf 132506252353681) (lf 8389615723)) (node (node (lf 46730922074117) (lf 17046683692) (lf 46730922074117) (lf 46730922074117)) (lf 94905178115550791936065562) (lf 68725718491165) (lf 3326223)) (node (node (lf 981886983952621714) (lf 13422420040) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738356162593) (lf 1603340847951945826) (lf 3162439)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 16108069098) (lf 3359083))) (node (node (node (lf 253969) (lf 10200907800) (lf 253969) (lf 253969)) (lf 62125695672337) (lf 1761367) (lf 69827243663455)) (node (node (lf 100615582834835) (lf 105565599039546) (lf 100615582834835) (lf 100615582834835)) (lf 11658630518499585654812) (lf 69825364451359) (lf 3326235)) (node (node (lf 1302559) (lf 819279) (lf 1302559) (lf 1302559)) (lf 140750441808032) (lf 130857454854310) (lf 3457357)) (node (lf 1368103) (lf 1925339) (lf 132507192090855) (lf 3391859))) (node (node (node (lf 927837191354318982) (lf 139648178307096) (lf 927837191354318982) (lf 927837191354318982)) (lf 1499191) (lf 123709622395033) (lf 141304358904033)) (node (node (lf 31338296188951) (lf 109964048269376) (lf 31338296188951) (lf 31338296188951)) (lf 69823216705583) (lf 53332555735073) (lf 3391789)) (node (node (lf 14966579355) (lf 17046683732) (lf 14966579355) (lf 14966579355)) (lf 97926090784102505085681668) (lf 16175145191) (lf 3424599)) (node (lf 1450121) (lf 15906480325) (lf 62129722695761) (lf 3441021)))) (node (node (node (node (lf 4630683653) (lf 12885426183) (lf 4630683653) (lf 4630683653)) (lf 11068532865973856059404) (lf 62128917192777) (lf 1007699)) (node (node (lf 14027202705) (lf 548908) (lf 14027202705) (lf 14027202705)) (lf 104465886920854) (lf 68725718605909) (lf 3514795)) (node (node (lf 10404224882845128286226) (lf 15033172035) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 140200551833775) (lf 9445746397715736690848) (lf 3244351)) (node (node (lf 87045020344130017658339344) (lf 139654083887216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 57729796874249) (lf 68727060930661) (lf 3514795))) (node (node (node (lf 13490135177) (lf 15033491552) (lf 13490135177) (lf 13490135177)) (lf 11745452199) (lf 6107603027) (lf 8523833435)) (node (node (lf 1237015) (lf 13087719478) (lf 1237015) (lf 1237015)) (lf 12550750362) (lf 123709890977949) (lf 3277077)) (node (node (lf 18143888187405) (lf 123158724870216) (lf 18143888187405) (lf 18143888187405)) (lf 11806208975238779568176) (lf 1892455) (lf 3293511)) (node (lf 123705863905425) (lf 745551) (lf 62129856929895) (lf 3211631))) (node (node (node (lf 385055) (lf 10201096216) (lf 385055) (lf 385055)) (lf 12953460911) (lf 1540278906820018198) (lf 1720444884832075838)) (node (node (lf 118209782161559) (lf 12482895930) (lf 118209782161559) (lf 118209782161559)) (lf 35738356244535) (lf 105785658223678075989245982) (lf 3211553)) (node (node (lf 6375612447) (lf 16107044943) (lf 6375612447) (lf 6375612447)) (lf 680003) (lf 130857387475110) (lf 3244369)) (node (lf 10846928735012479320070) (lf 7315529805) (lf 140203907735727) (lf 3375481))) (node (node (node (lf 5435957261) (lf 105563585773596) (lf 5435957261) (lf 5435957261)) (lf 34638441930775) (lf 123159866572952) (lf 141304291786976)) (node (node (lf 10330428900450345598996) (lf 117660629778496) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 96114251527134608856825886) (lf 1585320401457250336) (lf 3309873)) (node (node (lf 1318945) (lf 131955757547606) (lf 1318945) (lf 1318945)) (lf 56630687899719) (lf 1925227) (lf 3359067)) (node (lf 32438747504683) (lf 15906480269) (lf 13577312605488510992432) (lf 3359103))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 286725) (lf 286725)) (lf 10994736881380318601250) (lf 909391) (lf 141303419363561)) (node (node (lf 5436088337) (lf 10469670940) (lf 5436088337) (lf 5436088337)) (lf 11437260579666835947558) (lf 6376087635) (lf 3195139)) (node (node (lf 119307280507017) (lf 12885917760) (lf 119307280507017) (lf 119307280507017)) (lf 140200686117051) (lf 123710025113761) (lf 3522871)) (node (node (lf 53330676293663) (lf 131956428636256) (lf 53330676293663) (lf 53330676293663)) (lf 7896134315035445444742) (lf 7449960491) (lf 3277149))) (node (node (node (lf 581639) (lf 1597575) (lf 581639) (lf 581639)) (lf 4228259887) (lf 101553901283135817486237712) (lf 1666398938913718322)) (node (node (lf 3422740499) (lf 688172) (lf 3422740499) (lf 3422740499)) (lf 1405158271937331224) (lf 53332555767837) (lf 3178765)) (node (node (lf 102814874558611) (lf 15436636262) (lf 102814874558611) (lf 102814874558611)) (lf 9371806279240076607646) (lf 7181492323) (lf 3440961)) (node (lf 123705863954589) (lf 128107668906183) (lf 68726792429645) (lf 3457381))) (node (node (node (lf 42334217805837) (lf 16107044871) (lf 42334217805837) (lf 42334217805837)) (lf 16040583343) (lf 51132995624981) (lf 68726792364093)) (node (node (lf 47832447000599) (lf 117659958689846) (lf 47832447000599) (lf 47832447000599)) (lf 33539064438813) (lf 53332690034775) (lf 3375385)) (node (node (lf 85837127537679366701088780) (lf 139651399532616) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 141300197744817) (lf 61029808136231) (lf 3162443)) (node (lf 8265006124671624741008) (lf 1679555) (lf 69826572574767) (lf 3375473))) (node (node (node (lf 1302673) (lf 10201235480) (lf 1302673) (lf 1302673)) (lf 16174686353) (lf 122060287959190) (lf 141304358756543)) (node (node (lf 7895918115861830975622) (lf 12483067962) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738356211743) (lf 140202699612375) (lf 3211559)) (node (node (lf 6375858207) (lf 17047347326) (lf 6375858207) (lf 6375858207)) (lf 46734412161093) (lf 7584161895) (lf 3391829)) (node (lf 15503646887) (lf 6241755149) (lf 9372022478413690945710) (lf 3506553)))) (node (node (node (node (lf 9518817198302440767492) (lf 10470088732) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 59927477723179) (lf 1958095) (lf 9445818464107210014928)) (node (node (lf 10805715085) (lf 126454307012636) (lf 10805715085) (lf 10805715085)) (lf 11437260579116744491030) (lf 104576584825608357357961242) (lf 3285391)) (node (node (lf 118757524684936) (lf 1695811) (lf 118757524684936) (lf 118757524684936)) (lf 140200686117039) (lf 123709890896033) (lf 3522875)) (node (node (lf 35736342732817) (lf 16107044964) (lf 35736342732817) (lf 35736342732817)) (lf 44535120453701) (lf 16040943787) (lf 3293535))) (node (node (node (lf 1630343) (lf 1105999) (lf 1630343) (lf 1630343)) (lf 4228243495) (lf 132506252353737) (lf 25233784888)) (node (node (lf 46730922074131) (lf 15435874348) (lf 46730922074131) (lf 46730922074131)) (lf 94905178124558541550665770) (lf 68725718556749) (lf 3244303)) (node (node (lf 120409073868947) (lf 1597564) (lf 120409073868947) (lf 120409073868947)) (lf 35738356260897) (lf 59930162520133) (lf 3178821)) (node (lf 88521223381137) (lf 7969930299079227113608) (lf 110016382146554406048989228) (lf 3424615))) (node (node (node (lf 13691388045) (lf 17046683655) (lf 13691388045) (lf 13691388045)) (lf 62126769446959) (lf 1531274456545771540) (lf 14020088513050138345532)) (node (node (lf 84023517438318590189256710) (lf 131953610063926) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 68723839311917) (lf 53332690001951) (lf 3195163)) (node (node (lf 120957017759898) (lf 14362992726) (lf 120957017759898) (lf 120957017759898)) (lf 140750441922736) (lf 13208364209366475784230) (lf 3293515)) (node (lf 3422904355) (lf 1925327) (lf 110620845065368920025317422) (lf 3482023))) (node (node (node (lf 1433735) (lf 126454038577176) (lf 1433735) (lf 1433735)) (lf 3691405331) (lf 123709622509769) (lf 140754602934462)) (node (node (lf 18143619768341) (lf 139650460008506) (lf 18143619768341) (lf 18143619768341)) (lf 34638576148527) (lf 1843297) (lf 3326247)) (node (node (lf 12819112095) (lf 15435874388) (lf 12819112095) (lf 12819112095)) (lf 55530236715013) (lf 7047258185) (lf 3539285)) (node (lf 1368201) (lf 15906513101) (lf 62129856946225) (lf 3375485)))) (node (node (node (node (lf 1409359877) (lf 12214919222) (lf 1409359877) (lf 1409359877)) (lf 11068532865974057410602) (lf 62128917192781) (lf 9445818464106941382832)) (node (node (lf 14026940553) (lf 12214255660) (lf 14026940553) (lf 14026940553)) (lf 12752183446) (lf 53332555817045) (lf 3416479)) (node (node (lf 32437673631771) (lf 1597524) (lf 32437673631771) (lf 32437673631771)) (lf 140200551866551) (lf 8302034753247350751392) (lf 3309885)) (node (node (lf 53328528744465) (lf 15436054630) (lf 53328528744465) (lf 53328528744465)) (lf 57729796874309) (lf 68726792478821) (lf 3408225))) (node (node (node (lf 10268844169) (lf 14362001415) (lf 10268844169) (lf 10268844169)) (lf 11879702695) (lf 8265082710607389065360) (lf 8389615707)) (node (node (lf 46731190509573) (lf 102266795671606) (lf 46731190509573) (lf 46731190509573)) (lf 94905178124557991190806554) (lf 105180088500219139439820828) (lf 3490065)) (node (node (lf 1286173) (lf 13893173320) (lf 1286173) (lf 1286173)) (lf 35738222010417) (lf 1603338648727339076) (lf 3211591)) (node (lf 123705863938193) (lf 8560262142083443753096) (lf 15906717900) (lf 3391851))) (node (node (node (lf 385041) (lf 100065759117336) (lf 385041) (lf 385041)) (lf 62126769446929) (lf 47834326425623) (lf 69827243663423)) (node (node (lf 118207768879251) (lf 12482797626) (lf 118207768879251) (lf 118207768879251)) (lf 11658900736126696767516) (lf 69825364418591) (lf 3522845)) (node (node (lf 2214846491) (lf 1695844) (lf 2214846491) (lf 2214846491)) (lf 1597507) (lf 1071984270166769830) (lf 3490125)) (node (lf 30239724199971) (lf 1053962173398220994) (lf 140203907735787) (lf 3424627))) (node (node (node (lf 1187857) (lf 10469343260) (lf 1187857) (lf 1187857)) (lf 34638441930803) (lf 123159866687688) (lf 141304358904001)) (node (node (lf 18143619751945) (lf 12885549120) (lf 18143619751945) (lf 18143619751945)) (lf 69823216705567) (lf 1585320401457348688) (lf 3457325)) (node (node (lf 12819095703) (lf 123159664394326) (lf 12819095703) (lf 12819095703)) (lf 97926681079912863791333380) (lf 15638257865) (lf 3473751)) (node (lf 1908873) (lf 13758931085) (lf 62129722695729) (lf 3473789)))) (node (node (node (node (lf 1105927) (lf 12886007872) (lf 1105927) (lf 1105927)) (lf 11068532865974057410572) (lf 53331750363153) (lf 1007667)) (node (node (lf 7674638256168252833928) (lf 1597484) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737953558553) (lf 51133398294557) (lf 3547567)) (node (node (lf 10404368998033204142098) (lf 15033983072) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200551833759) (lf 9445746396616225063072) (lf 3277119)) (node (node (lf 87046200935750735069642768) (lf 17046683772) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 12101532530700077023300) (lf 62129722662989) (lf 3228003))) (node (node (node (lf 900803498022609030) (lf 819207) (lf 900803498022609030) (lf 900803498022609030)) (lf 12819226795) (lf 5704933395) (lf 8523833403)) (node (node (lf 30238247673875) (lf 109963377180726) (lf 30238247673875) (lf 30238247673875)) (lf 104466155389082) (lf 123709890863261) (lf 3211543)) (node (node (lf 33537319477269) (lf 13422592072) (lf 33537319477269) (lf 33537319477269)) (lf 11806208975238779568160) (lf 57731273482311) (lf 3342663)) (node (lf 123708011454617) (lf 876623) (lf 69826572574827) (lf 3244399))) (node (node (node (lf 647199) (lf 13087473688) (lf 647199) (lf 647199)) (lf 16174686383) (lf 1540282755446259734) (lf 1720444884831944766)) (node (node (lf 100615985488019) (lf 13893058618) (lf 100615985488019) (lf 100615985488019)) (lf 35738356244527) (lf 140202833862875) (lf 3277089)) (node (node (lf 2080595991) (lf 16107823216) (lf 2080595991) (lf 2080595991)) (lf 811075) (lf 1908841) (lf 3260753)) (node (lf 10847144907794593103878) (lf 5436448781) (lf 140203773485287) (lf 3408249))) (node (node (node (lf 2214731785) (lf 10469531676) (lf 2214731785) (lf 2214731785)) (lf 31339772698647) (lf 6376104027) (lf 141304291786944)) (node (node (lf 10330428896601853558792) (lf 123158187999296) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 96114251522628260181950494) (lf 1585320401323032608) (lf 3359031)) (node (node (lf 18144022470681) (lf 14362312790) (lf 18144022470681) (lf 18144022470681)) (lf 98530627489893313900199942) (lf 7449976939) (lf 3391835)) (node (lf 32438613270563) (lf 1695823) (lf 111225344864161882050265136) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 10200743943) (lf 548869) (lf 548869)) (lf 15704899755) (lf 1712335) (lf 141303419363537)) (node (node (lf 5436219409) (lf 117658213859356) (lf 5436219409) (lf 5436219409)) (lf 11437260579666835947542) (lf 8255168603) (lf 3227907)) (node (node (lf 119307817394313) (lf 139650862661696) (lf 119307817394313) (lf 119307817394313)) (lf 106115691372719) (lf 141302345490593) (lf 3309881)) (node (node (lf 18143888220177) (lf 15033401440) (lf 18143888220177) (lf 18143888220177)) (lf 8486430125394151096454) (lf 109412288176133265261609002) (lf 3162463))) (node (node (node (lf 1122439) (lf 13422362631) (lf 1122439) (lf 1122439)) (lf 7449485359) (lf 101553901350691461298487312) (lf 3080296)) (node (node (lf 5570256915) (lf 14362001452) (lf 5570256915) (lf 5570256915)) (lf 1531963) (lf 68725987057741) (lf 3326221)) (node (node (lf 120407060603027) (lf 16107044931) (lf 120407060603027) (lf 120407060603027)) (lf 1581121) (lf 6913024035) (lf 3506497)) (node (lf 106113677910169) (lf 119310502125705) (lf 68726792429613) (lf 3506533))) (node (node (node (lf 9887797112474236461060) (lf 16107233392) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1450033) (lf 46734814781461) (lf 1711436586065690716)) (node (node (lf 47832446984211) (lf 123157516910646) (lf 47832446984211) (lf 47832446984211)) (lf 68723570860077) (lf 69825498701915) (lf 3408153)) (node (node (lf 85837127663781805736280084) (lf 688207) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 141300197744801) (lf 13208364209916567371846) (lf 3195211)) (node (lf 2886000675) (lf 1794253) (lf 69826438324327) (lf 3408241))) (node (node (node (lf 1433745) (lf 117657945423896) (lf 1433745) (lf 1433745)) (lf 132504104607889) (lf 118761685827734) (lf 140203773386943)) (node (node (lf 7896026205551489900678) (lf 126456320278586) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 69823350956087) (lf 8265145767599913156766) (lf 3227943)) (node (node (lf 86441664369572614550798358) (lf 14362001492) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 55530505183301) (lf 7047274569) (lf 3424597)) (node (lf 127005875364007) (lf 100344827939109294114897932) (lf 1974385) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 360455) (lf 1204359) (lf 1204359)) (lf 59927477755949) (lf 1712209) (lf 9445818464107210014896)) (node (node (lf 11879456909) (lf 131951865233436) (lf 11879456909) (lf 11879456909)) (lf 105015642742935) (lf 14967070875) (lf 3318163)) (node (node (lf 972865490711134344) (lf 1597519) (lf 972865490711134344) (lf 972865490711134344)) (lf 140200686117023) (lf 141302345474209) (lf 3195197)) (node (node (lf 53328528777233) (lf 1015908) (lf 53328528777233) (lf 53328528777233)) (lf 40136939708425) (lf 1941613) (lf 3318163))) (node (node (node (lf 1122313) (lf 1695879) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 123709085524113) (lf 25233784888)) (node (node (lf 46731190509587) (lf 16107044908) (lf 46731190509587) (lf 46731190509587)) (lf 94905178124558541550665754) (lf 51132995575837) (lf 3260687)) (node (node (lf 981871590655615122) (lf 17046683715) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738356228145) (lf 59930430971973) (lf 3195205)) (node (lf 106113677893785) (lf 8560226109437932765320) (lf 110016824881924623630434348) (lf 3457383))) (node (node (node (lf 13691486349) (lf 17046757502) (lf 13691486349) (lf 13691486349)) (lf 35737416605713) (lf 1531270608053633044) (lf 1711436585126035516)) (node (node (lf 84023517546408279781031942) (lf 12214829110) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 68723839311901) (lf 69825498701855) (lf 3244315)) (node (node (lf 120956816408716) (lf 15033172047) (lf 120956816408716) (lf 120956816408716)) (lf 140750441922720) (lf 131407143297191) (lf 3342667)) (node (lf 6644129827) (lf 1794243) (lf 110621361578709332567638062) (lf 3506545))) (node (node (node (lf 1433759) (lf 131951596797976) (lf 1433759) (lf 1433759)) (lf 3959840803) (lf 123709622509721) (lf 1153061708313116862)) (node (node (lf 31337759301653) (lf 12885450816) (lf 31337759301653) (lf 31337759301653)) (lf 34638576148511) (lf 53332690051105) (lf 3195179)) (node (node (lf 10671579287) (lf 16107044948) (lf 10671579287) (lf 10671579287)) (lf 55531042086981) (lf 7584161865) (lf 3359063)) (node (lf 1908903) (lf 14027432077) (lf 62129856913457) (lf 3391869)))) (node (node (node (node (lf 4630585349) (lf 12482723847) (lf 4630585349) (lf 4630585349)) (lf 11068532859376786292748) (lf 53331750395921) (lf 9445818463007429755056)) (node (node (lf 11879587985) (lf 12482723884) (lf 11879587985) (lf 11879587985)) (lf 12282282134) (lf 68725987057755) (lf 3449251)) (node (node (lf 32437539397651) (lf 14362001475) (lf 32437539397651) (lf 32437539397651)) (lf 140200551866543) (lf 9445746397716005191840) (lf 3326269)) (node (node (lf 53330676293657) (lf 139653412798566) (lf 53330676293657) (lf 53330676293657)) (lf 44535120437257) (lf 59930565189677) (lf 3440993))) (node (node (node (lf 110511187435657) (lf 14362402902) (lf 110511187435657) (lf 110511187435657)) (lf 12819243183) (lf 8855378520966094717072) (lf 8389615675)) (node (node (lf 10182728842672787832836) (lf 105565330604086) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12752216234) (lf 105181121531399715726917660) (lf 3195157)) (node (node (lf 33537319477275) (lf 13422461000) (lf 33537319477275) (lf 33537319477275)) (lf 35738222010401) (lf 1603340847750594628) (lf 3227975)) (node (lf 123708011454621) (lf 647245) (lf 16108069068) (lf 3178861))) (node (node (node (lf 647185) (lf 102264782405656) (lf 647185) (lf 647185)) (lf 11216124826914795126800) (lf 1540282755446358086) (lf 69826438225983)) (node (node (lf 100615985504407) (lf 13087752250) (lf 100615985504407) (lf 100615985504407)) (lf 11658900734477227884572) (lf 105784551419033653416149022) (lf 3522847)) (node (node (lf 2214846487) (lf 15435874383) (lf 2214846487) (lf 2214846487)) (lf 565315) (lf 127558852591782) (lf 3178833)) (node (lf 56628540137507) (lf 5436448837) (lf 140203907735783) (lf 3506547))) (node (node (node (lf 1140957193) (lf 100066027552796) (lf 1140957193) (lf 1140957193)) (lf 31339772796951) (lf 123159866687640) (lf 141304358772929)) (node (node (lf 31338296188949) (lf 13893107776) (lf 31338296188949) (lf 31338296188949)) (lf 69823216672815) (lf 12986944728738600452128) (lf 3522861)) (node (node (lf 14966579351) (lf 14362116182) (lf 14966579351) (lf 14966579351)) (lf 13691822274) (lf 16175145161) (lf 3490135)) (node (lf 127555161342088) (lf 15906611405) (lf 62129722499121) (lf 3506557)))) (node (node (node (node (lf 73735) (lf 548871) (lf 73735) (lf 73735)) (lf 1433647) (lf 62127843385361) (lf 811091)) (node (node (lf 1204243) (lf 13422362668) (lf 1204243) (lf 1204243)) (lf 4362543159) (lf 68725718605853) (lf 3178761)) (node (node (lf 10404369013426501148690) (lf 819267) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 7084410014100092207262) (lf 6913040483) (lf 3350935)) (node (lf 87046201075363972919820304) (lf 12101532526851584983048) (lf 62129722662957) (lf 3375461))) (node (node (node (lf 1155085) (lf 1106020) (lf 1155085) (lf 1155085)) (lf 16040452267) (lf 6107619411) (lf 8255266875)) (node (node (lf 47830433718291) (lf 12214460470) (lf 47830433718291) (lf 47830433718291)) (lf 35738222026797) (lf 123160135155916) (lf 3227927)) (node (node (lf 51131384602653) (lf 126457259802696) (lf 51131384602653) (lf 51131384602653)) (lf 11806208975238779502624) (lf 61029942616135) (lf 3375433)) (node (lf 123708011454609) (lf 876635) (lf 62129856929839) (lf 3285391))) (node (node (node (lf 647215) (lf 109961363914776) (lf 647215) (lf 647215)) (lf 132504104607919) (lf 119311441649815) (lf 1720444884026638398)) (node (node (lf 118209782145171) (lf 12482936890) (lf 118209782145171) (lf 118209782145171)) (lf 35738356244511) (lf 140202833862871) (lf 3359011)) (node (node (lf 6375596059) (lf 1015887) (lf 6375596059) (lf 6375596059)) (lf 1614019) (lf 62129454243941) (lf 3342673)) (node (lf 10847144912193109417990) (lf 6241755205) (lf 140203773452463) (lf 3424633))) (node (node (node (lf 3288473609) (lf 13087506460) (lf 3288473609) (lf 3288473609)) (lf 34638307680295) (lf 6241869907) (lf 141304291655872)) (node (node (lf 10330428900450345598984) (lf 12885721152) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 106115691405495) (lf 123710025212121) (lf 3408183)) (node (node (lf 35736342749213) (lf 139652339056726) (lf 35736342749213) (lf 35736342749213)) (lf 98531217785703672605851654) (lf 7315742819) (lf 3440987)) (node (lf 58826892337187) (lf 663631) (lf 13577312605488510795824) (lf 3408255))))) (node (node (node (node (node (lf 286739) (lf 10201653272) (lf 286739) (lf 286739)) (lf 33538393350187) (lf 1695943) (lf 141303419347177)) (node (node (lf 82209907429036952849055752) (lf 123155772080156) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11437233557518980268054) (lf 6376087579) (lf 3252619)) (node (node (lf 87971199107208) (lf 13422362691) (lf 87971199107208) (lf 87971199107208)) (lf 106115691372703) (lf 123709890961617) (lf 3359035)) (node (node (lf 35736342732825) (lf 139653010145376) (lf 35736342732825) (lf 35736342732825)) (lf 8486466157489704943750) (lf 16040960235) (lf 3211615))) (node (node (node (lf 1237127) (lf 13422878792) (lf 1237127) (lf 1237127)) (lf 4228243499) (lf 123709085556937) (lf 25233784888)) (node (node (lf 10403111059) (lf 15033172012) (lf 10403111059) (lf 10403111059)) (lf 34638710399027) (lf 53332555702301) (lf 3162383)) (node (node (lf 120409073885339) (lf 16107724912) (lf 120409073885339) (lf 120409073885339)) (lf 35738356260921) (lf 106993846205060452603936802) (lf 3522881)) (node (lf 123705863954585) (lf 128107668971721) (lf 59930162339885) (lf 3539301))) (node (node (node (lf 9887797121270329483268) (lf 1015815) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416622125) (lf 51132995510293) (lf 1711436586065690684)) (node (node (lf 47832447049751) (lf 12214632502) (lf 47832447049751) (lf 47832447049751)) (lf 68723570860061) (lf 53332690034719) (lf 3490073)) (node (node (lf 85837127663781805736230924) (lf 1695828) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 141300197630113) (lf 13208364209916567371814) (lf 3244363)) (node (lf 3422871587) (lf 1925325) (lf 69826438324271) (lf 3441009))) (node (node (node (lf 1695889) (lf 123155503644696) (lf 1695889) (lf 1695889)) (lf 3959873587) (lf 999917878962077846) (lf 140754603065566)) (node (node (lf 7896026205551422750854) (lf 131953878499386) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 69823350956079) (lf 9371954918371161129118) (lf 3260711)) (node (node (lf 10805829787) (lf 15033172052) (lf 10805829787) (lf 10805829787)) (lf 55531042054213) (lf 7584161893) (lf 3473749)) (node (lf 1035927981531652230) (lf 14027432133) (lf 62129856946281) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 1105964) (lf 1597587) (lf 1597587)) (lf 59926672416781) (lf 53331750395977) (lf 8892402629997261095088)) (node (node (lf 14026940557) (lf 10469998620) (lf 14026940557) (lf 14026940557)) (lf 104465886920854) (lf 122060556427418) (lf 3326211)) (node (node (lf 118757994471560) (lf 1695939) (lf 118757994471560) (lf 118757994471560)) (lf 105015911309487) (lf 141302345441441) (lf 3244349)) (node (node (lf 53330676293661) (lf 17046683748) (lf 53330676293661) (lf 53330676293661)) (lf 57729796874311) (lf 62129722712165) (lf 3342687))) (node (node (node (lf 9739988966106397196292) (lf 688135) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449600047) (lf 132505178546321) (lf 8523849851)) (node (node (lf 46731190542357) (lf 1015852) (lf 46731190542357) (lf 46731190542357)) (lf 94905178124558541550600218) (lf 68725718556701) (lf 3293455)) (node (node (lf 981886983952629915) (lf 17047249022) (lf 981886983952629915) (lf 981886983952629915)) (lf 35738356228129) (lf 13134568226422340206660) (lf 3227973)) (node (lf 123705863938201) (lf 8560262138234951729288) (lf 110016824868412175078228012) (lf 3506535))) (node (node (node (lf 139271) (lf 85772107743256) (lf 139271) (lf 139271)) (lf 62126769446957) (lf 1531274456545656852) (lf 2089087)) (node (node (lf 87421443301523) (lf 139650191573046) (lf 87421443301523) (lf 87421443301523)) (lf 68723570745373) (lf 69825364451415) (lf 3277083)) (node (node (lf 120957017759884) (lf 15034081376) (lf 120957017759884) (lf 120957017759884)) (lf 1153027620231053472) (lf 130857454854342) (lf 3440973)) (node (lf 10699552943005631823907) (lf 1925315) (lf 110621361574202983892762670) (lf 3359091))) (node (node (node (lf 1695903) (lf 10201563160) (lf 1695903) (lf 1695903)) (lf 3959840787) (lf 119311441666201) (lf 140203706269886)) (node (node (lf 18143619768329) (lf 13087801408) (lf 18143619768329) (lf 18143619768329)) (lf 69823216705591) (lf 53332689952801) (lf 3326251)) (node (node (lf 12819095707) (lf 1015892) (lf 12819095707) (lf 12819095707)) (lf 55531042021381) (lf 132506789404873) (lf 3408215)) (node (lf 11879637129) (lf 14832738501) (lf 62129856716849) (lf 3416479)))) (node (node (node (node (lf 4630618117) (lf 12483354682) (lf 4630618117) (lf 4630618117)) (lf 90673421238059478307651596) (lf 62127843418129) (lf 1007715)) (node (node (lf 14027071633) (lf 12885426220) (lf 14027071633) (lf 14027071633)) (lf 104465886920854) (lf 53332555816989) (lf 3482023)) (node (node (lf 50031738724379) (lf 14362894422) (lf 50031738724379) (lf 50031738724379)) (lf 140200551866527) (lf 9445746397716005126304) (lf 3211583)) (node (node (lf 53330676293649) (lf 16107143280) (lf 53330676293649) (lf 53330676293649)) (lf 57729259970569) (lf 68726792478765) (lf 3490145))) (node (node (node (lf 13490069641) (lf 15033171975) (lf 13490069641) (lf 13490069641)) (lf 16040468655) (lf 5839167571) (lf 8523833451)) (node (node (lf 10182981044251920580612) (lf 12214362166) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 12752216218) (lf 105181121517887267174711324) (lf 3227925)) (node (node (lf 15944730714125) (lf 117661166649416) (lf 15944730714125) (lf 15944730714125)) (lf 96716463925156082222497824) (lf 1603340847951945796) (lf 3260743)) (node (lf 106113677861009) (lf 876621) (lf 1957999) (lf 3309933))) (node (node (node (lf 253959) (lf 105563317338136) (lf 253959) (lf 253959)) (lf 11216124835161333678096) (lf 1540282755446358038) (lf 1720444884832075870)) (node (node (lf 118208171548823) (lf 109963645616186) (lf 118208171548823) (lf 118208171548823)) (lf 1564735) (lf 105785658228184424664121374) (lf 3178785)) (node (node (lf 4228128799) (lf 15436734566) (lf 4228128799) (lf 4228128799)) (lf 581699) (lf 1071984270166769830) (lf 3211601)) (node (lf 56628540203047) (lf 6241787981) (lf 132507192058031) (lf 3252619))) (node (node (node (lf 2214731789) (lf 102265050841116) (lf 2214731789) (lf 2214731789)) (lf 34638441930791) (lf 119311374549144) (lf 141303419248833)) (node (node (lf 10330320810210796666888) (lf 12885590080) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 69823216672799) (lf 1585320401457348640) (lf 3178801)) (node (node (lf 14966841503) (lf 126458199326806) (lf 14966841503) (lf 14966841503)) (lf 1630279) (lf 131957033582792) (lf 3539287)) (node (lf 1400875) (lf 14832738445) (lf 13577312605488510992464) (lf 3539325)))) (node (node (node (node (lf 188423) (lf 1597447) (lf 188423) (lf 188423)) (lf 3288719403) (lf 62128917192721) (lf 811059)) (node (node (lf 1543675923) (lf 647212) (lf 1543675923) (lf 1543675923)) (lf 3825655833) (lf 53332555767885) (lf 3211529)) (node (node (lf 87421711769747) (lf 1597540) (lf 87421711769747) (lf 87421711769747)) (lf 9371810785588751483038) (lf 7181475939) (lf 3375425)) (node (lf 88521357631641) (lf 12101532530700077023240) (lf 68727060930637) (lf 3391845))) (node (node (node (lf 24740957921293) (lf 15435874311) (lf 24740957921293) (lf 24740957921293)) (lf 12819226791) (lf 102157552558725185994768402) (lf 8255135803)) (node (node (lf 30238650343447) (lf 13893025846) (lf 30238650343447) (lf 30238650343447)) (lf 35738222026781) (lf 121510666272924) (lf 3277079)) (node (node (lf 51131384569877) (lf 131954818023496) (lf 51131384569877) (lf 51131384569877)) (lf 11806208975238511067168) (lf 61029808365639) (lf 3457353)) (node (lf 8264866511433774596240) (lf 12175328519692063703106) (lf 69826572574823) (lf 3309935))) (node (node (node (lf 9961593105864873607174) (lf 10201194520) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12953460881) (lf 122060287959238) (lf 14093884496544365527102)) (node (node (lf 118209782210711) (lf 117660227125306) (lf 118209782210711) (lf 118209782210711)) (lf 69823350956091) (lf 123710025162911) (lf 3391779)) (node (node (lf 4228112407) (lf 1695868) (lf 4228112407) (lf 4228112407)) (lf 1630403) (lf 7047274597) (lf 3195219)) (node (lf 12282355879) (lf 7315497029) (lf 8855513644349823500462) (lf 3449251))) (node (node (node (lf 5435957257) (lf 109961632350236) (lf 5435957257) (lf 5435957257)) (lf 34638307680279) (lf 8255152219) (lf 141303352131776)) (node (node (lf 10330428900450345582600) (lf 126456722931776) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 106115691405487) (lf 123710025212113) (lf 3424567)) (node (node (lf 35736342749209) (lf 15033204832) (lf 35736342749209) (lf 35736342749209)) (lf 98531217821735768159698950) (lf 7315742763) (lf 3178845)) (node (lf 58827831877675) (lf 647239) (lf 13577312605488242360368) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e4616089d2971f2134048803a971b10643168a7594ea1f725c5c7a30a612e2601c83ae970f128422549ef93de2dd25c2c61908952e0e05f80bb13cd2e060e8829496ff0b2c4584a6586ce29925bec4c108d12dee3258b7995da112a5bbc84d125e00425bac0c305092dce2d2898e96e30de42a44b6f8f4614ba54dc18909f51e8e54d87a28d8f2a343634b6d8b32191a5b5c7e501fe1a6e34d86c896d3093c15087268d531aa402f4b678542093c5ae4b658a3a15125b1c05f0eaa1f9c3534b6193c60cf25afc7d90c552d760c7872696b7189454389da96a310dc3158a6708951a4e5a8869316b31f6c3154b5781ba0a525aac2bf16a51d1e3a383be96a7061c19d4b518ec61e7c5364a1f943e1d8a5a7c4370891299628e852e8f9f147421b844d14ca1d843fd87ce969b03642324b4b89da03e25a4c3670ad214da5a3c293119d2d160ca80f89687128c59f4a6d94da14ca5a0c36714092cfe1b3844e967b0b5c1484b3b81b20a4a59cc5650c551d263c1868b877e1a2c3a44b378c5a03e459ac7e30f321b1a599c64b1663185c2984a17834e285a597c0d905292cb612785a10c6a0b643238b2b93fa0ce2594c01f00420a1a593c531164b185c323476d8ff61db2591c2fd056d2c860db825f069d2c7e02f82fb163b1ab43de871a9637159c2cc86251633270c3234b178ba2153a58ac0d500e121f61728338901721f440580109437286c3834b1384b601c2588c5d503c61542587c55f11112c36444856b10fd2c2e2ba86149613099412e80708e8710bc03846818d021d0c1df4b078b7e132432e4b0584a62c0e20f860096030e1c2b9838295ff18bc3234afd8af616042974afb82e212342734af9886e115a57bc39d00fe0e6a57ac63b05552bce30d865a95e3176412d861295df06b40d788fa8483090411b81f495db1fc43b2c7df0ec92bae177828495d3186c3244ae782420c4415b4ae584b20d24571c23f03e92b862df85f695bf0b2c4284add8e8a0efa56dc1af020d2b6615e88e895af261416588a695ab223c569c2cb10e52b4614e8aa2917322e40084acf862a0c5c0384acd89ba19aa548c2ff15212b2e264865a9593059c55bc2b7057205ac55b4ac786260a4a101c211043615fc101485b900e216c00846978d2e2a62562c7f90fd52b0e185830d00e12b0625084fa957f0bf41494abd83be01c255dc25b03e92ae623881af02192ade11d8070956b1f1c34ac6950fba1892559c31b05252ac6557879e8e6f1ef439b46978f46189c34b87e0955f1a4c556c7db0c492aae1c08464955318bc553c5a50c8d1bc637887da954b27cc2a44aa386822a863918a9f8d2a1f7431447278e4e0d0254ec6350c911bce10d86f30c8d2a6e3e587f2953314742af8532952f0c243344a9580222a4e1ae835f075d2a461808070951f1e8c3e587669513077c5444a8d8f321fd2545c16b00e12a26182828e8da71a6c36946f38fe61f2c3794a8793821e7a542c25900e12a0e3e28a818fde1e7a53fca670c5129f618182b694f702a40084a79859e0b0c47446c18d261e4c27d468d8d1a1b0253bc3b1075e0f9c1ba4a7589f629ce34a8794940b10dc22647278e4e28143134a7187021552537c4a3089d1b2e3f486ca8de31fbc3784a6d8c3a1132521ca430ec529ae533844e94d3225c13088ac8ddb1fa43764a6793be1f6a489c9130021299621b862294c710ac1d84a619062251c03847a18fbe1e8252fc8d5102e004252ec8fd037625fa52dc1bb0219296634a8765089d295e13088fc94ab098430946e78f7a1b9a529c7f90f2129460b8812c949f0bbc32d4a4d80be0efc3548a4b8fd21d12484c82712120042524c9fd0681291e39287978f321e5a522c4f70fda290e3f78792948327ec3e24a3f8ff21f0a3d5c7df0f551c0e34d8702947b21fc51dc4a3031e13da3fcc7fb0ff128e63ef87fe946f1f7c3ee4a358a8e28ce4f887d8946305b405380e0945f132427b4a2d8982195a37fc7df0dfd28ae0f185549453115c513c7ff144b1f7c3b84a23897612e41e94a21859623c250fc7ef0d89287631186490f9e286e3fd87ea943312bc3244a17837201c250ac7cf0c45284e257844a942309840d2834e941f017c01886a70fce1a72506c121056d282e2a3861f050d1ac639d869180be1a443584a09895213da503c1a9037a01c2502c69b0fc9280e155864704120ce234cc6990ed127fe0ca89fe940327f419d49ff867619244fec72113f71fbc3f649f98862145a4fbc6fb0fb127b60c789ec93eb151c4f9c79d13e31fec3d449ef8e3e1bee3fd86fa93db18ac4f5c33b13d31f743ef872293cf002c02f86830fd21aa2343c00b0d0b1a1c34249e58f961e8a4f1c69b0e4d278605c828493bf1fbc3b149dd8abe24ea4edc51d0a61276600583bf0d0a1f5c3a349d78b6627561e884be93a718d432349d18862098c30949cf8b4a273628e855f1397189c4e4c7db0d261e7c29849c78c8e271631389c38fda27063f787da937f02044dec05f04aa1a9c3f386f6937706cc0d180709373157c0f1893c936f15c40f181f4936b08141e7c3cf002126ce2a389b18c3e0a0a4d7c0c308b126b606384cb05c626ae22b8621050926a620984a709f5269e24b84c309ed26962b188ca934726844c48563131526862b3855f1321267e463856711952676409829d1035) (ReplayFast.packedGroup 6 0xd4e1a9801087870f0c008435d86ba0042347c71d0d1d1c5638e87148ddf1c7437746eb8e3a1baa368c71d0da11a9638e86a48d431c7435043bf8f1a0efa02fc78d00bd1dee3c6878a8e731e3439c400b8f7a002a3adc7bd0eb5149e3eb85268dcb1f5c37246bd8fae1af235bc7d70d6d1cd63eb8734887f1fa421f47798fd22b72341c7e90d051dd63f487808e5b1fa4396470d8fd21c3235ac7e90d691a9e3f386a68e631f9c3c247298fce1cc20e7c729039d059639481648deb1ca437a474f8fbe1d3a3a5c7ef0e951b863f786e08dbb1fbc36e46ab8fde1aaa384c7ef0e111ace3cc86b2810f1e64043475f8f321dd23a0c7990e811b563e586d48ea71f2c3e447518f961eb239fc7cb0e7d16163fd85848dbf1fec36f46af8ff61aba311c7d50c451d3e3e986228e971f4431145858f621612370c7b30b09149e3cd852689171df424546df8ef2122a36ec77b091510fe3af843e87cb1d3c1f246d58ea20f92359c75307c90efe3a583be839f1b840e746af8dba073a355c6df039d059636a8164810f1acc043405f8d5e017a353c6a700bd1a26355805e80171a24005468f8d1e002a5c1c02717892d9e00f8b828e8b100c3a24b2d8ada2e32564c2c916cd2a4e1658b2c80df01bc5644a77952629da507c01d141d2e7e2ba8b9e91ab236c46a49db8abe276a580c35f16012bae1338aea937315ac4dc41d980420762064c01f0191076e01081da83bb00840ee443f86b210fa293c35b0a4d173620185cc88470ff4211437386aa0dca2e5c4030b95173e20185ce89b3100426c44d58802135226bc40109ad0dc61aa837080630074018402f803a00ba1bfc02306fd0df6011837c86f7008c1bd442187fa1082212c3fd0849033600f80cc8197007c0654ba18ae22e8260ac3130cdd00ee012803a886b101421a4433880a10ca071c02701c5039e01380e681c3009c07040e5804e03920f3c23903cd177e20585de982700a40f344e78812139a2f0c40b0bc113a620484e889cb1024272438786be0e1a1c1c35f0705178e20585e2870b0d7c1c24ba5847a2e92518c027146130461848673069d303e2df8c0d8a3a151a605cb850c9130261c0854e980f10dc061845697130e045c446ad8d5a017a525c4d5077e292c3c346838d06002a602c62f17f928e61b3839c8fbb1f7451c8658980713043374bfd89422ff2600c7e113ca14da385c7290e151c1e3fd870697ff18bc5fec5030c892fee06e8292942b159431246cd8ff62852342c11b00161a143664745877e172c3a287e90f712fe6238842b0a252fde3fc87d897eb037c1494b7996f219225f9c0d908c12fc60388bef804e00a41474ba791b62e9a5f6c039021d2fae2e9866897d318bc3138be7938619125f2c5630c492f8e2b5862a825b04b415b4be18ace14c25efc4d3099e29325eecbcb08912f6e33985d50c191b5e36b805e97b313cc1c584548333017c0cc86d78d4e1f9c36b4bd780ca018c1914bd5938619225e9c62f0c91119e1c08466963b02e408442f985f22c7402f46ad8f7a1ab2511c2d7168e213454888ea86eb0d741ba48d591aa288c43b4bd18ade175430944bf826612fa5e7c38108bd2f3621b892f0c512f2e30e84450a652f260698462955f10dc22547ed955e1fb255ec2930522035455e4bc781a2041a1f7c3ef07d20ea2516c5b714592f161a6835102e62a125e1c307060a01c25e0c25f15092efe18c831b00e12ef6216851897771db43ec4a8d8066026a4eac3c713a91da63b48a8d0c991d8e3ee87db0fbe1fbc3f88763177319245dbc61908912ed61bb8bb3886e11625d8c5a50b42262a5d7c3d109792eb60f085dd0aa12eae3178ba98a0619225d3c81700e12e962c582049747048c0a54ba183c2175c2a84b9f84c62e6601b81f4972f10f42618454971f1fc43224b478c5e196a397c7d70e5d2cc62b3862495f7078c555c03903e929ce3ee87df0f8d1b660cc872d0fd21b624e0c0b908b11e7e31287dd0fb61f7c3f787f10f3e2cc4322492f94ce11223b8c5d50a9d1d3627b8a730ee11b0636087ec82cf059c4a1816b02d205440bc884b125a25843a68987125e27044828aab033e224457d899b095218a455187dd0fbe1c8c3f887950676192427d82230c6618c4207841b14992bee14e8b469557059c5c749c182ce024442689c0951718d453dc4a90c9124be0b38091109a24bc48289c1834a00ea497c1670122213401d819f11220b24458474d82ce024442681a70075059e01c81668d931d341df41678d92059c31447a98abe263a364c16b02d21b245ca88ce8d930a7c01c887082cf1f9439486c902cd141614a8293047e2a2a281c7ed138218a20e1c5670b32271a0b3c1f3012205e40168871109a00ec5cc80ff01fa02e4438884d12c62e5c46780c312fa059c426892f12c62e7c4b880af112206d457d8a7a82cf21340488963125e02e44388b97119e030c4be816700e208740bc884b125a258448281c308d618a43ec87dd0ff61f7c3d48723173e1194555898f12e214142818377132a14742af80b10a8a15242db81d505022e0c19f824504a6184c4cc416782ce29ea5cfc463074a11a25cbc091172e077c14a4b99909a02444388963053e0a844678905173205a40388b9d860a2e6e0ef8290973302445448b9780e205ac5cac1eb051d2e4e5c38aed0c91)) (q (ReplayFast.packedGroup 6 0x303e2ae8c0e9a3b16644714d1b8c2e34665f386249a2f13242658b1e9a2b0a7431343ab87560d842974d1385960ce267bc5d50ab11c0620c84f88bdf17bc44d86370cb11bfe38086ff0ebe1ffc67b4a47948e13e2688c0dd14bd28a6148829505ae02e4514865c98a31a9c35180449487127c1b18c5114861122682c6371a09343e39d87350d2230742e1865c9a1b10dc22a4d0b95e60a0a39ec39b0a8a27c439e4d0985ce092c19f4d078b7e24ac32e86371235341631c8a4c9a072a042994d018c3a151267fc5450a3a238a44dc41f113533f60618b750c42115a67dc61d0a6933e64f88544846f185430582370bc533de22b8619159533d62ce85f8998b18646664a8599e633145e181a1150a0d2a679c1b119e3097c1a84cef93be1dba676c52f151f2a3c2244a1f830e112c50f80f88f9b128c20c818f0f991b0e22b86c301f133ae0c480f88f9b13ec3e6860099d322cc31a88cc8e9f1d3c3f84ce785c633960c1833a999f0b046674ce391a20b1444b423984720812670c123056d2c4e1318b1299bf18ec4744cdd849e22ba66dc2c9115d33661b083aa99af074459e4cd586f6334e39a8746962b10ac1d949e78c3619620f2cbc305220a4c0f28b14817b030405e89e699a309a4135868297d719c41898bea8e9b1d346034a4994921932520caff148217e2667c2cb11291fce4f287f30c8d33362648656983f1db43fc8455183e195a52cc0af095e29646524ccb8a5e18742244cc9855a028415582ad0afe046c36886c8998f10e424c8cb70c912b0620f8193158133165e1834c93ff12844ff4cc38a2e0e9c28a4cc193f6192265fc117188132f62578baa94b329643f84cbb858a2eaa65cc04b029d32de3f88765089132d62508ba8991f25346474cb3930e250c4be842b08d6146a658c939070225ca10bc227042d32be5fb865a995b05540b084f682a70b740a9833a99571ee42e54ca984da14843a54ca784de10ec3a54ca58c6a0b1c50c415382a60ab2651c2250e89328628f852e85db099c05f82ec993f174c3334c9d8e8e14843434c398ef2319c61c8a4c993702fc07c4c998cee19cc602c8e1180a23aa64bc2ef0cb116ae2d587b7877e1eda64ac4390891171e2e386589927212c4968a4c9923210c4928a4c991f20dc48c8a4c991b06441a04c8b848a17e23a4c5bb0cb112ce3a484b299130c241494c8782b60ab2642c4ab1907167c3224c818106180263fc3fd080213ca63ec35906aa1122594cb29102131ee1fe84030bed31e66108c4b149931de44f880d1132293261ac951123a20ec52649e993d20ce2618c35118620d325b1c1910d110bb617682848b37163c61a859b0ef110862fc8601045a2d8c2104c7592be003c3d64c738982196a638c5b7181131be0ca833a8f97251c3e54c6d8852145a635c42b0a2d31a605c829298cf0bdc17a86a898cb0afc0c7833a98c7310c22584b5989e12d2630cc3b04ce22da62fc49309ed007600f801d01f9317626384f698b70ff420185fe98b30f5c1ea844e98af108430047d38d921a04347872b04da1f4c1b94c5587fa100427c4c5387be113a628c413093e13ca627c44b07ba113225ac68b0f0612d23bfcc430d4e1ab43bf878909aa10dc502844b07ba12d209ec13d08951b7e21c81170936310c36f4c4d98861352625c35906aa1132624c17f05ba0cea623c78709a931160bf816101f1310e21c847b0895310621c8493098a1b7a61fc15702b2196a0cec6d7033930f620184010cad30ee1ac835b0d9930e62e18658986f11341b78682986b163c29b836d0ef130ce2db855098630c1c5844c2f8f2213da616c5bf0cad30ae27c85ef0cb9163e2c7851f0a6130a621c8493089528fe51f85f8984f16dc3344c258982115a611c1d101720a62487c8f5121d308600f801d01f5307e1bb85b70a9d307617382e90d11306e21186810ea930660ca8187110d1b0e3b686c295072a0c2fc47cd8f2e1f3260bc0af0946112a5e2c63b15952e3632b8a2708a92c0611b85de95bb124c24f86c8925716fc32c49278d12248e39a837c923f14742a4491b898a1334526491783f6149435749138876112a487c00f0f352436243811a91df16745a448b980be1efc2e5489b8826293241cc00f0f0920c63fc8658905b003c52f4823898213da40fcb75180e0b5c260866a8ff707e44f347ef86d2113a358c3ff0d620dfa3f4c24f0c01021e01f841b010d039e0b680a701cd1f9e21886710a351f7e125859114991f5e31787d90fca1f6c3fc89e313f62d1c19d83390c92056423d84d501021f56348878e86a70d4c3be89e68fa31f4415b47d38a421b323e8c12b07991f2e00787bc80df01a40374011908a00423d8c8390f611eb642487ac8f93204c45c479b90361e6a3dec83112251e6641a87988f1b21043c6478b907a1e2a3c2c80f0f091ece2038b0087a720b41e9477d90561df238ec01b0e390d7e015835e86a720841a941e78052079a1c3c407070d0e0e2038382870b101c1c24781905a1e021bfc3ff06fd0df61ff837c86f70ffc1bd437f86ae0dfa1bec35706f90dee1ab837a87a7208c1e9400f801e0f4a008c92700211ec648d80108f5b24ac008479b91de00423ccc91700211e3649180108f17247c0084785913600423c0c90f00211df648680108e3b207c00843cd879a00421afc35f0021) (ReplayFast.packedGroup 6 0x101c20585528b6b128431786490fd61fe4666876d086e132422a87f10eca11243fa879717b22b2c1178af902be100c00f84f709e6020c344873506fa0f5435387550b7e108a2d8c5b1078e16d23e9c3550fa530e61298d2a8def30f461c432986521bda210cc5b08411dfe200877e98c710046314d358ae235fa68bc4011a2d349e2018d2691370ff444d4bdf880234d205ec01f01791c762008bde8dbf18fc36f43538e3a0d4a48dc401123533562008cd48d830b343604d37801a3692649c961192532464ac8c90810f063404345059bb21412159c26d0565059e048816695170b1c5454cc78c66331a65fc63f197d245e136891694cb15845324c418c723102358c0230d6101be031806e91b715bc69b4839914220e2416c8db10591ece01587b2870f00ac1c3438580560e12159c63503f60aca58ac4711629287e2578a1e82cf059c0e04ceb818633aa70ac6910f1e135a3e8c51d0ac214c211dc205057104ae09583d10fa208ec15c4e1385720bfc1024e11810602042fe4d018eda27c468084589c1f0bf414843a388d20e8c2314e0d83c629c62b98a7099ab13242628cd49c1727ec3224e098b3a09242fc438380560e0a703cbc317ea01c2187c1df061e0a42702c34b069a09646024e038c5e38062cc86449bff02bc5a14dfd950236e26fdc2cf112d331666287fc923f158448f4d9f859a367a6fcc2cb115137de06e84689beb106c0cb84fa9be7106c27c4b718ac214745b84df18b4a21426f7c3670a6537b62648acb0c3211526f5c29502e60a426f4c17708d1379e2c6860c9bcb18bc32b44338c1a184c1f580970865378e1a8834b061630125bdc437095e02bc5bd4de181ba1eb26efc75f0f49377632587f10eca1e846654ddb8972123a360c4a9031e1b025dcc9df13f62ee26ecc02700520a526ebc18909521b026eac1df06320a423f9c5990fe636e26d1c1e30529357e2d08afe945b029c6d1416d85fa0a4c14881df0f5e097c038816d16451f0e2df85990aba357c2fc82d70f860a444f881d11b5116161c08c09145a117a2a5c51d13e218bc52686890b2617142c286e50a9607140ec4dd385ce172432c4dd187e218526afc62f0b32357a6e7c4a1099218bc3f887950ffe191427985e9199903b626480ec978b0bbc5e24cef8596228a5bccba50cdd1da62cc88a881eb02bc2578769089503c605784af16f103b621b80ed01ea03c46778b869b9b0cbc5224dcb93f621446e4c2cb155103b625084f70f221e4c3b689df15f203b45574dc787e20dd26e2c5b70aa51eae21b84c90f5616fc0e88a289b8723dc12788a29ab716646ad8db88f5f30141a447ab8b7e36a43d787ab01721ffc14982d7160d33be6778af8847708ec1024dc185fa0d2a6dfc437015e12bc2d282cf16f536f631784c9031212a41678a449b7717643344db98b3236d2633cc670d52133432d4db78c8a1fc43d08535088a28726dac51d0aba14c26d9cc1303e936c6264876d0ff22be413c8aca9b4b2f0c6d280709b5f1b1c07b4dad8b0e178a662c9fb15511ebe26485bf1b521ebc3d5875f0ffe331422b4dab84ce0bbc1454da98a3a15742a34da786ea0ea26d2c0db0525368e0b680e2948315441d1855889b7136c33548318c5e16fc57f8a410fd60cb44184da1895e2aba6cfc4a9148929ee3178a7a9b3b0e2c2994d9b951e2d22657c29d0c520b9465745578ae60e042ab4d9991d60b1c4484d9785860ab26cac3cd0f320d7c6c9c02708d10386007835f0f321374234845f08da03826c8cb850c89363e33983090695363631885930c8d272e226861d0a5d187e30f89ca9b17125c26284f69af310642794c9d8a3e327214bc25f04b22f0c03880d5052d34f63398bd10baa10bc6bc4b8b97162aa224ec49d1a79362630d86469b0f0d9c3494d8593862bfa6c1c0d5021936060878169021535fe0f181f5021e042c0b48b129afb1b943444d7b844a08842a34d7383c60a42602c1b1180934de2e88c08993317442a8481791d2205c6b94c05834201c240bcd3711b6205c4718261112a1694167887711ba32641a5835119e606d45618c049af319cc56186689aef052c0a483f7009535d633b842b0c251d0e5e88d6b0e8535ce4738d718ace238a6b7c1ad06a134ce69986469adb137433886669a8b1f6c4fd8d630fca278c6b687db13f628dc324864d0c6216a46a24d6d892a129469c4d6b8baa199c0bb86689ad301fc03d84f89acf15d43094d65806e0eb2360c6c10c991f7e56286588def0b8417186910d4e1bdc3ef8495094a34ac36482551ac718c42cb86468fbf1a9c37b86490c9a18c431987df149a16a412a4d61832a0d026afc55d1a8d357644a85a511c5356e3d18afe8fbf167c3ef4d598f0e135a6abc1951aab128427b4d538c421162529c65b14a613da6a8c0c31a9f0de45d94a3f947e19626a6c0fb1a9702ac05886829a930f545264d47925616fc51f4d458e461fc469e8d389a871fe44954d4181ce052a69fc4951a7b18cc3244d3b85ae05e41a44d3986720d0467382e1032e293269bcccf11a134d626584c3149934ce30b852e9a6305a41494d2f8a5e185c3224d2d85ce0ba45264d298b2234a2695c24b0fbe2934694c6310c8d349e2e185bb14992e4e21b84a11725291652286489a4b06245044d2393f61932690c09f0191347e3cb8bd90891))) (q (q (ReplayFast.packedGroup 6 0x19c5df4a0780ce2b3a4ddc0671585258e0338b8292bf019c511495380ce2af24a7c06717e114160338504928f019c584490b80ce285a47ac067140d22fe0338ab69143019c548407180ce01c2440c067137520a624a87788fe727942974093812602640fa41278972049a3c0c4f707ae13e237fc6bd0199102605c8294880f132437f406780ce257a202c29d05b20ce21fdc29f16e90f26347873a80cf251c03389630f020fec47a83c9105218d43c08ca51102101c033896307f623d42028409092212844a786751c910f061c6854480cf019c4a941f383e6043a033c3fb11ea1e042b385990bca193c3f986790c5e18943ed89fb0c8a251c24884af110206d403383c119711fce4a387810fe6253c4a9862f0b32159c71947f387f623d43f9862f0f02101420481b50a2e124445085a10c8a20a63f88a370c4a159c4a947f38c5e1e0444087f31636254a3f9c2cf1141101e700895287f7397c20388bf12a61e042cc890b10520fec2b3829d0816271c3f287db0fc2186c30b86310c66278c54089fb0ea614bc3f9864d07ba0b841718c39149a32041a049578be60ce2240c70713c627ec156833902a619242408c388fe71e042cc8407117e242c41483fb053a159c20587d90fca1f6c37d89e3150227ec1428339067634cc326815504a6092c1ee8a4c8817159c68a440792a6102c203895688171e0460a87f2880f101c20581e30ab139b61bc84549ccb167c3264e638b3e0f2e258864c87930f2c1e483c1105a102420583030cdd04fe2d08646827704fc09d84f69cbb06b41a44e5189922be2525c6370c720f645254d459a961dfa09ec13b02792bb61b3859908922856576864492b71484357494b8922398a499c0b908b5218619a832714a51e06728895b080a102c50a860f0f02218449982a11cd924ce3c0886112be102c2028e5112b628543078933129e252c7364c5b89520b3c5d5494b914209140ca82cb154524ce3c0886112be102c2028e5112b62854305860f048a242c41483fb0cee19c447a896311420b2c3148bab15461f943ed819102fe278c4fd8d1315fe358c17385a9149a12644a3478192be102c2028e5112b62854305860f1a8a19dc33888f512c61e042368471129624cc4a3840b080a39444ad860f048a228472e829d117e316c4ab8e6512a53976165862f121620a41fd862917562a8c3ec87e50fb61f8c25584990ff2278c4fd8741187e344c43e8d6305ce22fc526807b0106316c4ab83790aca0e7a62dc1e318b51e064af896311ea091445082cb1cba0a7445f81f1021603443c04e5d880a10245d58aa3092205e42894d4592be102c2028e5112b628543078e5d117e3514736c26111e93516450894f048a242c41483fb05960a746a286289cd7034414a4e5d92be30544a784070816153c4a9894712ae157c72e8e329cd312440a54e67810a2932732c5a51b921fc43d087d09cc705e428b4e61832e1a4272fc2cb114128564ad85710aea254c4ab8933142a1f6c5408e5b128d39762d288a09cb70d9c54c4e3784ce38da72cc4530a9134ee2648acb1a7613da72bc367180218aa552c51d06f22a945324c1587920f2c20483c1081618d4317882d182a258a72ac24d1499394e1508187154539461e583c10b65393e3bc8247049a1aa2726c55f16b5392e3ed8a8113b5316e2b88c5a9c9306d428b4a15942a24ca723ccf315223812722cdeb061e01c24fec2cb1a2627f45544e4382be03e2541ca831b6926be21b89ae9b0b36143134e41950e2a6271fc999132e38f63178aca9c77166429b4e3982960534045804a9c6f0bbc1414baf878e2eba489c0ab122538d66c887da8b1f23041f688cb119a231c4cf85991c6a18943ed8a8113f619146428499117a204445b85310b1e14dc3e485210d920dbc04e868e9c6b233446383ed133e232c2cc8e2f118a204c45f8ce90c5e233c33a83031c0938be250879e9c3727243124de386060ad2541c5bf15050fb640988bf07da06c470d8a911bc5335666a85449c3738bc6f1c8cd07da204c45f8c051166378c4678893058a231c2d28e1b155138be71782b687d7184c1f5860c9c4f270c5544c718abe18921f6c813117e0fb47134bd783f20aba1f6c3ed18e2052c132864f069238bc5eb4e3389423462718c367139538b6250844e9c3b09841a443ed912631c440988bf029e052c70e83f907da23346f18e31116638b416288cf102622fc58480710692090c307855b118e1fb45544e319522048458483489c5f048c3e44e2d823e1f2270eccb918e3204c45f8c710cee12ec0da8e2d1612099470e834c9c5b31c4715c1b50cee0d42638c813117e31c4713c8cf1bc719cc6f18e2103422c2270dcba10fe223243d089da98e32314466862f1182124440988bf118e098471386450fd61fc43fc87a1146e276c70d8625119215ac5d088bb180a0d2416b8acb0cb231c44614e298cb608bc32b4e27918e38962d288929c47017c3df4e2186a20d341328ac29c3f16944634e1d82de012c0a44ddd8b4a0d9c6ee4d9193be27ec6c84e139c260ada70dc5750ae222ec53288c89c3306bc5d14e178d5a1afc06646d78dae066a6d2c4c1182930ce0e88c32824f049c2474d7f8066041a2f7c3fd0bdd1086010842098c7312c6314a1f815e287a66ac35719a904ae006812a9a5700a4015855298b7) (ReplayFast.packedGroup 6 0xe7439fc73f0fc11eae01c8ecc86bf040c76c87ab145215cc1af8a2a94533b643d881e31d8a0e0c515855b052a02e476c8799167a1f6431247ab9db6040c76c8ee1070e3b8c3d88edd0f5626244b589911dbe2cc23d5c4c914521eac4b68be519ae1f623d5c7ab134618943ec87e30ff21e5c6408996945325a44c589a3086e16fc5f28a290fb207444f887f90a8e185c6164ee38aea29da770c35f16993b7e51b8dcf13253b7676c87989db7040c76c87b102060e145a68ed91d9b1e643c6878b1d9a242276cc0d10215340e68187da9da32be476849338aca0de44994ed789ee3b5651e8624967b13243b687f908ae186459e4ed3804a042a765c5651d953b4622d837912693b262ba8ec89d9f28cc2a44ecd8abe3b2e1bc84c9126718943ec868d8eda24cc3464cd78b7e27c43fc8da919ae2c1a764c42f076132f61668cbc9d8b0364048c10b021202442824ebb8992115a6f4cbf7168d348e04284f88547131462f41038546040c664c0d116ed040e1518103132a24146f48ebb0072041c1518987020626544828de91d7625c401c8cc91122128c1c38505012e266c1668d23075a0d843b18c71131d348e2ad85750c4a26644c787db0b32348a760c7ed0c913aee4be898712c224b44a1856506f222c44c7851d0c4a1f643ed876d13e22a045cb8b710a8a14cc4ed822d06ca16742ca87791d6f1ee42e64de9932a261c2378971070a250c2b286250fc61e5c6f48891147613046fb8b769903132475b4c3181a21ec2151c2a3020623ec4c088a712fe157c31287db13f637244c2486186760ce404082470dad1c1628e8d7a8d1b1fe464042a390c20a8c068879a8547218408188ff1d8223e42648c3111ee10dc01c84c904e203a408381791d8a21e425184f70f221e4c3ca8ebb0eda277c51b8af9089618a40af80ad0546032434687049d8b00e46644c3191f223c42b283791d8a18943ec876d13e223f422a891f0c320744618865a9d83040c47f846f052623dc1c288f105ae37a42b288790c4a128c3ec87db0ff2277c639844906ce23f2430c10310c202e406c80d10f321ef42648af90eda28943ec87ff0c4a18a476689931b3f157c4c64a3d8f2e1f8a430c103147a3b2401c886112ee25ac664888b1d82264a430ca3d10c213244b2803919922214251897b0c5e0b3432487f1146e18942af897490c300e476586250c52157c664897510c225bc441862f1b3d21864c6862f094221842da4ecd968e0c9c2da4ecb8fc61e5c3ed89fb19923b2c766896f11063ae453d4ecd8fc61e5c3ec87f914763adc4474ecb92ca28ec4424cc99992041a764ca3d08e53ac64ee893d0ad626224eec56513b928f6081846f05260e146f48b7d05ae28f44b58935110615943128911105e25147588ec7895225ba51eca3d1116063c2518a530c5e264a51ecec710061ffc3cb8a370c4a159451e4ec78cba100c5a38929108e2504447856509463ac43124c818eda27c422a86190c3a196c64085489d8b159434a4ec3879e08e273bc0331ced3b0616685b49cf7067c73d4ebf95f23af65dd86289d771e443ca876d0ff228dc22a865d0a7a1892639c61918e611a2748c6591ba6171448d4de981b2376414982951d2208fc08380331bd201c209ec13d09ed2a3e28e8367151e14ca34ac6950ffd3ae6677896e89db13b419d4eb78b6a128475acb47065613da759c35706b2245426484549d631f8c3cb8df50fb21fe427b84f30cb619740c1840f0b923412728ce5111493abe00f802308b53ab65fb86289d572eec22b4e71804a39c2081cdd903c60a541488deb01b203440818e750f66090c1e785e09d53090c3d94ea78992367e0c78d9e9d4b25ec728896e9d470b0431a8cb4881323e426481e30eda1fe459e86190812115a750c8f11d3f15ac47e4b3d83c62cf45654df3831a37ca672c2e919c93a762648d0c924f0ffc4934e9b8ff21db41ab8ded1229334e00f8023176620ca5eec7e30f2e1f643fc876d09922b2c6f68bcd09e618dc31c837d07aa334a59fc3671502277c5ee8b3e9d33060c27b4e978c5e32d274ac1e30ae21552749ce290e8a195a68fc4370ffa200c4ef875f1a3d3a460808cc89d1f048c0a44cc983561412643cc8719913a3609180a89d1739d44804e89873a2bdc0174e87885e2f4206ac0d515650a5e0f182969d0b06dc0d280709d07138c3334e8181a6042a73fc109021e035c01980709cfb0b8412583389cf706ac0384e79897231d273bc1ab020d39d655b89b68133182c04c860c9ce7376450b89529ce300d4038472986fa1ca43954e6f9b8e183a72fc57b194539261bb8dc48f6715643d9855082db05b40148e0e9c8f39144c5856b127d39162b68567127538862358518801f003c3cc4a97884613ca2edc5db152d381e3cb84f29c0b17546b64bcf88d62f3a700c671132d34f62ea856f0c1534de2b787709a6b009c0158464997317640384c8183a230c616b828e982b28b415b4c058baa1542523c195148e0cea5f8c78f09b1019e0338e469787019c7224bc180ce2f025dfc0671c411ebe03387ae852f019c14b4b8380ce3812070c06701c12c4e0338d3c82db019c0b64b0980ce34da567c0671c0d2a160338a848e87019c3a14ac380ce34d255ec0671809079603381e4956f019c5894a9180ce30c2007c067001d288e0338bc2942f)) (q (ReplayFast.packedGroup 6 0x277c4898c7d1d360edc1ea8c59089202c431086190c3a196411282550d12105450782070d7a1a1c07e86af03aa0332753c7150d913a7e1ea83d906bd3a6e21187570eaa1de435386370b8d2cd600e8b2d966a18a220fc2e905ca065415086290fca278c68487e30f2e1f6c4ef869b09ee13ec4898b2d0992107c60e86bd019a03f407c8013141d1ede53780ff002a1a822d6c9eb054627343db820d09f219742bd85ac952f1a4448d875d152d3a6611585468d43113c27d80ff00fe31641ca842300621a843ae4e559ac63952107cd6901f9050610781409c9f10e421d811a9bf710dc3664d8b84aa1962631c6190c6e318a657c639098a196a19acce71c9e34e2081c335130e24144cd8103119e2584496884b053a2dfc65784a5092a18a43f287db13c627ec4c78d8d1a72362c4584caf866a24144cd8b7f0206233c4c7829d0c521f6c4fd8cae9b17091c67dc29d19ce358c72a8d38995f1934615c5a51161278604e8123185627840544c6585b22a846324b6597661ccc1be4335866a23ec0818b65118930b66e4897e96cb259c14e89850c5e0b9441b894d01d218a465e87d90fca1fe44f1865915ae21f419d8081044a30fc36b4953845a3412276c29d13d50cd619a88f7020623044b78cef053a13b431448b986be1fc235ac23f05690d7e3d0876519f6112219ac1030d6a0cd41af8903094218bc47e88970b4a38cc5fe86450ab6157c2b587eb11fe23c43fc8db10b0a23e21afc6b5066a2d9419a835f05ca0a7431487d91d3622e46c545ef859622921afc335053a0b9431487d90df63a843ed89df01d230b401c835f09423a5c63e85ef059609ac61588a886bf042c06987ac866b22d446684a10f92224c16585b506be230c76e83348d6b1ad44a98b65120632bc478846f1bf623e2657c897059e29ec3f88a371d3e18925b2c18f05ca0a7465e8cdb13d5254e45a88cd1d4e0b342378a7b11761fc451b86250ad6231a35acb650d6a240c31784a111fa225c2d28e3317fa19142b587eb11e236c44a946b596ca32bc2398389053a1ad46c5c97b114a342e1658e96995f11bc616cc2d111e21cc317829d059632d2616c29d05ca18a43ec87db0df61fe46168e97059633547458784985b3b8c4948941185a26325b2c8b5119a18bc44988c7059616942da8e33118615ac23788ba8fd315a42ce84190fd126b62af8b648bdf0b9431487d90ff23b8c37d8ea10fc61e5c3ed89df0fca278c6578c7d14863b9c2f78ee1135932be45c8355179926b61728ee714860a0c2f7818f1b160cfc4d684fa917318a43ec87f90df60b9426488b91a1517be14185ef050930ae3108269089611241b7800a9487133474c4255867e13ec1128254935b088412a48b985ca18a43ec87f91dc61bec750876d099232bc35a89ad1d3a19740cb8379045a290c45c4add893e19747718add0e8a39846154ee7832e0cfc772c08509f52cfe2b58625167e1f6a754c56b0c492d362b58b3e8c471a6431146b58c521f643fc876d0df60b942648b4d1d3a19745798543050517be77186b5089618642f786590d7e08b435646b59dc6027c06586bb0d7e1ad435680b5045a00647544ee38806100432e4c2d86ce15ac5408c2c93d727ac3144ee1831e0b2419d4edf950214da6bcc4c91af11b7621e86dc9dbb13045e44e91831e0b3419d4dcd9b92224a657c4c9053a0b943148caf0fb21f8c30d86190c6e18e437d876d0ff21e5c14189ad08aa197427c822d0a86105644d85cb0e8a1f0420a869099ab22bc16088948b5b0f642d644ed8c5e0b943f289e3175613b46574cc18cba196c31c8d269487197432d85c30c32290c6824c2b98560cfa2f7c4370876032a19ac62f066a0c9c6e643358c5e2d1c52987fd066a330212ac08500be17bc37c82548f6f14742af84c50c521f6c54087e513c61f643fc89f115320d9c1b68cd50cb224ac74885c50f6e3b6e0cb824d067d335631b865119a9337e1728b4719be32ba766c6bb01951ede4e68a9906da16b63db85ac9bf737ec2da4ea7919a230c3178ea69cc3060c7304ea9976e1962750c01f00420a224e4c617139130b654c8c2c9d17034c74643c987920df2691c62f190a349a005c00b0d7202d266bc0830dad1fce3b386170fe533260408d22985b0d9c5408537167e14cc1f084930c2e147c29089b10e8e196411686e503b52f762db81d10aa52d3622886290fb21db43fc8e9b1d3a2b2c1ff837d0c6e18e45ee8733093e1de245cccaf15e6197431b8b29080622e259ec8a906ce227258ec74b0ca6151a4a9c46f11f10d7e4608e971199059e17282df1165040e1af897106be261c0818b4d12a600e40b38943167a159431287d90eda3b144be8379163a2eca4a9c35f0206254a5a6c27101d204cc762899b12fa12844a98039128628a459ec99503c6332414a4a29886e15941bc86250fb21f6c3b689df08b21154225844902c2027c00c8d21016a1ad435d49539db22dda204c24f15450d7e1af88fb1036040c4a98ec503c610246f587d90c4a3a8447e803916623a2a4a9c35f11f6040c47f8953007223c41c28ecb169a23e24a9c35f02061eae76c879a86bf040c1af802500661eac76281e312a637ac75480708f570d7c01981030f56034428281088f57040c1af8039070a2d3401687ab1302259c49c897312fe157c1bc83670c4a) (ReplayFast.packedGroup 6 0xd6c29746c78d8e03e2616c0b901b2353c4bd4a838b3a1574541499f85420cca06dc0db023e02a2418c46d07063a52199c333106228fc14e899f19ea15c410388c71db63a94238803914c62c541c083611d3e10dc76e88751bde18bc6164edd835e043a76dc56b0c4a1f6c4fd8dcd1bdd267e6f785e5133e1fb45c0cb8f112520c6199803d170220c4761c29d11913ad61c38a62906320c46f74cf5853a232a418ccf51d4a081c418829d0072232c46385750a3a157c58a889306c237242d28b6e99eb37bc14e88c719ea224a418c8311bdd3a9614e88ba9d3f0a744614def853a233267acdc90b4a1fc43d08a6497030ccc51fc29d10a51bfe019810e8d1b093c67a43638c2e27c41b1868c8ca327c45c0891e89d3014c0cd43338dfe00f4103864f064a19446f786bf1d36078c6ec82911bd61ecc2db8243121601c40198e750bc20f44274867b177a250449d893f1c8e18bc2cc8a3f06662c6a5dec47117793a6e10386bf127a0e1c238803914c626244d089910c4a1f6c4fd8993171e22aa5b0cb610fc937be1c482070d7e0e0c34a899303c61ecc2aa85b70ab618943ec87db0ff22a0432c86171bde263234ac389040e1afc1c1862f1b96078c3d985550b6e156c34a86589b9726242b586250fb627ec6e488aa985b12bc65b8a188ca31bfc61686511b952fde4958bf717c9372e6e582069d1f1e2c724c7850022385e2ce89da9bc316344ed4dcb928211c46afc0391db21eb26a3cc63040d350e256836d0891342e164818b1a15318e29c8387131a25042af84710072189453187d91a86265a328c6ff007a081c35f80c98aca18943ec89f10eda09c46698c6312660de4064861706c719442a240c989a6133c1bc84370aca18943ec876d08b21fe477187e30e821f6c54086591ba617141bc85651cb624743c5809d06c60322685c24d0679318e2b286250fb62a0461946bf88da3b121b1c6bb0d7e1de4356836315ed30b637f803d106230b43178539040e318c50c8c8108e200e476c801114c60e1c06c8ab91015320649d8dc91139318e29c87eb0fe21fe451b8b47098218942ad855f134624ec215847100720ec41c380d908c5298e2ba8a62985b14e41c483850c5e1bfc138803d040e159431287d90fca1f6c3f1876d0ff2278c54089fb0e823b8c5a386591ba6286426085c5185a334c2a581af186610dc1bc8459145202e42558107005a0e741cf835506ce1c74454824d01060b2c19e4c339cb625d22a5c88910f622141b38a6506f2133c26985a315ee152a616c46d17e520c6317892b0ffa27ec5c788a90aba16644184b8f8596357a50cc2cd143120c631788310666351a5a2c4371cd91bfe37f886e95bb159c50ec62511df1f6c54088ee8dff00f431786ff10d6078c14a80b915ba21b42b88a1d10ca21a442882cb15521fac3b687f91766392432c4add83c60a5405c8add10ba15cc5158377070221945d9876d0fb22cc44344add8ada18943ed8a8110d2294e2cc8a2786ce14da50ecb5710b51bfe434855f0c4a372c3ed46f389321922096c3d1025900f6172803d119a00f416b886f02cf16b43d6403d8dce0c9c19682e5040e18bc37f8a2702ce204445e88b70f92231c04e8aa90b4a1fdc37986f5007a084c50e8875035e3a3a50ec62f05d20b9c2578041008600fc60e86870a4207f40e58a4d08722872513c6ff05be0b5c5f785ad05223b0c15a8a5e8f472aa42d287a313b51cde2d289da8e5b168444646ff8dfe1b9a244c4890876047237fc2e510a60c9c16b8869155216943f887a113b635cc43546e785ca0b5c42888930d571e142d6c0d10525081e2d682070c9e0c940818867054218a43ed89fb185a26122d6c207114d15fe0c886a88afb1bec3fc8e371866196220fc2a110dd081e3278325040d007e00f8e168547289c579423781ba118a103c20705420a8c081886f09420b2c14e85b517a6214c43287f1146e189411b886885470a840818850846f157c2b5886b1c1a2172103c1030cfa081c16b82e5046e342c46686290fb21db412a8c691d4909566f08292846f21440ca8b35115e1284317819505ce0ba417286291d2e2ff43ec87e50fb61f8c4f887f90d36277c3cb8c3d1d6a320463e8913083e195411b84a10dfd08de0ca84fb07b2103415189df122631f42c682e705d20b942d585790afa15fc12a807f1bea03fc07e80b1019a1aec35f872d1a961b9c39b837306f6112431086ab03ba14e42a2855b046e22b212ac9df122631f40ca82e705d20b9460e86a70d521af43728755019a108c07e8b45072a0e641c88d4b0892151431081dd0d55081e5298add032a318c59a892912ba18a44f587d90fca1f6c3f187f913c61a6c54087971db60cfc151824f048e0834103898d0b5a0952103c207169a263256ecd0b10dd294e4288195166a22bc31784a10c52294c26284010fb21f943ed87e30ff2278c4ef879718fa2b7237fc2a309f62e3c2d1859300fe1d1c37f80fc971f1a443ae84a10c5e0a8c27d8b8f149a108c2c98d8b86ce22e645c8644971f168c74f8b8e98c718bc16589fe95bb290c6c549538c3618646318283189e254c32e44b5896a2e1212acadd0c6e147c32d8531099a15ac12a4add893e246c56e42558a6a111c1b78a0f01fd081e7738195067e31bc27b84c909f6290c1518ee30c521f643f287db0d36)))) (q (q (q (ReplayFast.packedGroup 6 0xde42b28b390fb21f8c3b68741185a041c016839d06ce26320b3ccc102ce267c10387d70192008c29c8ccf0d7e0e1c65089dd040e13ac4cf86270fb21f943ed876d13e21fe44f18a8113f630f46e98c8119a630cc5a283791702195416f8cfe82cf33044cf82070fae0324011899f040e14e431487d90ff2374c61e87e30e821f6c4fd8a810eda1afc1c38cd3194232042b28167186610dc5148651092238643c541678eda22142a58b44819314e431786bf070e25ec31487d9194225042b2837906c5008e77a802305ae059a011c2070d7e03246a34021804600842a44cc190de21a456f862f133e157c6f889c6977b099c37d87070ff238dc57a8659045a160c5de85cb0dd61f02650c03908e2298a0adc15b0142007a64ec8d30c763182233c46b08cd279e37d87f913ce2dd264dc46b070931e62cc8aed09563bba5e1c5e501e52efe06e8e8c82ab055461f861b05092ef6133863b1d3e38da5c4c7f90df605740ad8af305092e0619d833901023ba2552c24715492a3e2b08a8e95f715ac72b49538ae6254a54bcc7f152d2a961658e5494e30b2c67d44b58c5e12d220ac4030829292e1fe8cd6906311c4418435b86b6327251ccdd9178526ce2b08aa492a711bc5c449278ce62efa33dc023124d12b601b8ec8882306dc6bf439f8ab6268c57d8e468623009c06f807085ab062c1a040f38622267c3eb86290fb6277c3f2869b13c61f643fc876d0df6265c4ae8929108e2ef45c0839f119a12b433d80b101e6030c1fd89ab0c36334426986590b861aa2079c99f108e24a44ae86290fb21bec3f289e3177a1fe434d87db13be12b433d80b112a62e0410384eb01e602fc075833f1a12093c3548b670d5a1c34668878905aa0a0c152863b0392337c366843909a903ce4cf88471252257431487e513c62e0420887d90ff21a6c3ed89df095a19ec05886fb05120a140e8826919a203cc371824b03b5254e19d8e7d0afe03ac358ccd1050912b64cf8b81040e13ac0c380af188a342406180bf0d5a1e24626865b198212b45c2467b933e18a43f289e317021a6c10384eb0cf605fc64d467b8c521f6c4ef87d90ff21bec4a98ef2882318a43ed89df0fb227c437d85bf0ac62fdc4d9861b0c32075c0ea828516ce02fc0588c4f1a090e7e18889970fae2ef44cf86290fc21d4c3f2869b0fb21db433d899303c60a5405c8c4519ba03cc2288bb306ee28ac4c6855b0f6622bc2db868c81e7267c31487e513c60cfc0bf899317021f843a987e30e821f6c4ef87d90ff225744948847040e25ec358865b0cba330468786190b6e313c1bf855701e625047228411073d1ac64bd899312ba24a42758a71128215b435886590bf2292c2ff46b18ada211c2e186b10efe26340798a388cf70c444cb899f0c521f843a9867a988b061c05780f8977b267c31487e10ea60b5c17288cd1ae6264c33dc5bf0ac619ec45747d78622265c437899f040e1f5c66d888f131a22bc2b3859d1cae25045c7c4711df51f5e3eb899f165718a44dfc7e513c6337419c47d790de267c16b82e5119a35cc31489930fc2158c3a98d73132616fc355867b8d1a2632268c62f0fb21fe432c87db13f61f944f1899f040e13ac2688339044a1f5a268cbd3093212ac317899f0c521f643f287f913c62d1c32c83390676134c1128e55137d0c46188899f0c521f6c4fd88ad05962aa44c54311933e0c4431487e50fb618bc3ec87f90cf62d1c4fd8c850cb216ec2e189e317022fdc5958bbd1152159c4cf86290fca1a6c3ed89df0c5e1f643fc8c3d168e27ec64286590b76170c4f18b81171e02c40558a810df62fdc6228ea118f22474776849909a2191435485eb19a20cfc075828498f33a842e1859919ea2fa424c8eec988b22dc40888c70b322fa424c8447193a14ba5dec7851156203444c81e30e3a2d5c4524b8f988a310c63c4b818322094c19f467b933e0b7c31487db13f62e3c33d889492af02e45d947dd9ae622aa391caa3032234b233dc99f0c521f6c4fd8b8f05ca0b5c4498293056e029c3c245ed8c521f6c4fd8d29101a226463b8c3903222a8a188c62f0c9e0c9433d899f1df23bfc595831119aa1f742f686470e46255a2f6c7eb0fee1fe44f186590bda0ce23eec62f0c4e3b6c3ee4311933e2cac188856711512cae165824f16562e3a188c99f0c5e081c77e86270fb21fe432c85c3168e13043ed89fb190a2e3c4958c3d15021bec454859919ea2fa424c8311170232841b38c810d2b11c401c8edd10e50c461038ef7061e376434a8311121601c45de8c809db7189c3f289e31db6271a77fceff0ace21a277fc99f0c4e1f6c4fd8b8f10a13bf6317899f059a28643f587f70fe21fe44f18a370cb20ce42f686269df30b5c1728ef89df700e476e4ef9933e18a43ed89fb171e2e0477bc6ab10a13bd64cf8cbc896b18dc31c84b49de7196432d85c30efd12d630c84b48e471c7c39187f9146e19642f386269de300c407e49c18956168c322465186f21db44e086509ddf0d9c2b489cb0a5e02ac0588c9c994314bc650852113621de437181da9ddb16ec6938779017e1b8c77682848aff05fc2bf4b8d929210dc1ff840308022e32776c28904d2076a775c22d0e891b1e0c380af0d8e2862774c1590dad3b9e604894096c705fc5b14edb8bd60ce274fc2ab1a9f07140ed4cf586aa) (ReplayFast.packedGroup 6 0xa8431487e513c60ba419d817f030e0ce404082e70fb21fe43eb87db13be1c1c10384eb108e23a4494863b0cb2196c11284b516c615fc05580b10d0e1b2c136890d05590cce19082a10c521f944f186bf05d30b9c15086290fb21fe43eb832105be205446988e917561264255833305d20a8431487db13f6358c552872286670b9c16f889485cf0c8415086290fca278c173833b030e278444788490fb62a04103898d0f5a048c2a583630665278619082a10c521f944f182e70d7f0cec0bf833901021f643fc87db13f618bc5d58aff0cb2126425582250af631dc6e48c3485cf0b5c35f82e713af223c418cce10f590b9e41882a10c520b9c17483210fb627ec3f289e31756358c6e484990956275c0c88c3493af358c1a0824d186924ce6c688a890631afc16b8873103b33843c247d7987a18bc4ae46bf86420a8431487e50d36278c0c38cbd188a0cec05c82d705ca0a4c466469584da07ec57a44b59dc6312c25a877f0cb50c8619082cd19b50c861908326813700dc04d432195aa0c8409187ad024613a616587848643081c190884909d2152e0a481b3117d13a61908363131a0a8431487db15020cca1b1cca107f216ca199c2070f5a04ac42480f306c612ec024833286c7012c63a8431011a0ae42c583630c1e25042b88e5b13250c861908ca10b660fe410382cb09d10c861658207064213a60a481b3117e00343c24321859603cc31782a10c521f643fc8207064a193c3c2800d056e0b5c32c85b70642012c25d8333917e052a190c06500c606cc131832102960d8c5df8491167a2f34452432799aa0b2c56c40c9903a1de201ec02312de33bc01188a3004625bc0648969105e2514431803d064e13ac55487eb0fee1fc43fc89e3146e2d1c1998b8100b22182064c02310c600f4064832689a303443de40c9826625bc16680c911450d8e21585750c1d03264b7862f12d22aa43f587f70fe21fe44f18a37168e196426085b701920ccc49989fd067610ac2ba8039048a05e458a860f17f20fc44eb4333853a2304754893508e200e476c87bc819325bc3178b1b12d9008e01e8327004603244638333131a37e41b1433381920ccc65e898c8193152c01e80c906660c9c3eb84d10d7e13a445783330c521f6c4ef87d90df6223c4238929057a23a43d68e1909222782274c6bf059613a42b5889d05961a52274c6bf05961f5c275883109d21a5444e48318666189c3ed89fb1502396c640857500722c541b08a988d7f0ccc27583630c521f944f183330676211c4ae87d90df61fe40aa8861115d0d8e27583330c5218bc3ec87e50df61fe44f18ea11dc62d1c32c836306711346268855b0abe15ac41886bf059a22ba35fcaa10d7d20c655082c90d7f0ce41228cbd13262504238842b0072298c0fa8b150a9a39ba268c6270fb627ec26888af0c4e1f6c4fd84d112521f643fc8ee30df63a8454087e513c62f0c1648d0b06720cec123817d0d5a017c35487890f7e20c435f86589063185c682836d0b4e14ba35fc9290ff213ac32d84c10d7e172c1de851f15fa13541b7843719a21b3235fce5b1282318c2388bc90f59152e01183330c5223343ed89fb1b9913a619986270fb21fe431786590fb627ec4e08b471502277c1b38afd0ca213a463e864319e913a63ec87f90cb22f0c274854a8ca3126464a44e98fb21fe477187e513c60ccc5e184cf09a61a2c65187450db613a419f44d18c5e2862064c86f100a216442f8bc3019213422a5cc4700b21d12268c3330c51059e05c8da28047008c4c68951123a20ec1998bc3007a152c3148ccf09a1008e4188167007a152c0114363844a2e02011c7d704e20ccc19386290fb21f6c3fc89fb00460d8c474888f132618ec35f8b8f03c615c432c83831b890d8e6e483630f0a03446d1454b82ce09c419380230fae1944424854b132520c60b3827100463bd44c98da301a21eb2373c00d10b5059e13881668ca319441b1403d807a0c9e32783250206081c431403d85ca0b5c193803d10d225a446388310fad00f66a3803d05961b9a01ecd470c5e00f41938d0f05ca0b5c6a988c11afe271c2d288a29aff157c6b9896a9aa70e241728d531126356e2818aa89aa70b9416b80231ae63a6a687c86305ca059e429802302cd0c9e17282df064e25a447187d7118e21a401186511311311e61e8779188e3a4a193c2e5064e351c16588931a8e0b2c6874d4785ca0b5c4b788cd004633fa193c03d05ca0c9c44983271a1f0b5c77b4d099ae62392193c2e51266342445d83271199342617282d7004618a43ed89fb1b9233fe6b98992926725bc49a83278c5e16942b589c6807b0b9416b803d064e218c4b488c112de2cec6b9896512d614746ad855f12da20c449a83791266189432a8cf999f21f6267ec5750c1533ee25585aa99bf150c1444cc1818613246604cd78c76044c2668af31b2d33062038b75054633f2650c5890571123e2348a31091d30ce57f8bd307c211ec72f4c2d8b52165c3644bdd8b4a1f425c5c9d100e12b7e06186fb0eda354c5ba4ac38b4a2e2a514c0c30df6279c5ee8288906311c401c8b3b1ae63ad2328cdd90a9720c40f18ac3006628e21b1cdcb1d35059e4cf8bc3100a217c42c886b10de35cc16b862901932b7c26840238fae081c4cf8cc10192008c0b3888f0d7e06bc5c7897b1282)) (q (ReplayFast.packedGroup 6 0xbec14c834102f21f9c23b800f0c862212007c17908622fbc150864300c6003c024809a85f70ffc6868948853310c433882450c2a01cc14c81b310f61abc44442998fce15d423b40cd8d8e09c4150804505ae0b9c192881511b20334470819509420bec40b862d0fb21f943f189f10d361e5c27d8d570982058c335866f0cfe16dc2ea88e511c614742a381d104560a6458f80b900fe03f217dc1950542105c11182fb02c60ccc6aa4417832a0a8455142fb8942065415082e7163e0bec38d854b0e421e4c7728d60819b1b1c16b8045082e03341178223064e2fbc20e85ff11cd190e6348ebe8bff0a846b8862d0fc21d4c68e85f8883b0a84338872d159a19ac33484db00c610c446f84c10baa174c72981f711ca20b4551887706f201240bc809b11ad105e36382a1008a0b5c0af81631d7e237c6888292819b011446c88150d8e0b5c1738bef04e20a8458f82fb00e6064438c872f0d7a1cb44738253103a205c31687e50fb61f8434d89df0ea6033446f88d30cde16dc2ff85f9082e01fc20e86430b3203fc5e680b106e5234e26084e11d7e01c405c81df0531033622884dd0cde16dc2ff85f900fe190c07e89130199207646988d9102a1c8c5f28d088e5b19c4335866909c232e2363c2a10d8e1cb416c8ea311891cb636382a1008a205446c88d31166238417082e30c520c9c0ca84a10fc61e5c27d87db13f61f944f182a11ac208043248763010a18c46a446c785421cb431487d90fca1f6c3b689e313f6334c36382c10c6a0b6c16e82d90402192463088bd0956224c3adc2a11ac62a946468a4c8d8f1cb415086290fb21db402282d71166237c3638c07098219c4335472d85420b5c56686710d8e0b0431a82d91196070c463472385421f943ed89e313f6080469482e90e2f293461c8c8c8de718d416082a10b421bc628186468d8f011447388b305c20b8c15086290fb627ec46988d9102a0c9c44a82011a520ba41278a4d03222b42197c47701372adc04d4045808a0b5c150832f096b25341e0c19518aa0cce54f8794865f0b9c4b083ff08020a840fb894907760ee41da805d00b6015420183fd159a19c4113c95918ee093c2d085fd153e1f1a0fbcebd1a1907762468a50808b011416582cd10e60b5c0228ce109d1011617381dd11620b5c022818703ba0adc07481f7044e1144516881d158e21d2113c195056a229c1e088a483ef0774022832f032a06440bf82d705ce0b8431487d90fb61db44fd820103ee11446038cd31c2907de0ca817f0c521f6c4fd820105ce0ccc25a41dd808a0cbc1988195032205fc15282d705ce07dc22886290fb21f6c3b689fb19a608046b185ed03ba2c7c10e82270d8d1bbe2d288888d8f18a43f286f505ce1bbc15a86290fca1bd40c386c7183221d4102821317d61cb2363cce1056a1b1c5f789b48d8f18a43f286f51c3e084a0fbc045065e0cc416b82e7056a07dc36386290fca1bd4377cb7304251b1e16b82b503ee01141978331032a061c3638c19110a18a456687e50ce21bd444685a104251b1e16b8ce10f320b5c15a81f70d7e18a43f286f5042616944bf46bf87820ad22f6c4ab01910f0626e8b78872f2e9415a4045854201121b1c75b0d9d013e2c58238808b011425780af0e46011402782a505ce088c48686c702be1bca0eec2e705c6301c06184d717661e1c1ab87788393135c5d987870f120d5c3bc84ab0a9503262d4864c80af072414340458dde2a8c02782e7049e09344868503054a08046b180450c92193430b85a90b4a082431480c90fb21f943ed876300ae057c4f8869b13be0d5407e80f912260efc3a380130bda1ba43df872f06e607742e68397078101166b18201054a0b5c25580c902be058c75f86bf0956128410080b11ac60ad41b18ba5008a191c2d2898f0b4a2ec44bf86a38ce219a2022c6410c521bc40224363923224b448a83631249011634086a3008a0ad40fb821881930bec58f80c90e2d243616b82e30c521f643f287db0eda1a6c4ef89fb003a08046b1890d0ec631f432683df1549243612686910f1e093c17384a10956323c26b8c93154a3244603836312291c8e1a0872113be27ec5c28a188d8f1b1c30c8a1e8de712bc05782fb0e36152c362801d01fe01f4356404f8542013c377c22315451abe1008d8d149a12ac2d1864c809f013c357815f0d7f2cb407c46af809e0a9417386af05f61c6c35f880d0d591afe551862900fa2daa357cad10c521f943ed869b13be27ec00e80ff1896080403e89bd05d230e22f6c20115d21abc4ec454b93f608044ef86490c9a2ee463e863107be1a2a027c2d7009e015c0af8163016202ac17386290fb21f6c3f1876d0f2e2be46aa89fb150222a42a584ab06da2ee22a5c8a9040212d42a58599088e19322a5c35b0b32159c29744b59162229c45688a506c719c4566404f809e2a8c31487e50d36007431487db13f608044de83338bda0ba62558e64809f0b9c551862904a601f43f287db0d3627ec07e804f040318cc379404f840227ec4ef82e9177231f432683df009d0ba610084ab1132013a100c9fb1265013e4fd804f016202ac15287790d921c5c377868f05f60804140826905d20ccc32442e9809e1b2434789fb08860ba432383338c2e073a190c8b1114e22b44528ba51ad90ba62d5864106b61d2a173c3330642) (ReplayFast.packedGroup 6 0x18b43ec87e50fb61f8437d89e3150227ec3a9833b067208040bf8191024e180e69482e9049630d40e185990c3631ec67a8b2908cd049e00287e513c60ce43ed89fb0fb227c4492884312b226444c587050e3503be519862a81c31794243845101c2261409385710baa1dc42a883771962074407740e1800a38143c780e081df0014462897f0ad60d9c314875b0fb21f8c37d8741051203bc1ce4127890e049c0028919129a20dc4bf851d0abe18a43ec87e50fb627c44f189fb067235ec38d40e1864a19c426e8d6d159a1764416888f0c062124070800f140d20b62ec882d08d6181469a8179110213b443a482d8bb213743388451070a11a4013817300e212d4218888910ea21fc314836709da252c3b14127930223240938992903b02bc6d04817885e2c2a40ac56b0d251f765438a648fab0d842ad83ac8e5b285c396477f8efe11a21d1c46907460e123c7c1870eb51dfe64d84628eb700144f544e39b8e0eca247c4e3091d1c8e0b5831c88cf001423346058ce210ac26e8e208a47001419d817f067224c4412893f0c52092c39144678fca1f6c4f189fb08cd136e10086170a3a148c3248cfb0c8d049e30284da81c313742288671024e2b346b6831701c1136e00284db07fa1004523472586260a42390c24f0b420ce438f87210df627ec6c48b748e37001419d833902fe064402489bc8e33352c61b47179402191a243c005090d1bce260866508ae1db43ec862b0ab627422bfc0c3000a18a475f87d90fca1f6c37d89e313be0fec144833b067209a4110817f032206546a2857e8d8f15d44e846c398d611dc28a464388a21db466986fb01862b7c603828907fe135c11087d488cf0cec19c817f08cd1816002819513fe0cec30d89ee8c072b3426e88490cce090c2e9831d110205bc2f98ddb18e9136e00282e709b517fe1278aa1067117d6100824f0bda358c1238c908be712ec63644db832a12844ff833b0c3618cc38f87210e4a1bec2a58797050a1e246ab80bf09b112d644089f90972003c070c5d301c1121e0ca89ea88cf0ba41008c38865f278c4fd8339009317b41008aa4800b0b9c002804913350aa62b5862b150e38c203ec07d141d01260748005083e0cbc024800505b6001431487d9086e114416b80e9131a119c466848711d20aa415386cd0a3a33fa243c8cd056e28b41494467800a119a197c049000a0cbc16d4333809e0a42197c333000a0cba233c2d911d20b5c418441d8ab6157c2b58ee713250cbe16b88cd05b220c447442db99b6223a12ac5670fc21d4c34641cd81863afa02bc58b047a177a024c255086e001416b841d009218a43ec87e50fb6015c383869b18d2311475f81cd032a0cba0e6c25309820014494895d108e0b5c0e684670cdd073600282e705b60732129c19104a62a8a0e6c9df0d521a443bf8d4b0f1e09b426b863f090e1d2c0e682b088cf119c474432f99ba2a8a024c005083a10dc16b8049111e061c057832f130a18a45338c16865f380433584c118d21b0a024c005132e107422882d701d201244c28475032a18a43ec87e50eda1a6c1978ebf176603f42608377005a19ac33786030c0a17541d8899306f22502197c2d718d101264cb884908a21cb47008063036610c433484db0ba631d425d8049065e1f9a20ec005119a0b6447480c305ae18a43f2869b188a275a20bc43908950b7644784bb1309095616e82d905ae00144bd825511990b7600288e905ba12d420b82d7056a1794192867f083a19a225ac2dd082e00144c28195119a33745684417800a0b5c4bd84dd082e19bc233c5e5056a10762c5823d1ae6177a20bc2d709ba03a415b8a310bca19bc15a858b047a177c233800512820b5c20b818713ad105e2b6800516d222ba16ec33305b90e662518144866700144bd82d7000a095216ec00511d20b5c00282dd073212d419980af000a0b5c4eb4399906e065459a433385ae001416e8005119a0ccc53f8c4a86670b8c1708005130a0ccc1cc8629093e0db45354399832a0b9c56886290fca1f6c3f1869b13be2a043cb80ff185201f435686a7149a26f43c487550b2a136427c8423073238c2199c00513190b767008acd12f5089e20082fa819b055c721405782be058c75f40458c6618c438b401f9a96334402b874a803b030c361400f910212ec4fc4005808a0b9c150800511d60b6c16e862905ce23ac31a82c1125a258442587e50fb6278c4fd82010c9212ac3ad88b0800b0b5c36380cd05b60b74002863505820a643f287db13c627ec1008649094212ac4a68919106e1d6c45340098982190a002c0050322003c31a82c1054200240e1801d0fb627ec1008d2905d230d200ecbe50de61f72004c9591086249434886290fb627ec1008647185a22b2002c2c105422a8c007863505820a8400286290fb21f6c3b689fb19a6080432486470956002412981c30b2230d2004c20112b20cca002c00f0c6a0b0415084dd0cde16dc14c87e50fb61a6c4fd82010c92191c255801d000a0ff402a83bb044d00163f187410fb627ec3f2869b08a209c4150841704a61c8c2f985f50d4e0d5c002800906aa1a7400f839b1de1105e1008333924a2a944564299854218a2007c63505822fbc15080e90ce21cb4566866b0cd2136c26085d30c521f643f287db0eda278c4fd8cd3194a192432384910b1a))) (q (q (ReplayFast.packedGroup 6 0x123a03ec00512da259c460896f11460b2c074823b12ca030c31487d90fb61db44fd8d6300fa05e40e1864d0c8e124430c8c250d8501f600289650c521f9434d89e30fb21bec061896d122220bc4a2864f15a20cec07c80fd049a091c17180130d521a4403e8cd10f820e2414385cd0706074467b896b06f21594680423d859606545688629049a1f943ed89e313f60ca4637423b88a2001426e8acd1ada0b5c18a831714c2018425a8883030e27aa0e4c1e319ed070e4b785a512d106461c8842282cf0f5c259414d862a08ea071c5a10c9a191c02283e30435002631a82cb0dfa1bec38489fb0e3e280a002c2e7000a266c173800516fe0022002c2a10012001416d8009059a2b4a002c009000a0c9a060c62b13ee0fea045c02b08d220d2002c005011502f625d84b907a500160748005158e0c4c5738ce10d7e038a002c009001e13ac00282e701d2030431487d90fb61f8437d876d13be27ec3a98ea1017a0384440814d0246338405482b902960c5c50380b901ca2e942488073050a11443338c7d0c361884134844b0892352c3ab8167115e263420e8e0106da0d9c127859d18ad059e165864511521664190414d82ce002205ec0090982137460380bc8117002400781670246338415c8315140e022c5d7820481170534045814a82cf13a43d640e1862a0ad411e866e8183224c16588cc817b17bc4bd400f801a13a4424400985420024173899b05ce002445882e7001224b44b0884b000a18a43ad87e50fb605fc1974009854203842128009001e02f400285f4817b121c17387050c521d6c3ec87db02fe1db44fd82270402363405e80eb03923afa05ec6290fb6277c21b8c4f1682312c3a387790e6a1e1c1be84d703ed003e4c68629107624744a8846713150026243819101c200240078919129a20dc4c28311130217540f187b2801f0024212819101c219c426d800f132619c42ea86670cd210dc424872d02ce1bca007c009084a148c05880af032219c421b855f0a3a18ac3ec81c306260c64070876d19a6089c3f289e313e21f6c26d800501d224a442488e9111e1cb4039800f0de603ac05e8d7b066d003e42488810ce2327c361800f1cf102f65408437018202f43548ca90c7a18fc3bc836d1531148e21280090abe18ac3ed89df155e12445a081910ce210dc28e87d903860c6407084db01d221244a0872d0f1e223c44086c30cca1b1a26dc487086e0b9c07486290eb61f643ed817902fe1db44ef89fb044e334c1008d8d09b63afc0fb80eb06ae313c5a083110093248c3a34009890e25fc0708425131a18a43ec876d044e1f6c4ef875b02fe05e4243819105ce03a433884db1d7e07dc0758377155e124400489891a6e20f423b87e70e590026212898d0eb603a417380e1090e18a43ed817902fe1f643b682270ce2136c75f80eb0092002226dc9fb0402130426b86c30f1212442a54049832219c400286290fca278c19c824501c21f643b68cd3044e1f6c4fd89df13e21d6c0bf81790bca03a46258aaf0092124426d86c30982199438d8b451af6156c30984310856209c39640098ce210940c880090cd510960708833129224544bd8975084a148c4bc442581c224544a48833062225dc2438973106a06442f286710e5a175421284310d4624dc69e83130b1a237c31a86f0832303842bf8487000a25cc48c894d106e2314061898512fe18a43ad87d90fca1f6c0bf81910df6278c4fd86af0512088419c457f81c2180c4bd884712ba24a4466878f0afd180e0708487000a0b9c314875b0fb21f943ed817f03221db44f189fb044e334c19c82010c06190c4638813116e1abc2338311043a232c46486710baa35ac2b88b8a8c0700143f289e3067209143ed89fb01c220d448a897508ce0c44357897912ee109410e86710e8624da0e1c66b0cd213042db876d13e2115c6118546824f01c45038dba81c30014093898d01c2265c2b389bf0c590386093898d01c2070c24389848387212433884dd1c0a35b43968c9f132616dc2ec84310a3a157c31587d90fca27c434d854506ee11a405c8c45111e06cc0078e790a2d049e09381c3090e260c48c894d106e25fc291c5670efd070e093845109ba180c382882d179e391c31687e50fb6278c54088310386166430b8cf50a5e0d9c2914831924a2564212893e905b26444d18955107e24843bfc4670c591c16002851d0abe1d6c314817f0fb21f943ed87e113e2278c54089fb0ea6008419c82010e0a16641748c7b19ea30e2382c55f0a3a18a43ec89f1004224944ac83108c07262c41d891d12a2119c5f2862d13122f3c722412788a2179409384871232253441b897f062226042128939196234da212c487000a0d9c2b5862d198e1d8c3f287db0fc612ac4f189fb0e820cec6c681910e8e1a0439a875506fe10941cd4311800a14742af875b0c5205fc0c887d90fca1f6c4f889e313f60ce46bd86ae824f038426e8e050efe19c456683131ada176426e8c9f06221e3c3ad862902f21f6c4fc89fb09222a7446a40e1890e03840938919129a20dc4c2898308ce18a2093c0e1000a049c2facb2b132d049e26e80e1000a049c5e78e470c5a1f643f287db0fc21bec4f18a8113f61d4c19d8339040205fc0c88603000a391c31687e513c60cec0c8817f0fb627ec19c85f51159049e07089a3000a) (ReplayFast.packedGroup 6 0x239417e82af16460a4c3a68a2c8ed71dac4c9477786a20d341838bc087331d941cc476b8ed61fc451b86250eca1fac3fc86350ab6081c3c689a31d6209843bb82af12ee081c60889950efe0b5c71e8659130216dc6ba477f8692081a3bbc841040e1dc44358b9d055e25dc1038841157a222c40e896a8ee3034401c8a891d0a041a3b5c635115626241628aa68eb70b1445546a593120ace2d288aa855f1d6c4c982070612265417e88e50c6a0b5c4c486a510d625ac490883f0f1a22ac04e80dd058a2aa40548b1b0fd61fc408887070ff21d9415982ad055e1964310858303f2172c38c87b88eb72fec3c647598b4a271a352c2070d4a265459d82d701b20a54762846f070a26244c98469137213043abcde90c491c6e16585a51a65081e47f896b000a21ac38d8207130221046ea8e73121600cc5e3878c8e9b03443c6471b91fe1d344ca803d11fd008e0028022840f23fc275871b040e25aa38dc99511fe1c6c435874d800a25aa38dc74d132623fc16684a91ce600cc4c488ab0f1a25ac2d280d11db2193436082950fe210340f687a106be1b141b08eb10e360eb2111c2a104462a84748474d91161cb43c642f385e6335a396c0d11cee39ca385c6350582054c3f24703853a18a20a9c2d904ce0a744f187030e16101419d82830556054c11080811afa353a390c2ad1436191a38fc7db13f62aa4455471b88de0e1a0b3c6270fc21d4c3ed89fb0b4234a44e3864d0c0218cc27881668e1316642b4852e8e0b2a044fd8b328de7270c32646f19d4e0b42363c01906e51b1668d85308d7f358c2f682010e8d0fce1f983748d5f034c23246a586122cea351c4a901ed1a5e1a8834b036e2282321c63b055a2bd408981150ff518f60db83508c0b331471e460396e227cc3e8443386960d4474282430865057e143828302be032a256ce7d1cc60b5417184ac85ab34a424e8e63149a30e416a45ff9152121c45545fd849e18b453986008beb2a1c29745f38c76325a2f7c4af0c8a1fd40578699089d17ae255844888bb18d436643db81621fba1ccc795145d0d66250862f099210dc66080c30e9a301c17b82f503261ddc3b786a90e06277c5c380b1003d085e193835883231d3c325411d96de191207bc5a1008f0b3c326402d8c62164c3224001831212bc05788f311da15fc3b786c50f2613ec504802d0ed61d9436987f10732051c6528a7b04021934324815d00f20f6c30c86310d921de435286d10eae1e1c08e84d90002028402380f708b216840c8402d815e12bc2278189170a19243fb86d3028e005c2bf879309f601e41b0881d11f2316420687db0d8a18a4312829f0ab60e4c45a88f1005a368c47f82170abe108c1b9872f0eb100b605c80f7005a0ecc22e83ac8aff277c4fd8c0a80af0ad402b86688a4718bc3ec87e50fb61fe44f189fb168e196419c8aff0bd630ca274c4c908b5136e2b98a2a896b0bcc156815d0cb512ce2d28d8a895b127419c833b02fa30e2247c5671c75121e2af869689030a445cf8a1688cf02bc67544258b3a2732178c5670c4d08a617882ab0452196220ec57118090f161e283e387a216ca1ebc0cf020d0f2621b8af908aa03141e443d388ae1154063867a872312a476042998ae22c42111c2a10c520a841668aa11ac20a64126822309522eac3ed87e313f61e5c24e864d1ac634942d481630012324a14cc2a1059a2a846b08223095206544068899113e0a643ed87e313f61e5c24e864d0c92349427d83d90c62058c733414d99c2048c0a6435991fa240c44b88d10b4a274a1abc5710ee10cde0138ed2865f231414e88fa865327244e34327864e338c48143219b1a358c45443118c4a270c16d42e78abe1e2a16dc6490c9a18d46ae4253858218d431387d90fca12043ed42098c6a1f643f287db0e0e278c4fd82ab02a60ce41048646847718d431389c70fb21f9438389e30556054c19c8209843e08244de421797aa2f92106c1b91d0a040a0e1c3790aca15220bfc0ef16e10546002896e81fb08344ed40e38806388c2e6407d86ae0d6422c404585c2091c68940098c9e001419280e9128a20bc48888a312de0b2c0048045118201f44b3867f032a140c0718dd51ac6259423a862915461f643f2824d048e1db44f18c6f05ae35cc149896b070e02e407e86351892191c32486a90b5220a207ec2d7163e345c0a88ed1095a253a071c00512de0b2c28181c306262fec3de407d800a011445182cb122220bc4a2864f064a13ac338896d1b86168472986290812094c2ff87e50fb605fc37a89fb1ac6191c32686330c6a12cc58f83e3042d011600288a3122220bc4a28325047a259c338896d1b8601f4022896480fb0b2c390862905c20b8c07140458b420b2c26e804500fa19ba022c005122220bc4a285b701fa1f943ed87e113c627ec3a98e7d0682191c32685fd02fe0f5c02240fd800a102c4b44009801200144b788a30596013c46e86350a0603f2027c3130cd20a4402782b48387237431a80fd8386191a004c00512de228c1658911105e251419288c1047a259c0048dc3081205fc07e89650e4218a417080e38fca1f6c4f186f513f6038a07ec2cb159a01f616b85fe801300144b388c112de228c16580e912da01f446e826705b200245ba896509ba381464f8aa116aa0cec44181790be618143e583850972)) (q (ReplayFast.packedGroup 6 0x1b3c3488189032a1f6441082f902322ffc74b8c41185a0b4223ac01f08a211d2398c5331079083e0c9820e803f007c69a8834803f01ac0348061003e298219bc2c50f09007e19b86e7111600343d8800d10260a7c31487d90eda301c2648b770fca1a6c23387db13be2abc00284c3015602c44fd86fb1092007c40f868f90262084415801b0c3609a41338ae90c8a1a1c3478c2d05d71c3c168401f800a206c409829f0c521f6c4ef8aaf001a1f643b68c0709922ddc42484c30996130405580b1086e030c3f1879713f61bec410882b003619cc4228ac1003e2dd430d82690c8a3214398401f800a206c0068b771092204c14f86290fb61f6437d82d70cde227c0588813104220ac00d82eb0c6a007c354489f80d601a40308ba7174a378a445c00d0f6201ac034806114c22206250884890d7301c0618b4a907f0a7c05f8181166d20c641e8567108920b62578ec0902737644094829801a008c3de47ef8cee31aa3e8c56d0c491f2e1718a4a8f1f0e5c33441dd83ba0ada3c6c635027d178e12185e28eff11043a5475b85fa0ad2398c59113b11cae2508a9c8e3f06b401c846f021d1a9637d828a896710840d88abd11421fba210c34d06a209944504207885e01942ba86131b5a205a0dfc99312d61a94259888b0842260410381bf11fe3b0c5c78989127a22ac38cc5a515f51a960df88ff040e3b0c43588ab0596002431489890e3e26522bbc57f0fb512ce0df88ff059a081c761896b095e18a43ed89fb0d4a1932256c7db13f61f944f182cd095910860df88ff084222ac0df88ff040e3b0c4c485a512d6110e25084338de618a2210c2cb11550e5631984950c89056631d8a4e827f0b1409f40cd817e1f9434d87d90eda1bec07c80cd02b226aa0bdc0bf02f603e21b9c3030cea2b321a1c4af1bb90bfe2548ba8856718d41778bbd0fd62aa2110c4af058e2eaa0dfc989132625ac0df8343040e232417f829f06e6222c11089a304c238ac4c082b317f9088617f820711920a7c0df862b0fb6277c5408221072a110c22082b313950e5624c84ab053e18ac3ed89df0fb21bec1a182d712aa248441f83950e960a14290851f017627641b780b108990e5614f862b0fb21bec3fc87db13be128424c839506860b5c490883f04d209ac133871911ca1b8c18189950cb208b40ed4395853e0b5c490883f05120a0c05f80bb018609a4133871911ca1e1c18184d515e62652110c20711920bfc14f862b0fb62a043ec86fb06e6222c0df82d7072a2f2c1108289050602e4133861f11ca1694746878484430a7c31587db13be11241ca80b113f61f643fc834305ae248441f8221132a2ffc32c802d0b3214ac11685cb0e9633443dc422186ce0db414f862b0fc21d4c3ec86fb0fb60d0c16b895512422104181830b1376239455e807304ce0bb465489270e960a145b389910efe14ac1108420872b0a7c31587db13be1f6437d834305ae24844208b510896113c4bb862108720db41b38285050624f405c81d1072a265418689bb178233cc01b8663074607d21cac7db13f61f643fc8bff0cb200b42cc8eea86e70bfc05784af040e232414f81bf05ae0dcc1ca862b0fb21f6c37d89df13f6112c227862106ce0a0c49e81d1173e264407b88aa86e70d0c420855b134615ac130893d06e6260433b8d7506a2090c47a437397fa18a42968a6a85ff06fc420886b1312264c4b582ff06860dcc44584b313021e3c3bf83510d2e3a14472823f058e0e442ad8aab086512ce0dd87d106a10e5642088a111ca2714652437385fe21ac0d6835103e233cc4b18106868718d431788e50606265217fc20710d626240df884106860e544c086770966239445082ff06e6222c0198b8f0aee36ca1b9c677134225ac3f683728967264c1ca89810cea265431789890cee12cc4c845c7858e3b02259c75b16350e560df834512d6264c4c48841072a2654181892711ca18d43bf4395932618bc4b584a1037e0d0c1a2820710d6262445585a5096638cc49e855b00722b946d943738cee19d44c98991132a12bc70141bf837e262212ec4a3053e02bc31487d90fca1f6c3f187f90d36277c3cb80ff01f229bc6148b8509ee1dac1ca807f017e00541ea83730e561cc4353868109b20bd42e341bf90821f2c0df83471706222c4b58bc103522604251825d10d602bc45582611322167410388c9053e268431587db1b22264a0dfc25d10d625ac3e58179040e232442081bf157a23d44458981015e128c455829f0c521f943ed87e30d36277c4fd8797089e0dbc35080f7132506fe1a5825d10d625ac3e58207119222ac3c681bf036a33844c0899311ca18d4162829f196906fe036806510d6081c464888b037e19dc33a89931342265414f85a50ff70b3c6c2425d92d61f2c0bc8841035a06ec742888b1302128c45589930b4a0b3c32687f10fea1e841af87970d8a0d8427d855b13463ac4206825d007225dc23783b284bb09741a5867309ee13244ca47ef84ba0d2a3e5c7cb13111f9e14f89c68f9725ac1a489930f961f4625782611322268445587ed01ed1f2e1a683491326222c4b588410f96260433b8675132226543178bc111562c6c1628a0d11c91f2e44588410f1e18d447282b702422f023c7c2610eff26444d085991c651dae2518a9a8e9b0dbc34342af853e18a2103c2070ed6) (q (ReplayFast.packedGroup 6 0x6fa175c5d7037d09f62ee81be841f17440df41e383c606fa0f3c571037d07762b981be826315bc0df412d8a72079a08cc5390bbd044629c8c1281d715640df40bd8aa606fa05ac551037d022e2aa81be80d7153c0df40698a72268a030c5d5037d012629c8386805714e41c24029936e06fa013c36709422bb4012c7f30891006e3ce8db8801f126420b400d80c201ac0348a61001e00ac013801b106a0034002880708da118426e88291099003600d8835001e0184013800d103604643ec87f9004a202c0da80290c9e0124152808b1a6a2124260850112be0d32024c813001a297c0ac84c10056364a014c1b5106a01a4030800d16ee13741b98d95026235da012c00f003620d401286e7023201ac0348061004e00340998029174e0dcc42680af0116012416b81dc80931f6c4ef87d90ff200ac0138c7314262122012c025004e11b452d402982321f6c4fd8ca51091006e424800d00521e6c0028807102609c44ce800f004a009c00d8adb1015006e00786290036209c16684af041e1d8a00dc005100e204c0158025104220ac00d800d08e2012440584ad059a12bc422876308563362024c807004a009c55c4029886e11440078813001a04643ec87e10eda1d4c075880b036a0444373829f0186301c22c84c1016a02f4424802916ee19d428a851708ee0e9c1c48049025900a600781190fb200343ed89df01d6202c40981110dce02f442480b50eda301c0da89fb150210dc410882b003618bc267827d0cee21140148c79107900a608c87db13f6003c3ec800d01d6202c40981110dce0a7c06180bd109218bc0da80b504fa19dc4228c850eda301c267843708b204b4175802884fb204c3b686e7180e133c31784c1086e030c22c829f08a2003c28a86c30a2e11dc42283a707123214014404990261db4603847b0982209c3f7884501861bec21b800d095600a45bb86750a2e103402485f70b6e34ac33681bf05ae337a024c00d0b421e12014c8451026030c035802b00522084415864f0c5e01244f3827d10820df42a987330bc215e43bc42eb90261db4603847b0982003440581b5104e1fbc422843701861164661867510922134255862f0092279c13e8573108109f64f886fb141609f42a086cc8093208441585bb0b7e0122096c00f017a204c08c87d90eda00343ed80eb101604443738c07098206d441387ef108a030c14f89fb0df60c94410882b029e04b46618675109221343178bab17fe133c5758c850b421644378412d9026003440581110dce0a7c5e68361104e003c030802b004a0eb4213804a817b20f4409800f02321f6c075800d10160444373829f016a124405e8bcd109204b44228a810b321b12096c3610fb21db4096820f0aea209a0e0c68705d504b6409802b005207044138d51025a21020e0c02b004a10ac1d6412d8ba2154a08cc0b50c4903ae08c80eb100d0466409829f0c521f6c4ef881d109103ae0078025004e06ec083401f94ce3aa2007c02b004a009c00687b1003e03ac3de800f094604b41b081c1016a18943ed87e3101e277c3cb82f9106a11cc55780ad003220f4083817909f6269c08c840d108a15d41d642f9801a1ef42378827041f0d9c41e41c1801e04cc075806900c2009401381c1020d04b600687bd0f62003c251881304e200ac013812d0f3626743148bcd0fc620d43cb8b7d147504b600687bd0f62003c25180b50c4a1f6c4ef8a810892187439840b5805200942ad81f504c220c204fc12d0409003e00680eb1016044400687b10f7a2124250881304e22084415801b0f36267431487e50fb61f8c4f189fb0f2e027c17082e3016a003c65a82010c9a18c41ef8d39149a0cc4772400f801a003c3cd40b5801a1ec431487e30f2e1ef4250802b004e2f343b188350656208c234409f902609c44ce800d0f621e6c31487db13be1f6437d88490f7a128407580e9041e0a1417c809f003202d217cc00d0f6221244098271133a1ef43cd86290942003c3b140b5816a212204fc8490942027c05ac00f0afd027e42480e91056027c05a86b9001e152a107c8131042006c310826904d6112c2248019001504460d68025004e041a075c00d0f62204c035806900c21b9c14f86290fb6277c0758621022229845c38848822301a4030806b102603ac1338ba7001a083c5bb8475106a1b9c3d887bd000a206c53e8111102609ac058829f0c521f6c4ef8621182e001430d89fb146e00ac013846909822204245868f1091083e034806100d6204c075826b04d2188430d86e7053e18a43f187970fb6277c3f2869b0fb21fe400687b105f238a432d82f704fe083c1a983370162298219bc06b00d2018407d8015089a298217cc02708ea0be2075c00d0f621b9c409829f0c521ef407584750fc61e5c01388491aaa0be6260808a82331f8c3cb87db150220ac00d859d13520d6c29840eb81d611e400f40eb8dce04640758813017600343d8819510360a7c31487e10ea61f6c54089df0f7a00a4012800d05f207d42b98575107a39240df42f9901e30a4415801b048a098442282f9107a167453685310c020f541b7835a85f3159c41e41198dce204c14f86290fb21bec1428287001a1ec437387bd1092204c14f86290fb627ec0068119066e1caa08cc813053e18a43ed89df0942244c0c0882b0326006c11586ad0e22) (ReplayFast.packedGroup 6 0x146e28d8102837306e408141bd837a040a0d1c1a30205069e0d38102835306a408144b98972040a286c50d020506ee0dd81028a1f143c081446d88da040a235c46b020511c623881028a17142c08145078a0e040a218c431020510b62168102885710ac08144ff89fe040a26fc4df02051386270810289bb137408144298852040a25dc4bb020519c63388102835f06bc08141b38366040a27ec4fd020519de33b81028a13142408146758cea040a0dac1b5020524b63148a3d18fd249e17c808a9243128463f473d88060ffc1fe851d0ac20d9c39e48ff9cda2eec59c48fb84c22aaa470c3ff08061512462cdc312d9021627d84f7010a2f7a453c40f094a13ea2bec2ef0af9221e32a84f690cf0b0420248378ce6249a418c831005115c640b8de10ae1015e18980568a03034456341038206219c28088fb000a259a3d8c2a10a83140c6e445018a022614453897f0b4a276c4bf85010abe2ac2280c501118a23fc2e888bf0ae60e0c06e87b08a0324840818867053e2614453897f0b4a23fc1308385106e15ac49c8501130e18bc31487db13f6150432345018ce614022a0c7b112fe20dc2b58939124223fc1c282610206219c14f8985114e169416282cf11c2150444389870f66048c7348bfe906f23fc13089210206219c14f8985114e25fc2d28967129a20dc31587db15021ec457d85370a62027449c836f06da0d6c24c8bff0a82261a490c10310ce0a7c4c288a7139e25fa486c6730f1d23fe4b38985114e040c433800511f623fc16282cf11c2221c3d88067024629f433c48ff930a260c45385a112fe236e2b38b1b11a7185c70d46fd8ace107619486268207229c4c2897f0b4a040a09fc635027e0cbe4e187d082071bf4081832f083a234c4c286251392191a37ec103065e10743f6445d84ce11720dbc1b70dfd10762ad855f0ad6159c49c8983007219cc13081f50ae2078435c8a1100e10cbe37e88d30206236c462832f0a0626144868647083a1f6c314441d930a18d447086170c362a0420e8be1130510764c287b113b610744b381d1095e0a0c44382d719c11bf6469810311b61bf437d89fb0fb2248419288ff0c4a221c2b38aef100e260a493c807069606dc35c492384c21a5a490c32f0c512436326898491ff261432684af12cd12c625880c891a7040c4538985058a0b3c56b88e1110e23ec1818ce10f61040e453898502060c94486888715de1ec446982c511c2048c7098baf0295234e081890d110e25fc4c28987114e2aa43f88a3711a61c7c754893891a726144c388db02062434443897f114e2aa43f88a370fd61db41928aef1192189449c88ff007212446a088d2923300e423782f914ed24364538985059e261c4b3897f095e2aa43f587f10eda28dc47f8624921707742a748ff930a229c4bf85a512ce040c2af85670ad6260c49c83850072206c3d8835f07ae043c083836100e211bc05c85df176a25ca472c6290fb627ec3ec87070df618bc13382c505de08845758aff040217b464348db91b630c414a48db91ca261446d88fb114e0b2c0f1897f0b4a191c47ac7f1146e31c2472c8db130a18d408188e118622b1a46dcc3111b32a24208881b0dce2e5408348d58fda1932469caef020d23267138ea8839307242b78039070522fe0f18b9f0dce1612455c22f0b9922860308668913f0fac2d9488b895e285440e41a5834a1ab2357c2f90d5d22060308666909b093c5b086249093092c170833e908b030c15082e50c521f6437d8adf13ce0a241bb85b703a2150c420c1e7017908d60958322813319a4333860d013205dc36182350d9e0c7241ec65f056d20d62ad855f070d20c62c280330dcd20ae1a482b70242203a414c3791766377c53248279762265a119c34d046605a404a8070904316344e647778cbe01c40378348801b00343bb44b3801a12ca210c00d08411dc60068770841b0034106481f801a39ea240c00d09011a5e0068696824f0034093409b801a026a14bc00d052d206e0068e849027003473f456f801a15ba033c00d00cd203e0068bc0900f003449347af801a1eba2a0c00d0a811fce0068ace8fdf00345424501801a14023d9c00d1579079600681e48e87003455b4731801a2a421aec00d06b90f3600683cc8de3003454a43cf801a0f3a1e1c00d07851b9e0068a228d9f003450b46c3801a281a35cc00d13751ab600689468d1f003445f465f801a2282038c00d00e1190e00689b4886712a421945ff8586190a1f6c8b510ea0fb446545e3899a30fc27b45df8aea10bc6b245698982197a08ec5d9061619b2013c4a10ad20d9c2cc80270c32187408e45398a72178a103c539040d0d5e29c8b00837f0d5c0df40578a72015a26dc4db037d0a6614c81be883b10740df45dd8a7217fa2edcc05037d0e8e29c83a2839307240df457d8afa06fa2ebcb17037d175651481be8ba3368c0df45859ae606fa2b9ce95037d0a5e14b81be8ae33a1c0df456f9cea06fa2acc5db037d155e69e81be8aab254c0df45538f6606fa2a8ce0d037d153e2c281be8a9b155c0df454b948206fa2a0cb13037d14063a181be891730240df447591b606fa213cc99037d105e6b581be874f307c0df41e583ca06fa1c3cbdb037d0e165d081be87032eb40df437397a206fa1a9ca2b037d07860f081be866f15340df42f98702)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c44189530602203c34b8863053e1fec4b7495386960d34037880e867325b42b388a30b3a0ce447b8a7d060619ac1a58171101d0ce64b688c11146093c19c4329853a0ca219ccd150fca1f844f187530bf2309c460829d05ae3ae419c467f8606251202bc92111ba015c17e8dc1069a19fc407405792da23dc49088dd12d2159c451805712e200f44a8c2a10c4e253e3ed89fb129b37244b740578626015c2c2494b97ca16747254949861a1ae440781bd06a1251e37381bd001925161a5834d0352203a499c00912e124c60f88106925b0c34407492192da25a42b388a30c4a1f6c4fd878d12dd02660308131013124361758061063d23ee215893491e7137422f48e5855e218a11dc2c1047523861668b52917b06a40de8070865312b420542f3853a0ca468a421d905e244434b8d6f06960d4446e888305ae05e440d863509522a2c10e830506161fac3fa88c112e21c1c3fc879704ce0ab42f982f315ea045c0ff831109f6157c20a43b188560ec2433c431020508ee133862705b21f944f188670676020411d48618aea243242fc4dd0cd5200630a86610c1d1fce27086650faf1d0c3094739891a139a398c1b50e611bf633b81bd03521bf2397c7390f7d0b5639783fe82cf0b2c1a081570b421f6c3f089fb0ea617e40b3822f05a91f4e2db806a8efb01ec0ce405580aa23920a9c05502a512b602a84ac84bb015412e470b80aa1c2a0b3c05502cd0d6602a83588d7f015435f45ff80aa17fa3bcc055183508ee02a823a8413015410442d580aa0b52129c05504a508f602a823c8ee70154616475180aa27620adc05502b51d1e02a8d2c8e7b01545c0471d80aa2a9219ac05506691b5e02a8a708d93015443046a980aa34121adc05506b51a9e02a8e60833301540cc469180aa1b5a345c05518cd1a2602a8d068d030154628466380aa321a0cec0550339195e02a8c1c8bb7015452645c780aa1f4a2d5c0550b55166e02a859a877f01541df457980aa1a022bbc0550d15149602a877889b70154364446380aa1a42201c0550d51017e02a805e8803015435343ff80aa1d1a1fec0550d110f0602a8b668777015450743b9853e2d421dacc4b086e313c38e41bf90a2001444b411989ba11b422f407d8d720c2c184855f0aca01a449d8111173d0176250805d06120c0c2c78875116633a41dc85c680bb0eec03e81bf0612017203ec05d06120c0c2c78875058e22ca02ec05d00fa26941da407d80aa10dc22884a11912375414880b903a201a431287d90fb61f8c3b689f113be1e5c6698af900fa2e1c22484c1098600640f4866f069216dc08c81790a8e15e41e784fb0a4a02741ea89d8837f26940df43bb8ce609841a5405d80ba23341da83b98abe231a1dac58f10ea06fc1678892837f163c43a86250fb627ec46384a31c4a1932077c4a10aee189202ec0ef00ba18943ed8a81037e0ed44bc8bfb00210ed654083b51b7225d21daca8117f63a3a0dfc0ef12f626345fd8e4881df09846c7405d8abe25d402dcbfb0f15015602a805b00ba0ed41dc83bb037e03bc49988fa86e706a403840ef837e0ffc200894501de252468683bb00aa01741da83b900b6118c3b940ef81de13744b087d710021d440df83bb00aa01741da83b900b6100a077c1bf0776015402e83b50772016c4a280ef0e7a24c2077c3bb07720ed402e805b00aa0dcc45e83c111e60a7461a81bf11c2157c07743c188d606fc1e083bb07720ed402e805b00aa089c1fe86b912c21f5c40084638ea2100e4708c3487fb0f041b988bd01ae217c14f89470cd6258206bc46b007206ec086834f01ae203a1b9c46b046e1df217dc7f30dce2e6a113c42d037a040a0dfc951078225144ae84010806198c49883fd12b206fc09883751b8e0f9c2ab861512c218bc32b88030f2e2e3449082f908d607c453b41bf92a2198c498894512ba0bec21589210f221db43fc82270fae0be40df896085f72544331893102620f044a2840108c60bec51287ff0fae25841b981e90bb5118e4a88663126204c417c85550752217c231829f09b622f247dc95d128a3b54490473f89c219b21d4c2f908d60ea2331c73f1289118e4a2895d094224b21e0c3bb07720ed402e805b00aa0f044a5894c878323ec498895d128a1284490892d0f221db43fc82270fae25844a788f307820a7442f88bd16760364237866308c5253e4a2895d12421e443fc87d712c20eec1dc83b500ba016c02a8673129b25641fe8c3492972514338867712c223cc4cf89479d5a1f5a1e0c2a107810ff62b38ab507f923862af88e087fb257420183fd0b32159c2fb41ef8c2607bc05e48e18a3a238249ec9f10fb23aa249cc4dd193d24ce2af8c348e7b1cf461a490d8856185247dc3bb07720ed402e805b00aa251461a873f87fe0ff42b5836707361cfc31246fd80e21ab4175861284770b0411d425d8312097214dc5990df908f614d823c86b303b41ac47218c6a1c823acc62f0eb108a631d8228896b18ec25a415582ae05522b0c303121905fe2b0817e8137018c04d46af8aea23ea33fc16b1a6119e623786ae823b19cc08e420d80ca0832275c4eb0cf119f6275867c88e713ac239447989d611e225ec4eb09791466275867e89cf13ac27344e589d61392081c5190205144e28981028a2f145c08145158a2a040a288c5110205) (ReplayFast.packedGroup 6 0x2242023c4a3008d083610686248ab311d44a1803912e215c42ac80571122150423a89430ae20834301899a8e6315d421583b28c07180c4c7455988ea250c2b8820d0ab1180e30186248ae311d44a184710ae21562301c7db150230ac362455992e2263c2ac8e2f133515c623a894308de11c42b88361007225c44c7855b0ace157c29689990ade1c8446786031122207c4cd810701ce08d4482829d16fe110a11ac81f04c2052c0a4834916ee0fdc0b982350979180e458897108de25f421b84710072128c4cd82cf0866193414e87eb120a1db440d8b77020e0f5c05c807108b20ddc2ef457188ea250c4b88571041a180c4cd420d8072156c4c7855f0ace26643908d81021e0834038472183c22aea301c47108de12845a7897c8adf078c6f5856e8ae315644c78561956214da2acc98f116216944cd4541895e266a23ac42708ea266a271c56b144d11d63ed8a8112e2263c2b5836708ea22c2268c56b06ce11d62d28536884f3aa44c7441d8ece279472d440583ce078c213437393be2a042248bcb089d0d5e4ef8a8119950ce629780b3015a0d6a15ec5251d6d0ace14e8aa10809090606888d881b7034473b80db00e108f62b28b3906f233e20b3c6270fca278c0b38d12843b0d5c39f880e838706cc03840df8aca070a065c46b01bd028624885168133197c15a4057835e043a027c04f12d2028447b896f0132228c02b821d0596169420e409980ae013c451896f014223dc10e80cb12e225a42ad856b001224d44318099078a08f41208881082e1392120c55508ea0fc42d9423d807210ac23884e2819715044b440a192de25a445180a1019625c46ad88a300ae08f44b740cb819625bc02780571146158446e82c50c6a098403089691146169432381e70fe20e1c1f58a370b6623942ac88c0819702844b7804f12d2015c2f288a3047a098441886971182237415980ca847b0b3c162888309662372050c8a312d2015c027896f047a218c0f3826110621a5c46088dd0142032e41b8970814318d416282670b4a17941778aa90e421fac37d87070ff208a434a82ab02b217cc25a81ff0b6e172c30987bb0d7a1b940ed8dab0142032c46484c911f508f614f88c1117e078c2c289351c1e0c2446e8971058a232210ec2a1053a218c01e88c112e2067e06a85d101b207220bfc1a909be040a06fc42b09ba089c08e83730205013e06f886300ae05fc10e819f11ee013c14f8d8f1181013e10e8057009e24d42ba8969047a067c47b821d02fe013c49a8057085e1ae41a5419f82fe037c0cf8862847b208430a421d82fe037c431805704c223dc0cfc2a1001105fe02b897102fe09840cf88f682ff037c4318057009e24d4103817f1182228c4178911043a090447b823d12dd090606f821d10c6015c0278935040e05fc460829f12e225a42af88a312de1d6462d82c51106019c46e421d80ae013c49a89710aea10ac0cf88610c2623dc2c385391289081e1318206833f037c43189690abe2544451417f92e225a42af8057114618943ed89fb129a23dc13086e70695037e027893500ae037c217819f02fe39cc4b8419f9182015c027893512d205fc4b8821d11ee0a74120819f0e85090601c857503ea04444e685d91bcd08760bf8971118a015a0bfc05701d225a42af851d114600f447b826112de1a5c46e82c51585037e074804f126a015c06f8971007a23dc2ba803904c21abc30987bd04821dc408840df81be013c49a805702fe067e13088f7048a00e445187bd03d20f5c2408179033e230444182c915a105fe01c857500da07d43de811101a22aca06fc04f126a25a42af851d00ae15d401c874301be184c0fa80710b6e07444fa857081bf15d4578404f80ae05fc4b280df11ee0984027896f0d2e087423681bb069e0b5c45188dd058a25a42af82bd0a2a124418842bd898213743ab8970843b015c06f88f7009e25bc130869711ba228c162821d12d1013e02788c112d2228c431829f17c61fec3ed4119858a274a06fc04f118225a42af829d0c561f6c4fd811910c6037c4b7411992d2157c02788c1053a0e24015817f12ca228c31587db13f62a043f289e30a3a20bc48880e9007a25c44b782cb0b4a0114323852f0c660d9436b811881bf228c6e48932809f25a445180df11ee25bc16585a511ea372432389710c6a013c46e41c3898213740c78ed681bf05fc4b2805701be25c44b789690abe228c3178aad0b4a27ec32382cf0fde220a06fcc8901be1ab46c7417f92d2228c19c873112e205fc47b8309052207444b785a50c0505fe19c873112d2147402b85e5114605fc1508863057a074449e81c2857b134414a417f92e20de41c4855f0a3a20bc0bf8b3903a21f64392829505221c1c3b689f111ba02e416b86cf0a8a0af4768845900e608b43108619055a0aac0ae81ff01c51cc64b488a30e6223dc4a78ea88e630ce44b4805711463b2c398888312de0b3c464433992d2015c45188c1067225c442288f704c22484431896f0d2e23244aac2c511b924861bc83890abe0a7c0618be30fb21db456f8d010caa3b42422c84500790ce64908b390fb62a044b48339114524864608057053a0a7c47b8863118b098441b47fb95020ce65ee896e80af25a4451896d0b3a159c49088dd00ae230419c89710ff623dc46282e5053a27f44b747fb9146)) (q (ReplayFast.packedGroup 6 0x7dc5e687e30716381a09ac4c90c521f643b68eaf08a23acc09a41998276000c17282d70992193c47b896f009e13ac70e817912d2282451e8ea8826b1f6c3f187f90f2e04d46f2413b86b204ec44788890ad617ac441413b86b2000c0cc838f0742194c1c482d70992387413081ad0f6604ec31487d90fc61db43cb8d3b07ba218c0618ed107090f7660384a110dd04ee00182f505ee0b94264829f100a218c43784370b6a36c409d4359800606641c783a10ca6000c172890311da206417a82f7099223dc47e843706b216d42508367027636c45e6438f8332000c16b84c90c9e200c3ff875f0f2e28dc314862504f22be422d838f09f205e470e867d009d0e8600182ef05ca0b5c2648ccd1bca186448188e9111e0adc09086ad1cba21bc0618eab055d066632784eb00060bbc0cc88e70c9e13ac0cc800305ca240416b8952833315b402886250fc61e5c264870102f2000c17782e505ae06641a688d08333000c17282d70332254c48141998942013a09ac9fb0c5e13242548a0914f637cc5ff84f3026a15ec20786dd0bb504ee25087610f222e1c04184f7027606621cdc067069209842754369810610dc2248bd907a5020e04184f685a715ac45442a38b76349c44d878109e6129c0cc427f8c4209fc22b408b81160a1a0edc7f90eda132430e807708a9022e72c8b1c80ef185c29f8ccc8007000c03b862f12dd01de001807715961ffc51b86250abe25a2001c07700060a7c14e84c90c9e09c404586250fb21db43fc8b45178a38f45838e3f11d2240c43789410d5e044409686b4811701dc2af808b0c5e2632045c43700ee000c2648acb0ffa200c3af8af91d3a09d429d874a80ef01dc04581db0c2e18bc4a0898d06ce0a2e754856b1a05076e0458077086e000c2648acb1b621ff440187610f221f643af862515f23a7413a874b03b610dc68f87290189076e25089411d522632062c44b089213cc29483d50d8d022e03b843700060a7404588fd120618bc2508db10ec21f643f58449018a1892045c0770992077404587d90eda1fe474e865d06ee1f4a045c077086e000c14f8625011621a4437862f094236c43b087eb0892031629686448117077403b864f007203140458a250ffe38f471f8b311319022e2648af91d3a02e41bb808b03c2031e40d8106818b00e403b84c9070a1abc40d81d1020e02e457c840705460a2a03bc003053a0a7c264864f12de218c02788f712d218bc5a384eb0ffa0e144fd881b11461ef430282c50b4a0b3c46e8645110612445d140518ada3b546bc400380060e6a017c1ff03f2176a001ccc10992114437d876d0ff23a8475989ab1596197457980c70c3218e431b85b7050618a422a81d1045a1f8c1bb85430e821e5c05e84150ab613cc028840100be0f4c354869d0dd20f741d0802f0006076a028c4c90ff22b2c31487e30f2e18e437d8ea108a21db4759865d0c6e26ac0638af3050608b430c84550a86105427984f903a216dc1bb80bd0ab61f843a987410fca1bd40628e3d178a01443018d69031a065c03b83a107ba136c3a285770af20ffc38a86010f061ed425b836706d216bc34381c505a6084203cc07700f213e2041c08309e5014602884c908a218b43ec87e30fc21db43fc87970ea63acc565865d0c06186431c863708aa10541be84f30e661cd429287bb07c218042e546518cee06ec1a74603899233222f4c2610bd219dc1a545eb8c4a1f8c3cb87d90ff228dc31783251c6612846e785a514d234ea2f4c677128d163e16b865f168e196414180730af608b448d458b858a21ca0cec0f90efa03ea03dc7e50d361f643fc880910f6030c06680f901f601ec0ce8d2705ea19621fdc4ab09320bbc157829f0fb21f6c37d87f913be0fec1768b470be631342dd85770f1115c62c788748ab3078c7074541811e02241d64539907a04a403844d1878235342014427885606bc238851a841b15ac76040e581ca0834438800512e1039648280e5084e05b44758971131e266c45885a502321fc43d08a3709a2276c5988943117e2662213c9051336109c0728b23157e029c5bb4427920a22444758d99084e18d42a089990a72250c458898f0ad60d0c4b845398cee09840728575117e10ac43086130b0e14e41a54541916215043c64427884e15644584427933218d454587f1146e15c421389428ae3039445f87a90721156635185418fe228dc598898e81cb03944b843ab8b4a19321cdc7d90c510c06281811881cb263c4cd820d10e2233c1cd836712860abc3ed89fb1502001448283ab112230ac458811911d62ddc4ed81dd0246338470982b901520c042c5848b01c90eae1068871015e12bc6158d9087370e6c3ed820d10e20abc467439b841a21c44ef839b0a820eac44845419502277c1068871000a2414425899b0ca2150405880ab1162169429a861d0bd60d6a2a0c9df089e281424884a1036a11d44cc8677196511d654089df0ace16644e5439b841a21c4467829f07350eae0578541089d0e6e4cd8719116105861bc851d06ce1f643ed87e30eda27c45408741168a2ecc5b8854514ca2bdc1cd8161045a2bf42f480e2846b10342f483aa841b11d44a18039131e25c42ac876513be1fc43ed820d08e211bc3128b310c52156c2af89990ade1c8446788b1053a241440d899b020e169402380e7046a) (ReplayFast.packedGroup 6 0x1aac0df4369864e0b6a0b0c89d112e008c0b081c99d5222a20b0c1bf1162035406c880d0fb62a044fd88a906ce07242b58160839322bc06c84510392161445683130b321c241938b2486bb10746ff41db886e13241d34041808200fc13381da86b319dc45e834e85cf1b9c1a282a3885e026a14bc5a516f50a3e0c48daf14f50a1e0f181dd05220a0618386e7101e2e6206fc57501bd09fe14e888d18ca239a139c1b90dfd08d66278c43025f14946ac40df807211c41d840db822e044c2ed40d9846a0364140846f01b600ac2e840db846a09cc06f8b5703be036a06fc273046a0364234817704fe1ef41e680df09ce202c73b86ce81bf08d4140846f01b2037c09e85d081bf09fc251812f046a008c06c84690ba2037c07242819d8a08d213fc273046a03642368b2f03be078c13f850500e206640bb802b17e509fe01981b9021909ce59d8234825f04bc11a424186ee3b3a097c0d9018e174414a829303be3b14237802b0f36036e762846d01b2036c0548df702de123439c8ac7025d08d613982351cd60d7211ac27306ba09cc1208e7300660dd41f383f100e6034414981e3009207444528975018e23e40f681e910020a044bc855d049e167411a8be484e709cc0f6827e846b0e2428e891510661f643ed87e30fc227c454087970ea636a42a4852f0c0216e42e0837b046a0f54399873b08e2149423186a712ca124c62e427384e60a061208e7300661e640688ed9020e11cc0dc427997ca29cc3f44273848239cc139897912ea031c47c827903c609fe735879884f301cc01c8389122a20cc024851d0aba0ebc1d68471081a024c5f2896503a21f643ed87e313e22a043cb85470a9217041bd87330e76166c23186a7098e13e2139c2411ce612042ef804903c5090606388f912fa03a401e4215806601c209ec0c711e203a409e80331ce600f44a1413d9212031c47889dd01d200f44a18e73126a03440158ed9020e1cb43128179037221fc3f1847309461e5c4118df6818f031c10a80d901a202e401c813d0f3224242b283790c4a1f643b68bb30f79031e12080c704e604f41738ab10f16392472d86af1211031e0ef81e91036031c146834884e709043de40c79512031a10ac1eb00661b9c14741e58b6a26320edc6950bfd073631286171469066601c847102190556257857e827b0a5c41881e303ca01942c28241165e0c241e785e10aa504ee0dc81a700e103e60dc80c5885a040a040c5170a2a11c421a407b8a2e1454215847680f301e4427829f0c521f643b68883180e133c002888f0c5e22243ed89fb13822a04404800310e616945548bff00f6111c05880ab06b614d203dc8790c5e1f9434d80c301f201ec0bc8081111901e6001888f00f20a7443c8883037604d4062887e826b11c45f640c590e6222475485a506ce15ac6004079911e01e40628ad310f1031603c858b000601e40dd8081111a18a43ed8a8108a209c443b813505ae0d2444182b71112039c2b38e3b06ce041c062803510fd04d6001807903760204446862f0c521f6c4fd887711061f643fc880910f62d1c32c84d3099e348c039865f0692031615a82310a72190a040c3250cee162c06240798c521f6c4fd87d90ff21c1c37d862f01d221ec0018bd315fe0f8403c8879037602044468677018a0bbc1338aeb02b2133c33140c590f2108443b408196da222203cc6290fca278c3ec87f90df618bc404887b05ca148c43e84ed0cb217240aa80810d2101de172852280a310ac305400380060bdc17782e505ae13243278051026a01e421b808b00ee09cc13c8af90ede1db43c887d90c4a031409d886e818b277c31784a10e96020c27b86d9018904ee48188e9111e06b41cd4077899201e400182ef026a0b5c0fb807713ae23a2045c29f039901e609a800305de0b9416b864f12de01e4431829f01860abc03b87d90eda13a203cc88311ba23dc0278e5d09d60adc09086ac80ef132431487d90ff23794001876d04fe114475987e30f2e1f6c4fd87e50dea1bec317813500a20bbc172808b010601e430184a5092a04ec229874b00ee16041be873507fd04ee143854306fa1ccc38685250b0615ec323821505a104d609a813b1d8e04d409d86290fb21fe4264813d1bca25ba09ec00305ee132409a86290fb21db475782f50fc61e5c04184010eaa13dc0c484f308a23acc4f887db00a20b9404584e908aa2e5c140861d0546108c1db83d9082a2ffc6cf8548811713243b6827f13e21bec17a82f70cf6076c29e8543011504ee26480030c521f643b6827f1d5e114475987e30f2e1f6c4ef87f905ea0bdc21b84a303ee0da4224808309e601dc1ea86a90e9504d600182ef05ca0b5c264864f04f204d42518af9027a1db448188e90f22254c27b84eb02f2387209ac29f000609e4139805105ea0bdc172896f099218bc25481350f221e4c3ca876d0ff227ec51b845b1bca1914312857b0bce14f41be872f0b9504d6254862f0992020c27981350eda1fe461d8eaf08ae116c6f28401087a19ec3aa82a30a7a108c31283d917cd04d631787d90fd618945e986450be20b3c1ec84230eaa2034200405180060bd417b813b00a204d40cc813d895218bc26484370b6a36c43b087910279014609d800305ca0b5c26489030332128c028899706b209e457c8e1d0eda05e461743598c52))) (q (q (ReplayFast.packedGroup 6 0x2f2408281f4813700740578851095e0c9444a8ca5058e026a065c01d015e21441928a69106e22b204dc3110fd61db404d401d804e224c0af801d094236443b787db0c521894157829d10a2026e44b855b1152159c2b5855f115a227401c87210f0a206c1eb810700e202e4069842f013622941f98bb50a8100760af801d115a032c2578d9104e5032e0e98241052a22c43178325003a22b40af80271126226440680cb10a20a7c15782a917fe1f6c16884ab0932277c38787110aee22a428f847504d61dfa065c15f03a6090414a88b10196007445688a9026a159c59e862508ea1f6a169c80f03e20f5a154c267053e0fec5ff42958cea19fc4a288950d720b1c679887284e71f6c1d0424182be007445688db1151074e00e88ad02be009c4498899101a225c14e8629095a1f6c4ef81d2840f04d459e41d3837e21cc0d780271126225c14e88a9026a0aa444e401d803a22c40e98023112d074e00e88b102be098433b83510197009c44981bb036a2144439829f095e2ffa00ec0271126032c452843703a6081c0bc88bd0376047442884c1053e0072103c1d304c219c41a841d381962294338815f004e224c44b81bf053a18a43ed8d9113be12442578a0510e6109c59e40cb8ce2057c013889309ba032c44b81bf053a18a423687db1b2212442578515035e21ca065c67112721374013889304c2032c08e88bd03a60a7c1a788510d7211b413941d3913a09840e9862b1672156c0308e8307d620e20e9c89d02be1f6c4ef82a91151057e3b482070482074c013889305a618a43ed89df001e226406a85ab007a225c40683ff04d61af43ec86fb115a21442c68a69052a0a343578003170e074421d815e852b0b4c31487db13be003c44c80d5052a16aa169c8ad03a621440138893053a225c53482d305cf19dc0dd835085a7009c449824103a6214444c880d00062294169800f01aa38b45c383ff0b560d841b3836f0a5610ec39a852d113a1a1c1bd86250aaa075476742d3804e224c00188a50c5e1d844ef87f90fb618942ad88a90ad6157c44e846f0a9d090645681d310a2009c44988b10482277c3ed8629053a225c53488368483090425088b1115a074c4288899101a003c06a8e2d170e2abc1ff85ab06c20d9c1b7852d0a5610ec4528735113a1894343837b0fb227c416985490aa90b4e013889303a20754030854c848322c41208a7f05a619045c242d3901a226401388931162090453f800f01aa0ffc2d5826b0aee1e24456867103a62144169889505ce225c31487d90fb61bec4fd8a1910e60c1405c83071cee1b0a183c67110be2284452851d1bf50c16458802711260a1416b82e310be135c75f88a484d71884134826b0e9a1132173c1bb100d0b4e120858d052a009c4498267115a19c4406842b0aae157c28e823b0c56225c3ec80cb0d9a10dc4524295913a2cf440a4241915a19c40e988510b1a009c449829d112e29a433f81bb051a0d3c44a86b904ce18d4218861504e622a459e81e708da1f3c45241d3804e224c10381d3001e277c3ed82ae83a703a40df802711260a7c002858d0c521f6c4ef8769115a29a40e98677051a2cf422784af10e606d41a841d3848222643b485ab004e224c14f82950c521f8c3cb87db13be1f9434d87d90ff21bec31783bf0e261494002880d1c5a2e1c2508cb506de10ec35087510312064c168868b03a638da14ac8b1052a1da44564295848222641ff80e9037e16342f282610b560a540f38386852b009c449829f01d206fc13088350c561f6c5408673052a15d472d889c852b14740138893053e18ac3ed8a810fca1a6c3ec89f10eda03a40df82610e6a183430a85b70a8a396c0138893053e22741bd842b10d62d42120c5a31151081e2c988a881ab12ac6294027840e22741698027040e227445180d50c4a1f6c54085e9115222b452988ae839319d4184829104663222013c207113a228c06a81c911620c241488c89115e08cc4548673004e22b20e4c2410172081c44e88a303921e143ec80dd0eda3942120c0d5040e0a5412088a5018e078c23c802b08c90906103889d1d96078a103c2070526228c12088a5086e081c18280d504e202e42c288a90abe22bc02e862511621f643b68eba84830e3c103c0d50482081c140424181aa0c2445882fd112a18ec37382d7074e2fdc456842f11520dd417380370aea2e7c28e862507e60eb40e88240860b0c1418343a785020352103c0d5061222c417e88950c761b9c16b8bf7040e22b2183c307071f2fec3c24307860e1f6c1c780d5035222b41d0cb3111510c1618280d4860f0e9c06a83af060b0c1418388bd076222b433b83a08763035418488b105fa225431d82d717ee0a021d7c9df114a214406a81a9115a0ec41d788b08763228c06a8675115e0d3440e81b510e506a633b834d03520d2a1d7c8af13be229442888a301aa207443981b50692091445487c30b090e9e06380d4806b11c401a810e87431ab41a8423384660d2a0d4c1a90d590e6e138805d1baa0d621c7c0d50c4a0dd4169889c86eb0a042af88a88503078c0ee8280851b19dc43041ed83a230340f141618a8a152411681d881ab228c44b81bf02c2008c45880d506ea0c643678e71071e0a343c28ed9020e11bc454809703c607b4024855f075a18941b08e40871f06fc735878486eb) (ReplayFast.packedGroup 6 0xe2c0e940b78a3a15ac01080e2814714742b586250fb227c4010836506aa1f8c3cb87db150213dc24b80e2800f01640c7856b0c4a1f8c3cb8007092e3172003c56b0c4a1f944f1805901463b84150829d010e091c164818f04a60dac1b2836706aa1f8c3cb87db15021b4c3ec89f10a3a03f42a28547071613e40ae82950a4a0ffc37186b703b2001c05b814113b503f613c856b0c4a1f6c129835506ca021c12387e513c601640518ee105422a0414a85250f7200f42e640a3810e091c02c82c9031e15ac31287e513c6094c1b283550fc61e5c3ed8a810fb227c413c851d065a028c07e8ce502c613e41c5854513b6165429287b91155028e2b586250fc61e5c3ec89f10a3a071c0b080a281fb14742b586250fb227c4010825306aa021c123824d06ca1f6c54080e3852a176a043c0590592063c2b586250fca278c129851d0fb227c401087e30f2e09e419e823b01c6247c5b8854707160e340b084f9010e058c32a82d081c715ac28e86250fb227c402c82c9031e1f944f1833d04762b44129836506aa00843f187970fb62a0437a827913b6165410385250dc61ee411581c5042200fc2ed874702c622ac27c80a38716151202cc56b0c4a1f944f182530516038c123851d0fb227c411d80fd032a01641b5835500421bec0cb827310de036446681d705120a0c0518cd11d99065e2b586250fb6060e4fd8a81030503f619f833d059609ca071c25306ca0d9c1aa851d0ad618943ec89f100421f8c3cb87db13f62a040718545071603f417b84fb038e060c25b8783052a15da0c1c5a505962c9a07ec56b0c4a094c3ec89f10a3a038c2a2838b06ca0d5401087e30f2e03f437286eb060e136c0e38183032e0ff20e3c26b09f503f62b586250fc61e5c28e87d913e20084129835506ce0d9414580e30a8a0e2c07e854706d61f6c54081c70d9a072c14a852481fb1dd407e85250c6218dc25b84fb09e6060c3538bf08397120c23e84f2838f071c66881d881fb121423f84f281c709e42b586250fb627ec129835506ca0aa4145836b0a3a1f644f880210fc61e5c3f286f50ff209041de827301fa060c0cb82f701c61a0437684c50c72196c195833105be27c428e82030422072c0e286cd123e11f41c584f281fb094c2b586250fb62a043f289e304f2058419f80fd067509ce14e82a1119a036443741618ad618943f1879704e60ef428e87d913e2008415e86e5060a038c32a865305ca13dc27c847d07161b3448f81c702c10c162b586250fc61e5c3ec89f10a3a131c18284f709f211fc23e838b0d9a071c48f42bd8f76195c2e642739bea106c135c47b09f1090613c856b0c4a1f6c4fd825306aa0d94154828b06ce14743ec89f100421f8c3cb8a810fca278c13980fd04820af429285770f720bdc3c185cd067e12dc13543078c4a1f6c5408294860b058c17184f90716058217bc183032e100a168c46317e1090614e824084e709e42b586250fb627ec129835506ca0aa41b3851d0fb227c401087e30f2e1f944f18273057b16542b58b5a84830a8412088cc84e714942bb82730f721e0c12685cd096e290c2ed42a98b4a3724165839506420af2145c56b0c4a1f6c54087370ad618943ed8a8104f21f643b687f90fc61e5c28e89f10042094c1aa836706ca0de42a28b9716e208b414582958b2a276a145c5250aee136c3dc87830d4e173425b88871bd909ce292857709b61ee43c186a70b9a12dc19e826b9bea1d1a129c51d0515092e249844884830364431423b845e3a62115c22b03b1081e24b856b0c4a1f8c3cb8df50a3a1f644f887db150209e40c784fb09ee081c1aa8532840f169c2ca851d0ad636740e9c51d0042247c2a2822d1236173407187b9098e14920e1c439093611220e0c367083a113a0dfc1a3038505c61288b0282cb18ec2be415f84be197a0acc1e1155500660c082f7003105363318aea825312a454d4105891a05c427240cb8c6612545d4401d915e007445140bf886e159c582829d06da0dbc05f884905c2092c2fc8601045a13bc1418269079102fe5ef83d2803302fc5c484cd02c900561b88019002a03fa04dc63505b2099c14e823b138e167c12940858c560dcc3ed40278b9e0efc3df401d803a009c4498899101a026c44b81bf053a18a43f287db0fc6278c4fd8797019612b416684af143222b424e864d0ec618c41ef83610b5614b459e8039010a11c439840858aee1e24011829d13da28ec5ae8ce7031e0b8404284d881971f6c4fd81bf112e00140138893053a21cc454803d0f0a22c40658369029a048c0958e8b19c20f1c45283151c722f3440f84bd040d032e3ed8a81004e224c4068491088e128454c81af0e162e8c44a409b803a22a404d85990ace18943ed8a810d8a111c247409b91520c9400e8027112622b4534809b10e61e1406584b306a235bc44a87b310a2099c31a8385053e0abc28e85dd0fb2111436640cb813a21cc192801d004e224c44c880d0cee19cc25088b10c5e000c4528b3f113a15d438f8851053e0abc0588ba917fe1f642d185930df61fe40658105112a38dc2be815903aa13143a841058c5e163c67040cb804e224c44c880d04ce09a40e0409b864a29a4456801d004e224c0578851019622c404d86970cee1e14001812b114a034c20880a90cbe1ddc0948e1d056a0e14273812d0746)) (q (ReplayFast.packedGroup 6 0x19c446804704462402023c08100ce22344cb80f310da03842ac88cb055e00744b687db176227ec0234221838a007210ec3130b09071614e81c483a715ac1b387630c4903ce040801d132e019c44681d3120203cc4cc896d095e0b3400885011762232c326829d0a05074e4cb8067111a0c1c4b6898b095e074c15e81bb133218bc32287f10f42138c09a893e83a702040af81d309d5057e34b815f12a5074e040896d132e0c1c0708067111a0c0c00e80470fe228dc312855b0702206c1a482d300210386033888d132e01a44b684af060e03844cc80ef8c5e3462070c99701de0384465829d12020c1c4b6806900ce223415e801d0c4a270c02340e181c221b40638901007a2664070886d0102140400840e181c203be4c58997139e0072070c0691316265c0408067111a0a8414f890111960bf40088bfb003a25b44bc82cf1762234c14b408181de0384436829f00ce22344b6821d03a60204473898b048224fc4cb86350442266400e829712f20be423588f28483019c44680af17c60d9c3ed89df089e12bc4cb40e1843a074c07088e7132e18d44cb81bb12da04d400e893f00ce22344c58e47068508760e9808111ce03bc133896d00ce22344cb8635194a32d43f8829f10da25b4033888d09463b043b2821d003a262c4138240843b019c4468da114de25e41b085551c8d074e15f88e68103239c04089990c7625b415f8069062102064738067111a020415f89970c6a01a41c841918c6a0bfa040c06912da019c4468997095e239c31a82c701c219d407782670322074c4bc832b10da06ec1018b21101e087427083c713aa0202195c0af0771074e070867510bd064600e867512da019c44686b9032225e40e9893f0686262a0c8c067111a12bc21b898b104e14740c840ef80ce2234473896d01c2232c063886d04fe0afc057832b132e03bc0e4432b91ce266431d831180ce22344168996857f019c44682c3003909fe7238069050d03864738067111a240415f80e1031e03cc4b689970a32266400284a30c6a2a2c522886d04fe1fdc3f884c11196278c51b866b0c4a0b5c1cf82450679038648088e701c22664079c02312d90386033888d132e262c4b68005194a21b43f88a370e06232c6ea8e731d5204ec01a893e80cf03cc436806706222402033c0e1065a13ac033832a865b03844cc89970c5e03cc43681b5065605b446582af0fb627ec00e8bb10c8a12445d180108657239c00e80e1132e262c079886d13320b145d887a315520c043f8829f146e232c31285850502391a070c0f310da25b4002890101c20af44cb832111ce18d4195830911960a7c5fe882700390cae07080f310da25b400289010642239c4cb82bd069229a4162872b0fe228dc15788cb00ba1612190c303105503864cb817901e621b419089010f6606d46ea88cb055e1f6c3f189fb0f2e25b46aa84c101c2239c071872a864303cc4368311800a25b2079c99701e6240406388cb035a0c4400e801113162ec4169896d1cba35bc1908135057a142449f89991746232416288e6864312842758b3f060624fc473846f0c6a0b14133811912f238cc5c987f1048309046db40f3924a210c00e899701e60c84465829d038a25b2190c997003a0b2c008898b0e5a03444cc87a30ba103ce4cb896d064203cc46589990e5a0042190c29d062225b42368979086e06bc09a893f003a03a4099892510860b2c31480f30fb21f943ed89990eda278c4fd8045040217b46b1812f11fe115c38580b911ce39dc3618ce1002104be39e8163025d0c464c58311035e043c01981091aee029c008431192da0c4408780391c8e24fc1b3801d132e12842d286251a3617d2188c925108606b440f89010046266400e8dd511960a740e28996860f2ec400e43058a2a0fa421a42f781a60422172c6790072077437842df8c6e1d2216ec4630eb90af633a82bc85a300f442b42c1849e159c39342bd92922512154c42b02621bf204dc2c101350a561d9846b00910a2e098848a851327ec4ef836d176e2702104c24d041109e62d2801c84e70b2c00e42278832166436042258c0208942fb41d388d61374113414d8856074a052c00305de099c162863517a63b043f587f50aca15b438387f90f2e1a5415582ad096a32bc32c822903fe1d142e588a70f761ee43e085270d96118c366818d1c9e029421f40cb853e032c2528cba81970b1417782670c6a0abc14f87d90602032c37d8707029909ae0618d4b16c9084625c8210848314a41af423b800a21a2115c865000a259207ac2cf01e9084616e8c74840f16842fc4203837619d41a741d99a2609341658d630d92118c24e87730796136a0ebc42b0ce214420e9c13b0205072e12785a105961f943ed87e113c627ec3a980451a260d046b182e904020b5c171866f0bb616dc70841c58596110c31485a90b2e1f9406589e306690326165862901961f943ed89e313f6011436b84a50191065e2528c82832b099c1778af482c3128432240ab816202ac1ad415d860619a2041c0831c522a5a05bc0b710360c2c12c834a828310ac09883a881fb222444786351636038e162801c816f0d34496835081472a045a440878b4a046202cc5950b4e1492003c56b04f218943ec87db0fc627c4540879704a60d541b28059031e021c123824d000e028c05b83bd038e) (ReplayFast.packedGroup 6 0x82610480288463054448142218856184a0fdc1fb03fe1d4210ec29f0d25084647e802312d106be0578aae81b70d9c1b6836f0b8d023628f85950a61022605786de80af0aac6cb81f901b500460088123035e35dc0a4814b0112015c284810e80af004409181af029235dc0468d6e8023015c3cd801d0f7a06bc03c80110f162b7409a890880af1ef402b847112121e2c2b583671d521f6c54089fb0e36007202bc1af01d2015c248803d01ca1e2c3c285a500a61fc43d08a37021e1c0c3e4803313b61b3c2c24057835e053c1e1804b0066015a104c133042107d60158468819323044b7882f122203220ecc2c50e55067e3f287db033e278c4fd82e306821274258871c83af2a4c16c82670566082431441cd87760a3a0e5c7bb0f7e1a1c3bd80b3155e1352005c26f04da002a0dac765146e11243ea862482ab128c0aa87930fb613ec3128393089d067e16687e50fb6278c4fd8045067623840be81d8833707544ad415d8a3a15ca093c1af0051047611880708233168400e40fb877603ea07ec46f05c900d623880391b0600d2049c1b5005300a444140798cee0a5c0d4405d8b4a157c3f6811880a70b2c1d5402980ba00a4029807910ee024c43c8bc3053a224410e88748127202c07e807910ee024c427805d02be2224014801d15ba21fc0ee803903ea0d1c16940fd80f221dc049884f00ba057c44480290bca078440d81e906920c0c275801d15ba04d443f409f813e0ad2049c07910ee014c02e8005053e049c43c407981fa00a2029c01d0c521f6c4fd888f00521e3443b8053000a21e40498079023a2242093c55910e9047618186750f1d024e44780290c521f6c4fd85a102c200a4444856711a5014e31487e10ea61f6c4fd87e513c600a4447805d10f601e44488053012621e2029c5a10596093c10082e91a52344c1a084430aee0efc0ab86db0f7e066c02985cf1c21024e447802913f61e3443b85a106061e3c44486750ace12840234079911e00a431487db13f6168454088090c5e321432284991112159c29b853106de0d6c04e880a8077111c71d4029805221e4002884f00ba22340f3888f1012008c448819f007621d4338829d0c521c2c43b8881082e228409384310fe500ee0148879000a213c447805d111a21ec404819f044221d2014c05d111a079c4478261005222440308673070e0574309858d10ee228431a86b9086210bc5868e32805300a443a8079110a00ec4278093037611b417b880a812700ec427802910ea01e4442805d111e18bc44681e7023a2224719856b123221fa01dc02910ea223c317829f007604745fe403b911a00a443a888f055e1f643fc826100ba079c0e48093007621da0e4c62f0b6e0bac32c82d706b1024e33b86130862197c0d4403b911e0abc3ec829f00ba18bc44681e70af900a6447862f111a098402e81e70ab2031c0f188bf10ee21fc014858500760b5c04981c90cee007430a86130b1a16dc3ef81188393223c2508b3f111101f62618c5e80bb01744474035806a01c202ec05d10f209cc0e484a100fa19343f88a37161e18920e4c05d10f2072443a807d053a09e20e4c1c9110a017443c8273161e017443c8023112201f431287d90fb61db44fd8b910c8e21dc3928ac703a202e40e68af90b6e36920e4c07d039221fc2b286250fb62a0453288888393017443c8005109e114403e80d910ea0a740e482cb139a22a20e4c05d10f201f4002884f08a2036443a829d0c521f6c4fd846d10f62024011864d1122124426e81d7179222340e5878480bb222400e81c9023a223c02e862f0abe38cc0dd87a3058a0a9c43b888d0cee1082153c5bf0c4a2fdc3f082d70ea6322c1a441c9823a213c0e48875053e09e64e688888393072443b82fd11120474447805d0c5e157c719862503521f6c6fe888c83930474447805d0c5e2024444855f0a3a18943ec87db0ff22a044fd8ca714ca14bc323864513820dbc22084990d9a171c15385c50cb1015614f8054823b223c03ec27911110176447889100ba213c00e807d0b42047203ec05d109e224403e811d918a223203ec89100fa223c250856317ca1f6c023888880bb224403e888f00ba224403e888f09420abc3ed801d0dde22242af804680fb01f40e4887480fb01f44468675111e047442782af0fb627ec33f887704071e3400e411d80fa223433a815f057d01f6447811d06060c2443b88750c6a007413382c500fa222417f8624823b223c08e830710e90476130820306b2213c08e84c109ba022c4424307861209841cd42ff8fb627ec54087d90abe14742d2852f0d9a110432542bf81fa21da08dc11b0d96100a14bc65f037a1082120c2cf068507960f2898e84770364461415182a221ba0c3c85d000a24d2088c11103e903ce40b8dc70bbd030614f80c081c310ec056844a81ab0e645574081916a2304002885280cf019c4b4407786de02c45364067847623f2023ca810d8900264928067111a020407080f310da265c023800912021564465829f12da02bc25782af0fb21f943ed87f90d36277c4fd8d9102f6368406a800f170a0af44c58999005a311a004c99701e621b4070808100ce22341508187059a00244658585043a0b5c4cc801d0c5e2ec438b400981e621b44cb8067111a0b3415080e1124a00244cc80770c51011e4cb80f310da)))) (q (q (q (ReplayFast.packedGroup 6 0x189a1acc0b106ca0cec2c684910092037c21580b1062e0b9c17482d9064e019c118855f11a90d562ba833b80960cec4b4893b06ea02c4014830312ea18ac3ec876d06b22d14260835486eb02c44ee8364867702c419d89dd00c20d9219dc01d00520cec31587db092216341b587050686288219dc0b1005218ac3ed833b06ce013a19dca8106750dae4a0898d12de15ac1b3835716b10da621b892f0c550c0e047830286b302c41b243438cee0fd4130817507c612fa15ece350c5107c6168800503e107ce01181f197fe240a025c58706b100a61fa80290b0e16ca014c35900960fd41e88029034e19dc13084bf02eb024c1a8402987ea0f4401484bf024d00a602580290c0e0a5c2c681f309fa0da4181410d91aa033e6f78902817b0afc15e807080530a5c025836b017a16342488029016227740ba402980960fd41e880cf021a13fc2188507079e2f2408484bf01ce00a20bac34302d90436067804b0b1a184c3a1810d09fa0da4174817312610436081817503e204321b5c57506e2069c1b5813486e315d4215867714a9069e0b38a3f10ad033e0d380ce86d7069c28680cf8a161f5a05ec04b03ce0d64067867701621424286816705a204d40b382d10dfe02f2067c35903ce012c2c6836506d6182428584310a0e10ac1a880bd82ce0b441e78109019e034c038838303c202f21b5c1e70c26098412d874302ce0b4409d8369020605d426f8199021a0e0c0f7436982ce0b4424884710422008c48188f10ad61e7a1b2c1e706060bdc27f81770fad0d661fa85b286ab02c41814347883e240a025c5e900960fd42c685b300ce3934202404b87ea012c2d983c5079e12fc06881270211012e06c8451018e0fd424884fd0a1211c40b68383086e15cc025813c8687267c31289030fb618bc705404b82da2a3c2d982110b0e0c0a014c04b005101564c6891d11c60154434433785d60cdc5cf8070868329d4314433f8b4e129c02183650da90cf617787070ff208a40ca86950be607fc3418caa803f007c5a1433b8b1a14da198c3650bb50cbe2b3868c865b23f42b58aad06ce16642b58ede86470184420413188de0122028c13100a10c8613182f6863f10dc33d845880030b3c000431b86ee0be44d788f886330c6428b8313121d0c660d983110a2d0a562ba842b00e21d0c18c803701e20a5218cc7430aea03c42ef43178e86359a18ac28d05ed08f62db80610a3a08f20a4c28d00e104ce5cf8a38809b04cc0264029829200a20a5c14b0051068e0d18028836706cc0144313897600a2188c4b9005106860d08028836306c401441ab835600a20d6c1ad005104860908028823f047c0144125824a00a2091c12300510c3632784ea8617193c18f43098c9e0c8a183c64f09cd039633780e48607199c07242ff8cd6039217bc66901c90ba633680e485cf138407242e58cea039216ec31501c90b6618b80e4857f0c3407242bd86160392159c31901c90a9e18d80e484fb09f407242a18606039214cc30901c90a362ec80e48513174c072406180c20392141c66101c909b633280e484c70c4c072425d8ce60392017c2c3005d015e1618056846b312c11a419d98420672079c26301e50106161804083230b1c0c8424b89560a220f7c1e703dd0006002800081c7128c07140c984ce03220a6c471029908ce21c824a83cb18bc32c41cd84c20a3207cc47101f106fe0f387208307098c40b41678542059a011c023007905b601e88f682cf0a7c45a415b853a093c4f4840a82ab06fc01441478b6e04a660180e482370a44119829281e310a46e840e3815e06240a340c985b20a0a05bc6c301c900f607188c1053a02dc004801d007a039402780c90ce1038e05b8009007a039414c8969003a157c31287db030625ba05bc01d12d200f407283250bca159c0278519016e0a7415088c110c63754739813b00662f1c3de40b792de093c488882f02cd00f600e896f007a1ec44b440b18ce2039204fc74f0c8d023e26e80e4802300444c5801d0f1626344b48bb10942023c32687eb0fe21db451b87d117ca189449d86790ab600e44ba81e5016e0e0440d82d3020e0d2405c866117660ddc035408f931a007400882cf058a00a447181ad02be0c842754011857a03944c68011064a29744c5801d026a2ec449d832f15fd004600e82cf058a00a400888e280cb00e42378e810f15016e4ba8065118e016c04f40658422099403289750c5e20ec48e82af053e09743ec87e300521fe43cb87af05ae196c260808f0c5e18a43f1879709421f643fc85e30fb6277c37d8bfd0b1a0844132806500e603a441d891d0f5e0b5c32c85b70c1e15d40f3893b08f200ac2e483db08c2100c05c86b0813f038c471408f881a023c094814e80b7084417e805a80c7084443485e904e2193c4b4883b123a07944ba82fb00ca018c05888e305fa05b45fd809e816301cc250862f0c921fc43b289130fea1e5c3f587f90bc61c1c00b80290362387416b8caf01e21884136844b1a9602c4201801d0d0a2f5a078c22902360ab200bc62f094219243fa87970fd61fe42f187f10eca1fdc369870714b203c405781890c4205540a281470452056c00b81cc852f0984173428f853e0abc2ea87d8829f053c0144279885e183a11fc2eb047e02f2139c2dd084500be10d8213008600ba137c0d10f15) (ReplayFast.packedGroup 6 0x2562b380948157078c19140a79502159c2cc8475015614ba052c127026902661538070812b12bc03a40918642098c19982ba804b16941b380251bb901d62cc879e80db0a24181403d80da00f2032c7db150227ec38d406384860b64038405f85ba0c5202bc299173622f2014c0290a2100f6173814c80670a641a7880f05ce0bfa00cc2e500790036006898c80231ab431e400d806623f4006886900320042017c26102e9006601988fd001a21a414b8019006623f40068869123a20ec06388c7000625d401788a900ca1e2c49d80d3015225a409184a1014a238a017c01d0952006401988fd001a21a406388c7000625d4017891d1076019449d80a511c6197c3c580d3082100be0068869006623f401780c7118d00be0068869006623f40178651069206b440d801d0032000c4ba84a90c5e003443482cf1d8201944ee8384805f00cc52b4019806623f4130802f001a21a400c803311fa097449188e300b62a2c3fa879709520d3c0bc881b051a208c174402f801a21a400c803311fa097449188e300b62a2c3fb86f50fd61c1c16386350bca247441d82d7053202f4463807304ce007415582ad03fe07e408b811300ae017c2d486f904ae00ba02dc25d035a0d341a882bf0d59006601988fd04ba016c05e801904ca05d202dc03311fa09843284019806623f40dd825d017a09942188a8d009a0fe41fb861104da145a007c19d187e2cda006c03311fa003400c86771316003c4b484af0232016a007c01d006623f400c8093001a19dc4c582e5001e231c0318349048a1614037c5630b7e2f94539820680c718bc01988fd05ae0bf45fb88e3027e0a0449d405b806623f4006801905ca19dc00788c704fe03ba00cc00f118e00340748019003a1e2c037830d12d2018c07682cf058a016c471406f8f16007401988fd04ba0a644c582910b0a077c0f48be516121f6c4fd86a303620d2200cc00f118e18a43ed89fb00320072034c2990b09006601988fd12d20764471875b1c1e2afc5918239014e0f3a007c00f0032238c006801d055e1f6c4fd803311fa01a412e82a113160adc35181aa80d325a414f80031d2e316c3c5805b861a25a401988fd0256048c15b883d1c260d141e384bd00b5003e01988fd0032238c14f800d0cee0b94317800f012618a43ed89fb003a2ec432284910356052a02ac83d024201c2007c03311fa003417286771316006448e883b12d218bc14f84af015e18a45ff87d90fca1f6c2c8859f0ff21a6c36989df02f6003c22586f709b6061436880ff091201d40a14019806623f4006805505ca0a9400c801c80ab0a7c006803311fa247415781910fb627ec02a82031315015612e80cb003900f603086130862066a00cc0e900a9003601988fd123a20ec01e801d00de18bc03482d7001a238c17e865f118e01cc14f82af18b61f643f287db03621fe400c89fb084232bc0f2898b032e349a006c06f003a00f448e800d053e316c065400d80d200cc47e88c70dce01cc00e82c500de00f400681b11b7a005c4b4406980de18bc00e803d006623f41a5834d0122238c162811b053e231c2c2880f04c201a41c881a0812300cc4a988fc80df007401e803311fa0244463829f055e1f643ed86fb0e0e27ec068834b069a025408d88e300de047404c411b83220c040d086ad1761034601988fd123a0b5c15088e3058a18d41338191060234fc14285a90cc5024614c811a807b007401988fd128a00f446380e9006623f403380bd0cbe015602a896880cf06f4678403d806623f44a28033128e23f2019c01d01220b24192891d107600f40338211131a12bc06882db0fe205f4463878b1cd616b40ef82a7006601c2068c83b123a0074048803d131a0344463817d853a071425782c90c522a845d487db033e0114319863113f6062c0be85ed0bb503461928067042209bc0eb40338066036421b8451146e18943c580d1178e174409d80970092277425181b483d7098c2c241d784c60a4a048c32500ce26340eb88c70f160344735809103d604060808bc683af0a7401e8325042203a400e891d10760b2c0e2870303ae1f643f287db11c61bec3b689e313f601142f682011ac604bc3c58123056e02a416b80b901a626ac4ba420985660a420d5c1230f15020e3ec87f90fc61e5c2f18082833702f41044101820206ac282410b92de157c31287db15021f944f187d9007224a442387ad003a2734243808d013a169c1b7810b066a1d4410582690335042e3f187970fb21db41a18107021605e4237807d12f50d0e05c80d312f6130c57c433f974a039219dc40f067d0bde19d85b08413018412e82f682b3056440d41af867606bc23881cd046106be0d783c707a212fc2158343067615d41b48049039a240c1188023024e02c40478102835f10ac1a1855f0922082431587d90fb627c44ef83590b6e26b41bb81af0aea0da20d7c47108d621bc0d7897a86d30fbc6d3435986760d64058842b19f90d6619d8023039a240a1a1c33b092225bc1a180610046240c04281cd12810d0e4b7833b09220d0c01189030cee01444a080858ad60d9c042434392de0cec24880b100a225042b5836706d20c0c4bd433b867600a41a183558046240a014c029067616342488bfe8677012c0588303067610ac05883550c260d6413286ad017a0b9c17443658de6)) (q (ReplayFast.packedGroup 6 0x2352019c0330031019e0ee892680c7006400e800d0066159c2ce816d00c618943ed8a8100ce23343d68db503c639aa033c5670c4a1f843a987e912821f6c54087e513c61f643b686fb1252211c2ce829d0216023429b80fd017e25ea031c16d0ace16747174033801a240c019816c80af32b42658af8808f0db41ab404589520b34326402d883216641ca8567068234bc016819303020cc2019c4a10ace01d200ac62d0fb627ec1ca8a810fca1a6c36285370a62129428f82d5002900a600685670011006601482e50032015c0194019801a00a403682e5119a011c00e8067008a21bc00c897b011e0bfa00cc2e5053e030c00c82e900c622f413e828d084a0022031c2e5053e030c00c82e90b6e0d3c12282610012159c2ce862b0fc21d4c2fd840d0a2e1244195896e80331304173880f003218ac3ec876d15f225ba022c06705ca06ec1a7824504c2203c00482e700c625ec09a82e90b6e16742b38847128225bc21b804506ce1f142fd840d0a2e12446cd407b90de25bc057800d1b0e250200cc56700320022036c047005201b40d4800880db011c014800d00ce0074167859911b501364078a8d07f20132033c2e501260d32031c1bb069e0984590846d02fe035c182404780520b9403380bc8033156c2af8018808b0d9c21b89df15022d040e18d43067100d60ea87508053011c0b68005001a007401a886f00ca061c022808f08d600a411b885a8053001443782cb0b4a201442c8853034e018c00480b1085600a40818511048a05e42488a4880c70b2c2d280050ace056c19480b7058101160238035001a05b400e800510de01940c382cb0b4a08ac02280d100c60024058842b00da157c024879f01e61244257807b00e101b60f180611bd60c5a031cb1b0c6a021442a4045800a21bc03282cb100a216442981a7008900d600e816d006a023c2368bc90f5a00d422880d908da023c023800d00ca02ac00480b100da018c043802904b60532043c2cb1176209448388d7010e026c31a87f70abe054a055c00d008e019401a82cb0b4a11b40478bc908a2036405580a5095e03dc3f88a3708161f22055c56705e622ea01ac00d008e00d405580cd128211c46af40cd87120d9c1c1825303c615cc07580090b6e095459840ab819e00f44a08471007204d46c08179024e04ec1648409001202c4215828d062d00f64bd838906ce0e0c129803d001208f40f3806a807b15ac477862a806b011c00682cb007a0194068813b006a002409a8095870604f4055403581a22c6c01a8635027a07ac46b403d812a0024058803d00ca0b2c0028937117620944838ea5008b18a40be87e50fb6278c4fd824b008a08046c686bf025e1cd40fb89cf06f901962b5836700ca189204ac2cb0b4a00141278567012a049c09a8add11762094752815b15a202de2fe82e10f95028665b864a812332dc029406d8372219a014c42b0052218201ac13b0069011e006889700da011c0588903001216942b3816d00bf0b3c25788d4808f01b4023805f112e00340b68903012a2404048808f01f21d0c0898025016e23c2048c85711f236fc31a88d1012228b40eb406d80be05b4023890300da02c4004832d11e203340068b310fb627ec10b808584c630540eb406d808e02844808085011e01b4068815501f201c4218831881f30a9c5fa408580be05b40508901001a225c48185a5008e23e404285750856046403d8743062e2184144828d00c20a542d9407b83460b9c03d40a18142011a066c08f016f11ac11b879a8143003459887db13f6085c13183970641011e006889700be215c0d3816d1206169402380af095e0af2023c00d112e169402f8857034e22d40b680f911e2206405080b10c520c0400487e50fb61f8446885670d36277c540804704961d4c24884990076029c22080b711f2030c04580cd046a04340ce40b7811e11ac05b851303661a3c091879a821b16f470440b7811e103421685f70b6e02dc07240c59502169436240a1801a225c02f8857034e22d40b680f911e2240c2d280c511f2028448085750856043408c807b034606cc0a4831682330c4418982f7121e0a2430540a18b4a159c178830101161f6c46884c113f60bfc16b82dd05b20304038861b036610b40508644821b13041738c070e861db40898b5e818b023c23580c500c60c0446840c58366031207cc7191205017e481816d001a017c0588009065a03c647880950149017e00688970b4a05b402f80d902360216228800d11e20e0c2b5832d06ce24040ae8ab10a5d017e0b6800d00be02940428095120200f621580df009200f419b8316810b023c07c80f100c7023c181806305fd017e0b68897001a23c42b5805f004b12bc16782410c32009202fc16d11e20cb44808085116a003444b85a500be23e41c1810d03ce0184035410d905209ec4d9405f810a049c0b688f1065a2404006856b112e1694047846d1026145402f8491064e0432042c16d0232021208dc47100721eaa08cc897001a02c44818009065a0bc447887db13f6029425780f6810b05b4042890281e3023c18182ff04861c8c18e81730331021644b800d023212bc04282cf11e20a6c2388039120215d4215803d0e620c5c3a180f1051216cc43041198232029447841198e320032089c0b10ab6157c2b58061044223c2068c1df0411) (ReplayFast.packedGroup 6 0x4e2ce81710c3e2bec29b853100ee14840098e09045a08bc4d84013878200cc009828502ae111c0b184f6806f031c46040319b02203c0ac400b80320034003800b006200da022ce2f10c500c62af825d007a016c0128065119a00c402288e880cb09842af802504ba0a64148829301a20d3c0b48071012e01ac0c1858d00c901ae4a0835d009d01962af83170b6e276c4f981ec8063097401e855f00b60094494896f053e157c31587d90df60bb43f187970fb6277c3f2869b0062273202dc25d007a157c012886e80b31284062403d807a097c40780bd03420d32022c2a112a500f61a58351036202f2018c189094637fc23380af14de022407f836f00b200c2005c00b00920022005c007018e00342af800b0032097402d8923008a00944238929119a23a401e804e808b00944a0401180220d2c0d2834c80871694726403d84ce0b0c2af851d09460d9c03280430b4e16540e080ad01661d440fd8e5b03aa073c3d34011857e004405e400b801a002c01bc94b0011002e0038039018e098412e8575007a0d2a003c019000e0114478800d0ad6002c01b801c80cb10e40e1863f0c45010e1b384a30a3a2994676879d0f4e1e943d08619087210ec38386f50d322d0c059804303f60192021c043081e0f92032c219026e0ac2022c0070016007400c800d008a159c48180578fda1a8a029c4a300ae14c403289a706b50116003800b003a00640228857120600040b640318d3e1e1c01884d900fe13d2022c0090aea0e24006800711da002c00e801900720114030828b00d606fc47c88b5120605b42d282cf0952193421984370f3e1fac3fb87f10fea1db437a87650f2e015c5578b4f1a860d84294806509f613dc03e840d09820eb4072837700a62ecc038827500e6027c318877880cb05e40c68139020e086c10c80b9043e0c7a022c0070016007400c800d0abe00de48180258b4a12a43cf40078016007400c800d006e00942b38ac9000e2174113886e800f093c2b3859d0592063c0038045053a019445d87cd02d901962c282d710990116127856705922d72003c007027a3a941604025806e0064005801d0592063c0068009004a01942b5800703ce0184022858d0b4e16942ca884712520d1c3168b5d0fca1f8c1228247049a278c3cb860f1dc2103427c81c702c6176a022c56b059201141a384a911a90116003856b0592063c31687e50fb61f8c3f089e3150227ec3cb833b1dc233d402282d7108e161446680e5098213dc24b808d066901964a0822310b9009601b8019001a002c00e82c9031e01940f3806100d600942c685a70b4a16544238929128223340678ea915a21f943f1824513c61e5c3078335081a071a035c56f0b0a03441538214804b05b4006801d001600dc0358ea5019e15ac012406b80160064251801d059200dc221836a80cb0b24003855f027a250475285a509520d9201bc0370016007400c800d02da0b240c784a30ace213431282d70fc61f843cb875309ee051c19740499296003201bc019001a00740048049006e16940a8403782da00141188859100a071401b4049801a006400e800b001215d41c482c9031e00e40b684a300ca169c2d28847009215bc06788cd06822a8c27682e300d9019601c80e9001215d41c482c9031e128c0328061051615bc035829d019e204445b823b008a1b0421b87eb0fee1fc43fa840d012206d43b686f50eca1e5c1b6836f06ee368403e8057176601b40708d210d76084c34181fd0a4901b6123824d04e501ae3148aa10fc63b843cb82d7025228ea024c4a30abe18943ed87e30f2e13ec1b9840d06c20122032c55f0c4a1f6c3f183570f2e0d8427d840d0091014e0b9816b020d01261d98131075900f6571811080670eec2684013907e03ea005c01d00320034019800900da002c0a885a5002600f401bc16d010212843cf80d10abe15bc2c28037013100f60b68065030d004e16585a5053a110c0b6400b8016003400c801d00660024036816d0026233406c8451019a250401c85750ade01243d6810114ed004e14e86290fb21bec3b68013128215d43d6810b01fa01844bd806b016a0ddc0e88bb3019202e447481230151004e14e86290fc61d043ed89df125203a42b58367000e00f4119845100a60164399869f06fe1a4c1ce80131d11014e14e8afa8017003400c801d00660024036816d0596169403284a100a61fac3f8876d146e1c0c63884a100c2079c3b28c7d0f4203a41af86c506de14a40428039051615bc11d8cd3086e2abc03a88b319d2002c04f407580ea1f22042c8bb13722cbc04a406d8066002400e8019001a01b448188570b4a05b425080850c9a1fc43d08a37055e22d406880870abe15ac2b781e311e200dc6f58070810f05b425086c4810b240c42b8327010e22d4042826317f61e6a043c4a10b4a0a7c1578bfd0e321f643ed861911e21db44ef80c50aea11242af836106360c8c2eb85df03c208e403882b502de0ae2036c01900660024006801d02da240c2d284a10f3e156c2af856b00c223c401c828b0ade23e445a843700da19343f587f10eda1d945a7852908ba23443cd807580d6048c1bb8957015101b601c81bf00c20c9c3cd8123016a0adc15c81e905b20814038858904f1018e31288d3163100ce006801d0032018c01981510ace1674165816d0942))) (q (q (ReplayFast.packedGroup 6 0x13c003800d00220b3c55487eb0ff22d1c0f28c9d0fe21d94383862f000212bc0e9882511ae22ec34a8267032a0ab425a822903fe045408b81cb00ba172a009c00705a2004c0b68011000e00342d28023002f23c42b583670ac1004e0098007002218bc00685a50002029423880df00720b3c0b6802305f21cc425788f906c210dc0504013801a157c28e80110b4a004c0b6800d0abe001c01188f10fba1892009c00d002216940008007014a11c401c82cf0e622aa41b08b6e802300244b78001000e008c481867704c205d40088013003e005c006894106ce15ac057821c803f01e4130867708560aa41b881cd117e0d3c02582eb0a2e05dc18440138002001c01189030cee09840ba801100f223a400980178bd22332009c00d0abe001c31d80e90cee0a7c13382ef0c5603043ec897b0ff201ec2158371035e11ac2db85690a21004600380010046240c14b886e800300240088001002605b400682cf000e29ec3f88a37095218bc1068017055e1e8c49a88bf1181005e0b6800d059e001c53d87f10f4212a4317820d0b4a001c0068863126a00dc00189db0061004e4b780018022001c00684a300420624057801f01aa00042d2862f18b60b3c53d85ef01ea29146eb829f0fee0db426686d301c6051401f801708460d8c2444001801a004401080af003e000401a829f0026250445f88cc80270084003800d002200d414f8189094602bc06a801f01d200042af86250fb21f6c3f189f113be004c3cb8c7d18521dac27b84c1004a11e4015845f126d0096466802505f625ea012c007001a01cc5cf87790b8a07b2010c0010022128c003800d0042169431782cf14f608342da87a30fd61fc43fa87f90eca1e5c2f180e118fa0094402885d10ca154417c8853005a215442d88b9070a0d842ef8538805b1fe438384a3000e003465f82ef032a17cc133804103f2160c19e84150e8a0dbc3594025801a004401082cf000e29ec3f587f90df600942ad87a30b6a128c317820d0002001c317800d0b4a22e41b0803301fa00b411d4033926e24240698385082202a440d807102de3872016c261000e00e40ac802d006638741eb82d70cbe196421785b7009a183a016c2610d5e00e40ac802d03a2041c23780b91b56237a010c86f00020044003800d018e23340108003128225ec2ba803908de3a043784001800e008c008800d004223c448182cf000216d43d182d101fa23e201ac0af0312128c31487e50fb61f8c34d89df0f2e1eda013c23f061500862518b3e802300f40138021001a00442d280070086079c13083250f7a0e1402283ed0ba222fc01a8352808b244414f80cb17fe237424881230eee06c40a5403d804e00840088007001a218c3de81ad018e00dc70e800312ca034c20880a90cbe047c02183850611009e0b68021800e0044317800d0b4a38cc5fe81610046156c2af856b0fd60084013829f01da0fb445f85d1126e03744844027800e003400885a50c5e12845fe8e330ab6157c2b581610fd6008401187f911720d843fa879704c234ec01388bf007a0fb2013c85d126e24240d680d3004e387201ec00700660e1401e886505f20a2c2ef85b700aa17cc42a403d800e06b401c86791c3a0f5c08380710612039c151812b02960fdc25e403390b615543cc4021800e008c31788f10f36076c47c85510cf2069a008c96f003200440198021119a22fc3d685d10ae600d606e83828043001c14f82af0fb209840f387ad070a0594474812302561ddc70981b1078e12f40a54011801a157c003851d006618943ec89f100421f6c0098a8113be1fe437d801900ee396c0468941006a23343d6801111d2048c5914011800e00342af86250fb62a0454c808d1cb624a428e87d913e20084009863b00220274494875101b6245c21b81d116ae25ea01ac92904e20a7c01a88e90f5a048c15c883d025a2e7a01ac63b05de329c71b8caf006900ce4378019000e06b406388cd000600cc4bd8e1d0f5a034c054810902de0494237830703e900ce4bd8e1d0f5a034c013c0a908220e140b7807080330d540034015913e1832009c49f0b4e011a008c4c50926020a003c0070039002e30f853116520d6a003c00d006600240148015000e002c00c8011004a01a443780131199004600a80070016003400c8011001200a402b802680632594237802d80720774018810e804f25bc2ce84a30c4a1f643f287db0fc61db437a89df15022d341ab879701c225041b0836f06da15544bd8aaf004e0a8415a82b7020a0cfa013c9410072211c53c80528023001c12e8010802b001c0058069001a006401e825d001200a42ce80590ae2016c7178045053e0abc3ed87e1150227ec3a98cf5072a20bc00a8419044a17dc01684a5011a009a02dc86f002725bc4948847053e0abc3ec87e50fb61f8c3f086fb0d36277c54087970ea6004a02cc00d000e00f412e80090b3a01640068019000e00f412e80291c5e06b43de82d30692018c150895480b3001c0638571035a00f412e80290012003400587ad05a625bc1a48add05ae0a8405e82830c4a250447481b70822152c3ec8267017207443524033800e002c12e806103ce0984309819b012e0d4200ac62d0fb601642d287e10ea605c44fd83951502234c04680150066065c2928181044a100a019c62d0fb62a0436284f10029) (ReplayFast.packedGroup 5 0x2424091814b107a142437f4019800e000c31780011636003200bc62f1c660c340274015802a000c000800702da008c19640158032001c1688017000618bc00085e5005200342ce816d0046017c598881911e21f643f287db0fc203bc58d87f90d362a041258753092212641938009014e111c01080150ba2078c187806702aa28b40a5401585a2069c040800f0186005447c4019802e001c0018001001a05b401180f0802f001c001862f00021794014800d0b3a38cc0b640038006005c4b740098002001c2f2802900360032001c003003225044668013050d000e4b789410032000c00380010bca00a4006859d001221bc59880130fb21f840ee876d0ea600444bd80c30116007c14f8adf06ee0a3a010c0011c2e003200fc4d30caa2ecc17a85f904a219ea008c7d90ff2000400385e5005200342ce88d30029000e0038023000200340018903128223344a58286800700042f28029001a250402d8007000625ec49488470021006e2e18e088023004407e4017800217940148a1d00190056235890a8027012400040118002001c2f28029001a16744e68a831b6a0924128879d0f4227c43fc87c7181e2b8413b84130d1100260dd8134800b003400d80018012003400885a50002001c00980050cee007c00b82cf15fe1e8c3f587f10ff228dc3148625053e156c2b58261117607242028014803f00340088007002e0b3c00280010f46007a00bc001000a19dc017400582da00840098011001a16940028016804305b40088007002618bc00685a5000200140108025111617bc47c83610281009601080070aea00b4012858503c615bc6f58133074a009a012c013000a0004016846b11f210dc012850f000e004400685a5004200cc2ba881911da0e24074862f034e0204015862903e6030c26784d30fb21f943ed84ab0eda1a6c18d84590baa0df417a86550e660674292826b0a3e07f4370402d800e0004008800d0b4a004c0108033006200b2019c00501d21244189831103e2243c202816680630004010838502a900b60008011000e004c00280210856144c260802b0b0a078c16b8133168e2b1410b402b800a03a4040808b11f205041f9814e804b00840098001000a10ac012802b0a36145c23584c111f2022c45a858503c615bc0bb8133074a24340f7402b8042004c002800105ee0c4c1888051041e243a012c42b02aa068c1758316804300340218010802700040098677009e00040098079004221540068011000e19dc1308175059e2aa43f887a10b4a138c42e805d003d00860068011000e004c000867704c205d41678aa90fd61fe403c80c70ca20b5c0f285b706e2)) (q (ReplayFast.packedGroup 3 0x1a6c5408753014e235c01d800906de156400588ba801f0c9400380030c5e00042f28029001a167400c82cf01260014143857101de189424c84ab0fb21f943ed87e10df61fe434d8a810ea600ec004847506de0044005c29f001e02ec0054011801a000c00380010bca00a400c82cf058a024c00286250fb616740778a8100761f843a9800913be1f643fc862f100a215400888650042007c1a4402185ae197c16f865b00e60ed2008c0010bca00a40088624803f097c12c8054800b001c001862f000200143fc892b05ae0d24122806e8037005400380010bca00342ce80290006005c0dd813500320b3c16288d702be) (q (ReplayFast.packedGroup 2 0xb3c051809300122372002c01b002a001c00085e5001a16740148003002e18bc002893510c6004c14388c10fce0a7c16782c517d2024c46e84910013052c09187bc800b001c00085e5001a16740148003002e0c94317800f104a217402f8b3101de2c6c04987d90fca1f6c3f0849909560b1400286fb0ff2) (ReplayFast.packedGroup 1 0x1d002a001400380030c5e00042f28029001a167400b813f01de189458d84910fb6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h44 h58 h59 h60 h64 h82 h84 h90 h92 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u94 := (R u122 (R u90 (R u82 Z1332 82) 90) 122)
  have u74 := (R u122 (R u90 (R u82 Z1334 82) 90) 122)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1047 u5 5),(R u37 (R u7 Z1973 7) 37),(R Z2885 u64 64)⟩,⟨⟨(R u7 Z342 7),Z3970,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1358,(R u37 Z2285 37),Z3318⟩,⟨⟨Z579,Z4075,Z579,Z579⟩,Z1582,Z2467,Z3578⟩,⟨⟨Z765,Z4148,Z765,Z765⟩,Z1799,(R u37 Z2712 37),Z3743⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3913,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1135 7),Z2033,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z398 1),(R Z4007 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u60 Z1413 60),Z2341,Z3359⟩,⟨⟨Z628,Z4093,Z628,Z628⟩,Z1604,(R u57 Z2497 57),Z3615⟩,⟨Z787,(R Z1844 u44 44),Z2768,Z3778⟩⟩,⟨⟨⟨Z264,Z3930,Z264,Z264⟩,(R u71 Z1174 71),Z2122,Z3166⟩,⟨⟨Z500,(R Z4041 u106 106),Z500,Z500⟩,Z1504,Z2382,Z3428⟩,⟨⟨Z673,(R Z4112 u126 126),Z673,Z673⟩,(R Z1632 u64 64),Z2610,Z3658⟩,⟨Z808,(R u101 Z1889 101),Z2813,Z3825⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3950,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1226 84),(R Z2218 u105 105),Z3246⟩,⟨⟨Z540,Z4058,Z540,Z540⟩,Z1558,Z2418,Z3486⟩,⟨⟨(R u7 Z723 7),Z4130,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1712,Z2650,Z3707⟩,⟨(R u84 Z950 84),(R u37 Z1913 37),Z2856,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3897,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1080,(R u101 (R u71 Z1999 71) 101),Z2901⟩,⟨⟨(R u71 Z361 71),(R Z3974 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1366 u59 59),(R u37 Z2294 37),Z3323⟩,⟨⟨(R (R Z595 u74 74) u92 92),Z4080,(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,Z1586,Z2473,Z3591⟩,⟨⟨Z771,(R Z4153 u114 114),Z771,Z771⟩,Z1818,(R u101 Z2736 101),Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3918,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1145 7),Z2051,(R (R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60) u64 64)⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R (R Z4011 u86 86) u114 114),(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,Z1451,Z2345,Z3384⟩,⟨⟨Z637,(R Z4099 u126 126),Z637,Z637⟩,Z1608,Z2544,Z3620⟩,⟨Z794,Z1865,Z2773,Z3784⟩⟩,⟨⟨⟨Z288,(R Z3936 u126 126),Z288,Z288⟩,Z1186,(R (R Z2138 u44 44) u58 58),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z514,Z4045,Z514,Z514⟩,Z1514,Z2388,Z3439⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4116,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,(R (R Z1653 u92 92) u94 94),(R Z2618 u59 59),Z3666⟩,⟨(R u1 Z827 1),(R u101 Z1895 101),Z2824,Z3829⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z3954 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1250 57),(R (R Z2222 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z546,(R Z4063 u126 126),Z546,Z546⟩,Z1563,Z2434,Z3505⟩,⟨⟨(R u71 Z736 71),(R (R Z4134 u106 106) u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1727,Z2659,Z3713⟩,⟨(R u84 (R u82 Z997 82) 84),(R u101 Z1933 101),Z2862,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3905,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R Z1097 u18 18),Z2023,Z2909⟩,⟨⟨(R u71 Z365 71),Z3979,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2329,Z3328⟩,⟨⟨Z599,(R Z4085 u106 106),Z599,Z599⟩,Z1591,Z2482,Z3602⟩,⟨⟨Z775,Z4158,Z775,Z775⟩,Z1825,Z2755,Z3758⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z3922 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1158 71),Z2057,(R u57 Z3110 57)⟩,⟨⟨Z455,(R Z4016 u86 86),Z455,Z455⟩,Z1472,Z2349,Z3390⟩,⟨⟨(R Z651 u69 69),Z4103,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1614,(R (R Z2563 u18 18) u58 58),Z3642⟩,⟨Z798,Z1869,(R (R (R Z2801 u86 86) u114 114) u126 126),Z3801⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3941 u86 86),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1198,Z2170,Z3225⟩,⟨⟨Z522,Z4050,Z522,Z522⟩,(R Z1521 u26 26),Z2398,Z3449⟩,⟨⟨Z705,(R Z4120 u114 114),Z705,Z705⟩,(R (R Z1658 u92 92) u94 94),(R (R Z2642 u113 113) u123 123),Z3675⟩,⟨Z917,(R u101 Z1901 101),Z2833,Z3835⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3959,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1341,Z2267,Z3298⟩,⟨⟨Z552,Z4067,Z552,Z552⟩,Z1568,Z2450,Z3528⟩,⟨⟨(R u71 Z746 71),(R Z4139 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1734,(R u84 Z2680 84),Z3719⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u101 Z1937 101),Z2871,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3909,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1101 u18 18),Z2028,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z370 71),(R Z4003 u86 86),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1393 u89 89) u123 123),Z2335,Z3337⟩,⟨⟨(R Z620 u5 5),Z4089,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1597,Z2486,Z3609⟩,⟨⟨Z779,Z4164,Z779,Z779⟩,Z1837,Z2764,Z3763⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3926,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1167 71),(R u57 Z2070 57),(R u57 Z3117 57)⟩,⟨⟨Z493,Z4037,Z493,Z493⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2359,Z3417⟩,⟨⟨Z663,Z4107,Z663,Z663⟩,(R Z1628 u64 64),Z2594,Z3649⟩,⟨Z802,(R u37 Z1879 37),Z2807,Z3820⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3946,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u84 Z1213 84),(R (R Z2194 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z529,Z4054,Z529,Z529⟩,Z1554,Z2408,Z3470⟩,⟨⟨(R u7 Z714 7),Z4124,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2646 u113 113) u123 123),Z3691⟩,⟨(R Z938 u20 20),(R u37 Z1908 37),Z2841,Z3858⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3965,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1347,(R (R Z2275 u106 106) u124 124),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R Z569 u44 44),Z4071,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1577,(R (R Z2460 u44 44) u64 64),Z3550⟩,⟨⟨Z758,Z4143,Z758,Z758⟩,Z1773,Z2700,Z3733⟩,⟨Z1025,(R u101 Z1941 101),(R Z2881 u64 64),Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1974 7) 37),Z2890⟩,⟨⟨(R u7 Z343 7),(R Z3971 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1363 u59 59),(R u37 Z2287 37),Z3319⟩,⟨⟨Z581,(R Z4077 u126 126),Z581,Z581⟩,Z1583,Z2470,Z3579⟩,⟨⟨Z768,Z4149,Z768,Z768⟩,Z1813,(R u37 Z2716 37),Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3914,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1137 7),Z2034,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z401 1),(R (R Z4008 u86 86) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R Z1415 u20 20) u26 26),Z2342,Z3372⟩,⟨⟨Z631,Z4094,Z631,Z631⟩,Z1605,(R u57 Z2499 57),Z3616⟩,⟨Z788,Z1852,Z2770,Z3780⟩⟩,⟨⟨⟨Z267,Z3931,Z267,Z267⟩,(R u71 Z1175 71),Z2124,Z3178⟩,⟨⟨Z503,Z4042,Z503,Z503⟩,Z1508,Z2383,Z3432⟩,⟨⟨Z674,Z4113,Z674,Z674⟩,Z1641,Z2613,Z3661⟩,⟨Z809,(R u101 Z1890 101),Z2815,Z3826⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z3951 u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1227 84),(R (R Z2219 u105 105) u123 123),Z3247⟩,⟨⟨Z541,(R Z4059 u114 114),Z541,Z541⟩,Z1559,Z2420,Z3500⟩,⟨⟨(R u7 Z725 7),Z4131,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1723,(R u60 Z2652 60),Z3708⟩,⟨(R u84 Z952 84),(R u37 Z1914 37),Z2858,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3898,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1085,(R u101 (R u71 Z2000 71) 101),Z2906⟩,⟨⟨(R u71 Z362 71),Z3975,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1367 u59 59),Z2299,Z3324⟩,⟨⟨(R (R Z596 u74 74) u92 92),Z4082,(R (R Z596 u74 74) u92 92),(R (R Z596 u74 74) u92 92)⟩,Z1588,Z2476,Z3596⟩,⟨⟨Z772,(R Z4154 u114 114),Z772,Z772⟩,Z1819,(R u101 Z2742 101),Z3755⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3919,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1146 7),Z2054,(R u60 (R (R (R Z3076 u44 44) u58 58) u59 59) 60)⟩,⟨⟨Z444,(R Z4012 u86 86),Z444,Z444⟩,Z1469,Z2346,Z3385⟩,⟨⟨Z644,(R Z4100 u126 126),Z644,Z644⟩,Z1609,Z2547,Z3632⟩,⟨Z795,Z1866,Z2776,Z3787⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z3937,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,Z1191,(R (R Z2140 u44 44) u58 58),(R Z3183 u58 58)⟩,⟨⟨Z515,Z4046,Z515,Z515⟩,Z1515,Z2389,Z3443⟩,⟨⟨(R (R Z701 u74 74) u94 94),Z4117,(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,(R (R Z1654 u92 92) u94 94),(R Z2620 u59 59),Z3668⟩,⟨(R u1 Z828 1),(R u101 Z1896 101),Z2829,Z3830⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3955,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1251 57),Z2254,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z547,Z4064,Z547,Z547⟩,Z1564,Z2435,Z3506⟩,⟨⟨(R u71 Z739 71),(R Z4135 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1728,(R u60 Z2661 60),Z3715⟩,⟨(R u84 (R u82 Z999 82) 84),(R u101 Z1934 101),Z2863,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3906,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1098 u18 18),Z2025,Z2910⟩,⟨⟨(R u71 Z367 71),(R Z4000 u86 86),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2330,Z3331⟩,⟨⟨Z602,(R Z4086 u106 106),Z602,Z602⟩,Z1592,Z2483,Z3603⟩,⟨⟨Z776,(R Z4160 u126 126),Z776,Z776⟩,Z1830,Z2758,Z3759⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3923,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u71 Z1161 71),Z2059,(R u57 Z3111 57)⟩,⟨⟨Z458,Z4034,Z458,Z458⟩,Z1473,Z2351,Z3397⟩,⟨⟨Z652,Z4104,Z652,Z652⟩,Z1617,(R (R Z2565 u18 18) u58 58),Z3644⟩,⟨Z799,Z1870,(R (R (R Z2804 u86 86) u114 114) u126 126),Z3803⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3943,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1202,Z2185,Z3226⟩,⟨⟨Z523,Z4051,Z523,Z523⟩,(R Z1523 u26 26),Z2401,Z3458⟩,⟨⟨(R u7 Z707 7),(R Z4121 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1659,(R Z2643 u113 113),Z3677⟩,⟨Z928,(R u101 (R Z1904 u69 69) 101),Z2834,Z3837⟩⟩,⟨⟨⟨Z334,(R Z3961 u86 86),Z334,Z334⟩,Z1342,(R (R Z2270 u106 106) u124 124),Z3299⟩,⟨⟨Z557,Z4068,Z557,Z557⟩,Z1569,(R (R Z2456 u44 44) u64 64),Z3531⟩,⟨⟨(R u71 Z748 71),Z4140,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1735,(R u84 Z2683 84),Z3721⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u101 Z1938 101),Z2872,Z3877⟩⟩⟩,⟨⟨⟨⟨Z88,Z3910,Z88,Z88⟩,(R Z1102 u18 18),Z2029,(R u57 Z2925 57)⟩,⟨⟨Z386,(R Z4004 u86 86),Z386,Z386⟩,Z1400,Z2336,Z3339⟩,⟨⟨(R Z621 u5 5),Z4090,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1598,Z2487,Z3610⟩,⟨⟨Z780,(R Z4167 u126 126),Z780,Z780⟩,(R Z1839 u44 44),Z2765,Z3769⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z3927 u114 114),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u71 Z1169 71),(R u57 Z2074 57),(R u57 Z3118 57)⟩,⟨⟨Z496,Z4038,Z496,Z496⟩,(R (R Z1499 u89 89) u125 125),Z2370,Z3424⟩,⟨⟨Z664,(R Z4108 u114 114),Z664,Z664⟩,(R Z1629 u64 64),Z2597,Z3651⟩,⟨Z803,(R u37 Z1880 37),Z2808,Z3821⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3947,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1215 84),(R (R Z2195 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z531,Z4055,Z531,Z531⟩,Z1555,Z2411,Z3472⟩,⟨⟨(R u7 Z716 7),Z4125,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u37 (R u1 Z1678 1) 37),Z2647,Z3692⟩,⟨(R Z940 u20 20),(R u37 Z1909 37),Z2843,Z3859⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3966,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1349,(R u37 Z2278 37),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R Z570 u44 44),Z4072,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1579,(R (R Z2461 u44 44) u64 64),Z3572⟩,⟨⟨Z759,(R Z4145 u126 126),Z759,Z759⟩,Z1787,(R u37 Z2703 37),Z3735⟩,⟨Z1028,Z1958,Z2882,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3895,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R (R Z1072 u69 69) u81 81) u86 86),(R u101 (R u71 Z1988 71) 101),Z2893⟩,⟨⟨(R u7 Z344 7),Z3972,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1364 u59 59),(R u37 Z2290 37),Z3321⟩,⟨⟨Z590,Z4078,Z590,Z590⟩,Z1584,Z2471,Z3586⟩,⟨⟨Z769,(R Z4151 u126 126),Z769,Z769⟩,Z1814,Z2722,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3915,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1139 7),Z2035,(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64)⟩,⟨⟨(R u1 Z405 1),(R Z4009 u86 86),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1447,Z2343,Z3380⟩,⟨⟨Z632,Z4095,Z632,Z632⟩,Z1606,(R u57 Z2503 57),Z3618⟩,⟨Z790,Z1853,Z2771,Z3782⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3932,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1182,Z2126,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z509,Z4043,Z509,Z509⟩,Z1509,Z2385,Z3433⟩,⟨⟨Z675,(R Z4114 u106 106),Z675,Z675⟩,Z1642,(R Z2615 u59 59),Z3663⟩,⟨(R u1 Z823 1),(R u101 Z1891 101),Z2817,Z3827⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3952,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1228,(R (R Z2220 u105 105) u123 123),Z3257⟩,⟨⟨Z544,Z4060,Z544,Z544⟩,Z1560,Z2430,Z3501⟩,⟨⟨Z728,(R Z4132 u106 106),Z728,Z728⟩,Z1724,(R u60 Z2655 60),Z3710⟩,⟨Z961,Z1931,Z2859,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3901 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1091,Z2011,Z2907⟩,⟨⟨(R u71 Z363 71),Z3976,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1384,(R u101 Z2317 101),Z3326⟩,⟨⟨(R Z597 u92 92),Z4083,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1589,Z2477,Z3599⟩,⟨⟨Z773,(R (R Z4156 u114 114) u126 126),Z773,Z773⟩,Z1822,Z2753,Z3756⟩⟩,⟨⟨⟨Z141,Z3920,Z141,Z141⟩,(R u7 Z1148 7),Z2055,(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64)⟩,⟨⟨Z447,(R Z4013 u86 86),Z447,Z447⟩,Z1470,Z2347,Z3386⟩,⟨⟨(R Z647 u69 69),Z4101,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1611,Z2553,Z3633⟩,⟨Z796,Z1867,Z2777,Z3789⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3938,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,Z1196,(R (R Z2141 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z519,(R Z4048 u126 126),Z519,Z519⟩,Z1516,Z2392,Z3445⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z4118,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,(R (R Z1655 u92 92) u94 94),Z2639,Z3670⟩,⟨(R u1 Z830 1),(R u101 Z1898 101),Z2830,Z3831⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3956,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1253 57),Z2256,(R Z3262 u123 123)⟩,⟨⟨Z549,Z4065,Z549,Z549⟩,Z1565,Z2439,Z3519⟩,⟨⟨(R u71 Z742 71),(R Z4136 u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1729,(R u60 Z2664 60),Z3716⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u101 Z1935 101),Z2866,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3907,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1099 u18 18),Z2026,Z2911⟩,⟨⟨(R u71 Z368 71),(R Z4001 u86 86),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2332,Z3333⟩,⟨⟨Z605,Z4087,Z605,Z605⟩,Z1594,Z2484,Z3604⟩,⟨⟨Z777,Z4161,Z777,Z777⟩,Z1831,Z2760,Z3760⟩⟩,⟨⟨⟨Z185,Z3924,Z185,Z185⟩,(R u71 Z1163 71),Z2060,(R u57 Z3112 57)⟩,⟨⟨(R Z461 u26 26),Z4035,(R Z461 u26 26),(R Z461 u26 26)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2353,Z3413⟩,⟨⟨Z655,(R Z4105 u106 106),Z655,Z655⟩,Z1618,(R (R Z2566 u18 18) u58 58),Z3645⟩,⟨Z800,(R u37 Z1873 37),(R (R (R Z2805 u86 86) u114 114) u126 126),Z3810⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3944,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1205 u20 20),(R (R Z2191 u44 44) u59 59),Z3231⟩,⟨⟨Z525,Z4052,Z525,Z525⟩,(R Z1525 u26 26),Z2404,Z3467⟩,⟨⟨(R u7 Z710 7),Z4122,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2644 u113 113) u123 123),Z3689⟩,⟨Z932,(R u37 Z1906 37),Z2837,Z3840⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3963,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1344,(R (R Z2272 u106 106) u124 124),Z3300⟩,⟨⟨Z558,Z4069,Z558,Z558⟩,Z1571,(R Z2457 u44 44),Z3534⟩,⟨⟨(R u71 Z749 71),(R Z4141 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R Z1763 u66 66) u106 106) u114 114),(R u84 Z2692 84),Z3722⟩,⟨(R (R u84 Z1021 84) u92 92),(R u101 Z1939 101),Z2875,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3911,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1129,Z2030,(R u57 Z2926 57)⟩,⟨⟨Z387,(R Z4005 u86 86),Z387,Z387⟩,(R u60 Z1401 60),Z2339,Z3351⟩,⟨⟨(R Z625 u5 5),(R Z4091 u114 114),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1600,(R u57 Z2490 57),Z3613⟩,⟨Z782,(R Z1842 u44 44),Z2766,Z3775⟩⟩,⟨⟨⟨Z247,(R Z3928 u114 114),Z247,Z247⟩,(R u71 Z1171 71),(R u57 Z2076 57),(R u57 Z3123 57)⟩,⟨⟨Z497,Z4039,Z497,Z497⟩,Z1502,(R (R Z2376 u106 106) u126 126),Z3425⟩,⟨⟨Z668,Z4109,Z668,Z668⟩,(R Z1630 u64 64),Z2600,Z3652⟩,⟨Z804,(R u37 Z1885 37),Z2810,Z3823⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3948,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1217,Z2205,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z535,(R Z4056 u106 106),Z535,Z535⟩,Z1556,Z2414,Z3477⟩,⟨⟨(R u7 Z720 7),(R Z4128 u126 126),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u101 (R u65 Z1692 65) 101),Z2648,Z3696⟩,⟨(R Z942 u20 20),(R u37 Z1910 37),Z2850,Z3860⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3967,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1352,(R u37 Z2281 37),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨(R Z571 u44 44),(R Z4073 u114 114),(R Z571 u44 44),(R Z571 u44 44)⟩,Z1580,Z2462,Z3574⟩,⟨⟨Z761,Z4146,Z761,Z761⟩,Z1788,(R u37 Z2706 37),Z3737⟩,⟨Z1030,(R u37 (R u7 Z1962 7) 37),(R Z2883 u64 64),Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3896,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1078,(R u101 (R u71 Z1997 71) 101),Z2896⟩,⟨⟨Z360,Z3973,Z360,Z360⟩,(R Z1365 u59 59),(R u37 Z2291 37),Z3322⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z4079,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,Z1585,Z2472,Z3589⟩,⟨⟨Z770,Z4152,Z770,Z770⟩,Z1817,(R u101 Z2729 101),Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3916,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1143 7),Z2048,(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4010 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1448,Z2344,Z3382⟩,⟨⟨Z635,Z4096,Z635,Z635⟩,Z1607,Z2511,Z3619⟩,⟨Z791,Z1861,Z2772,Z3783⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3935 u126 126),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1184,Z2135,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z512,(R Z4044 u114 114),Z512,Z512⟩,Z1510,Z2386,Z3437⟩,⟨⟨Z678,(R Z4115 u106 106),Z678,Z678⟩,Z1652,(R Z2616 u59 59),Z3665⟩,⟨(R u1 Z825 1),(R u101 Z1892 101),Z2821,Z3828⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3953,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1248 57),(R Z2221 u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z545,Z4061,Z545,Z545⟩,Z1562,Z2432,Z3503⟩,⟨⟨(R u71 Z733 71),(R Z4133 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1726,(R u60 Z2658 60),Z3712⟩,⟨(R Z969 u81 81),(R u101 Z1932 101),Z2860,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3902 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1092,Z2022,Z2908⟩,⟨⟨(R u71 Z364 71),(R Z3978 u126 126),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1388 u89 89) u92 92),(R (R Z2325 u105 105) u125 125),Z3327⟩,⟨⟨(R (R Z598 u74 74) u92 92),Z4084,(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,Z1590,Z2480,Z3601⟩,⟨⟨Z774,(R Z4157 u114 114),Z774,Z774⟩,Z1824,Z2754,Z3757⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3921 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u7 Z1149 7),Z2056,(R u57 Z3106 57)⟩,⟨⟨Z453,(R (R Z4015 u86 86) u126 126),Z453,Z453⟩,Z1471,Z2348,Z3388⟩,⟨⟨(R Z649 u69 69),Z4102,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1612,(R Z2562 u58 58),Z3635⟩,⟨Z797,Z1868,Z2778,Z3791⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3939,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1197,(R (R Z2143 u44 44) u58 58),Z3211⟩,⟨⟨Z520,Z4049,Z520,Z520⟩,Z1520,Z2394,Z3446⟩,⟨⟨(R (R Z704 u74 74) u94 94),Z4119,(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,(R Z1657 u92 92),(R (R Z2641 u113 113) u123 123),Z3674⟩,⟨(R Z833 u18 18),(R u101 Z1899 101),Z2832,Z3833⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z3958 u126 126),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1254 57),Z2258,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z551,Z4066,Z551,Z551⟩,Z1566,Z2444,Z3525⟩,⟨⟨(R u71 Z745 71),(R (R Z4138 u106 106) u126 126),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1732,Z2679,Z3718⟩,⟨(R u84 Z1002 84),(R u101 Z1936 101),Z2869,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3908,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1100,Z2027,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z369 71),(R Z4002 u86 86),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1392 u92 92) u123 123),Z2333,Z3335⟩,⟨⟨Z609,Z4088,Z609,Z609⟩,Z1595,Z2485,Z3608⟩,⟨⟨Z778,(R Z4163 u126 126),Z778,Z778⟩,Z1834,Z2762,Z3762⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3925,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1165 71),(R u57 Z2067 57),(R u57 Z3116 57)⟩,⟨⟨(R Z464 u26 26),Z4036,(R Z464 u26 26),(R Z464 u26 26)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2354,Z3415⟩,⟨⟨Z657,Z4106,Z657,Z657⟩,Z1627,(R (R Z2567 u18 18) u58 58),Z3647⟩,⟨Z801,(R u37 Z1876 37),Z2806,Z3816⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3945,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1207 u20 20),(R (R Z2193 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z526,Z4053,Z526,Z526⟩,Z1553,Z2406,Z3469⟩,⟨⟨(R u7 Z713 7),Z4123,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2645 u123 123),Z3690⟩,⟨Z935,(R u37 Z1907 37),Z2839,Z3854⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3964,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1346,(R (R Z2273 u106 106) u124 124),Z3310⟩,⟨⟨(R Z568 u44 44),(R Z4070 u106 106),(R Z568 u44 44),(R Z568 u44 44)⟩,Z1572,(R (R Z2458 u44 44) u64 64),Z3545⟩,⟨⟨(R u71 Z751 71),Z4142,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1765,(R (R Z2694 u114 114) u124 124),Z3724⟩,⟨Z1023,(R u101 Z1940 101),(R Z2880 u64 64),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3912,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1132 7),Z2031,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z389 1),(R Z4006 u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u60 Z1404 60),Z2340,Z3352⟩,⟨⟨Z626,(R Z4092 u114 114),Z626,Z626⟩,Z1603,(R u57 Z2493 57),Z3614⟩,⟨Z785,(R Z1843 u44 44),Z2767,Z3776⟩⟩,⟨⟨⟨Z261,Z3929,Z261,Z261⟩,(R u71 Z1172 71),Z2086,(R u57 Z3124 57)⟩,⟨⟨Z499,Z4040,Z499,Z499⟩,Z1503,(R (R Z2380 u106 106) u126 126),Z3427⟩,⟨⟨Z671,Z4110,Z671,Z671⟩,(R Z1631 u64 64),Z2606,Z3656⟩,⟨Z806,(R u37 (R Z1888 u5 5) 37),Z2811,Z3824⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3949,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u84 Z1225 84),(R (R Z2217 u105 105) u123 123),(R Z3237 u59 59)⟩,⟨⟨Z538,Z4057,Z538,Z538⟩,Z1557,Z2415,Z3479⟩,⟨⟨(R u7 Z722 7),(R Z4129 u126 126),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u101 (R u65 Z1698 65) 101),(R u60 Z2649 60),Z3699⟩,⟨(R u84 Z948 84),(R u37 Z1911 37),Z2855,Z3861⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3968,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1353,(R u37 Z2284 37),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R Z572 u44 44),Z4074,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1581,Z2463,Z3575⟩,⟨⟨Z764,(R Z4147 u114 114),Z764,Z764⟩,Z1791,(R u37 Z2710 37),Z3742⟩,⟨Z1032,(R u37 (R u7 Z1971 7) 37),(R Z2884 u64 64),Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
