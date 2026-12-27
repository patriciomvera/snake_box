import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2482640 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 123159664394326) (lf 1204357) (lf 1204357)) (lf 102816082649251) (lf 14832804051) (lf 14020088513050138345532)) (node (lf 10537345171) (lf 12550856883) (lf 9298154428528259072156) (lf 3375413)) (node (lf 121506572230797) (lf 35738221977645) (lf 127008828350631) (lf 3539325)) (node (lf 99517145063587) (lf 117111747322053) (lf 140203773452463) (lf 139649520484396))) (node (node (lf 1188989885655154697) (lf 792728653582860428) (lf 5839167513) (lf 141304358887647)) (node (lf 810733705035399300) (lf 11437512784544503578646) (lf 1843297) (lf 3375425)) (node (lf 14966579355) (lf 35738356211759) (lf 7047274537) (lf 116558433779736)) (node (lf 8412526040113757855906) (lf 1477237857751474184) (lf 1007667) (lf 109963377180726))) (node (node (lf 95118293082253) (lf 12819226791) (lf 14832853203) (lf 141304291655872)) (node (lf 963857191877664914) (lf 101717107974297) (lf 1153045214564941984) (lf 3391845)) (node (lf 123705863954589) (lf 140200686117047) (lf 128108541313192) (lf 117658213859356)) (node (lf 100617059360931) (lf 1925339) (lf 974935) (lf 138550948364346))) (node (node (lf 5436219409) (lf 106114751783081) (lf 121510733455517) (lf 3326223)) (node (lf 120407194837147) (lf 855786745484361882) (lf 125909316706469) (lf 3252619)) (node (lf 11476967587) (lf 1441187619047702576) (lf 130307900350637) (lf 125355600674856)) (node (lf 128105521160357) (lf 114912724066449) (lf 8389615675) (lf 1884262)))) (node (node (node (node (lf 1122437) (lf 139652339056726) (lf 1122437) (lf 1122437)) (lf 1053937981860438178) (lf 1761367) (lf 140754468946156)) (node (lf 14295474323) (lf 12550824083) (lf 1576312652513853470) (lf 3506485)) (node (lf 2214846491) (lf 68723839311917) (lf 8781695141208057757862) (lf 3441023)) (node (lf 125906229436579) (lf 117111478853765) (lf 139654017630382) (lf 1474612))) (node (node (lf 110511187370117) (lf 1062946280693858444) (lf 712777) (lf 9445881521099734106334)) (node (lf 1237015) (lf 101717107859607) (lf 6510321745) (lf 3522881)) (node (lf 8191210140627843104918) (lf 69823350956063) (lf 7047258153) (lf 126454038577176)) (node (lf 56628003282983) (lf 114912455614601) (lf 2023635) (lf 125356540198966))) (node (node (lf 918828891648401540) (lf 1450033) (lf 14967070875) (lf 3449251)) (node (lf 10805780631) (lf 106115288703145) (lf 15504023779) (lf 3359079)) (node (lf 88521223381137) (lf 105015911309471) (lf 15906726059) (lf 138548935098396)) (node (lf 1035923583082487970) (lf 15906513101) (lf 8523800631) (lf 116561118134336))) (node (node (lf 14026940553) (lf 106114751733905) (lf 123709890928797) (lf 3277089)) (node (lf 102815008776339) (lf 1126002723126591642) (lf 1044961022799544484) (lf 3449251)) (node (lf 12013854883) (lf 106115691389105) (lf 130307497500845) (lf 98967589650476)) (node (lf 8560081976655523119240) (lf 114912656949392) (lf 16980599019) (lf 117661166649416)))) (node (node (node (node (lf 11074117765) (lf 139653010145376) (lf 11074117765) (lf 11074117765)) (lf 59927477723173) (lf 1108007568553951430) (lf 2089087)) (node (lf 14295474329) (lf 169328817643570) (lf 140202833862871) (lf 3424567)) (node (lf 6375596055) (lf 68723570810909) (lf 1908841) (lf 92369177608216)) (node (lf 99517145063557) (lf 954875284611965060) (lf 7315726385) (lf 123157382692916))) (node (node (lf 110512261177481) (lf 7449600047) (lf 6510256153) (lf 9445881518900173848766)) (node (lf 100615582834835) (lf 7010591510958326464662) (lf 141302345490653) (lf 3391829)) (node (lf 35736342732825) (lf 69823216705567) (lf 7047028777) (lf 94568469331996)) (node (lf 1324114368627277863) (lf 1044949476249747652) (lf 2056371) (lf 105565599039546))) (node (node (lf 1433745) (lf 35737416605737) (lf 1810525) (lf 3383707)) (node (lf 101715631349911) (lf 833265998702641304) (lf 15504007331) (lf 3285391)) (node (lf 123705863938193) (lf 140200551833775) (lf 9224444023324234498218) (lf 100066832859176)) (node (lf 26940786663461) (lf 15906611405) (lf 17114783959) (lf 126456722931776))) (node (node (lf 7674638256168252833928) (lf 1466419) (lf 139103053717709) (lf 3227943)) (node (lf 981871590655615122) (lf 35738222026781) (lf 1612353545167503463) (lf 3187075)) (node (lf 1351717) (lf 141300197695665) (lf 1135037413930401964) (lf 1409068)) (node (lf 1400875) (lf 14295916691) (lf 17114816731) (lf 138551887888456)))) (node (node (node (node (lf 13221798021) (lf 138553901154406) (lf 13221798021) (lf 13221798021)) (lf 95119232770189) (lf 1108007568553853078) (lf 14093884496544902529086)) (node (lf 12147990661) (lf 101167217918116) (lf 140202699612319) (lf 3391803)) (node (lf 12819112095) (lf 35738356244535) (lf 860263) (lf 102264782405656)) (node (lf 125906229502117) (lf 127008023060679) (lf 1657385142991847472) (lf 139650057355316))) (node (node (lf 900812294115631236) (lf 16040468655) (lf 794697) (lf 141304358772929)) (node (lf 118209782161559) (lf 9076653869361651826838) (lf 123709890896033) (lf 3318163)) (node (lf 53330676293649) (lf 106115691405471) (lf 128108608430249) (lf 105563585773596)) (node (lf 127004935774371) (lf 1044949476249747592) (lf 1126035161941164210) (lf 117660227125306))) (node (node (lf 2214731785) (lf 4362477609) (lf 123709890978005) (lf 3211535)) (node (lf 828750302635278472) (lf 94905178124558541550665770) (lf 1603340847951945764) (lf 3457393)) (node (lf 123708011454617) (lf 9371810785588483047582) (lf 8389500973) (lf 109962437656616)) (node (lf 92919941079177) (lf 1712209) (lf 16577650871) (lf 1736788))) (node (node (lf 10403111059) (lf 12282405043) (lf 9298167940976811344076) (lf 3457321)) (node (lf 51131384602653) (lf 68723570860085) (lf 131407277777095) (lf 3391869)) (node (lf 55528894341157) (lf 1153027620231119008) (lf 8523735087) (lf 123156845821996)) (node (lf 129204361732267) (lf 981902380739747986) (lf 2072701) (lf 125358553464916))))) (node (node (node (node (node (lf 1335429) (lf 125358687682646) (lf 1335429) (lf 1335429)) (lf 129205167055019) (lf 14295916741) (lf 1711436585126035516)) (node (lf 12147957907) (lf 12282388643) (lf 9298167940976408625308) (lf 3391797)) (node (lf 14832345229) (lf 35738221977629) (lf 131407143297191) (lf 3359103)) (node (lf 125905424130211) (lf 125907840344261) (lf 139654017663206) (lf 100067638165556))) (node (node (lf 92918464454789) (lf 1062946280693907620) (lf 6510272585) (lf 141304358887615)) (node (lf 954848893111255172) (lf 11437512780695877238806) (lf 6510338141) (lf 3408193)) (node (lf 12819095703) (lf 35738356211743) (lf 860261) (lf 117657945423896)) (node (lf 8412526040113757855876) (lf 114912455614661) (lf 203417839386674) (lf 116560447045686))) (node (node (lf 95118293049477) (lf 16040452263) (lf 16846135515) (lf 141304157438144)) (node (lf 963870386419851410) (lf 106115288719529) (lf 9445746397716005126304) (lf 3424613)) (node (lf 106113677910169) (lf 140200686117039) (lf 128108407095464) (lf 123155772080156)) (node (lf 127005875298467) (lf 15705260236) (lf 974903) (lf 139650460008506))) (node (node (lf 11879456909) (lf 106114751766697) (lf 139103053766813) (lf 3293463)) (node (lf 102814874558611) (lf 1126004372998078634) (lf 130307766132933) (lf 3375481)) (node (lf 12013838499) (lf 1441187619047702560) (lf 139104127639725) (lf 126455112319016)) (node (lf 128104447385737) (lf 123709085556881) (lf 8523833403) (lf 2064508)))) (node (node (node (node (lf 11074084997) (lf 125359358771296) (lf 11074084997) (lf 11074084997)) (lf 1053944579064430763) (lf 1540295950055694358) (lf 140754468946140)) (node (lf 14295670931) (lf 6863008549520194945170) (lf 123710025195735) (lf 3522869)) (node (lf 2214846487) (lf 68723839311901) (lf 9076843046387410583718) (lf 3473791)) (node (lf 99517413531813) (lf 125907571875973) (lf 7449976937) (lf 109963242962996))) (node (node (lf 110512261111941) (lf 3154468903) (lf 712729) (lf 9445881521099734106302)) (node (lf 47832447000599) (lf 105015642841255) (lf 6510321697) (lf 3547567)) (node (lf 1318945) (lf 34638576148527) (lf 57731139051561) (lf 138548666662936)) (node (lf 56628540153895) (lf 128106595147913) (lf 2023603) (lf 126456051843126))) (node (node (lf 918828892453707908) (lf 3288719405) (lf 14698569883) (lf 3482023)) (node (lf 10268893321) (lf 106115288703129) (lf 15772459235) (lf 3424615)) (node (lf 106113677893785) (lf 140200551866551) (lf 16040943843) (lf 139648446742556)) (node (lf 1035927981531660455) (lf 14832738501) (lf 7986798647) (lf 117660629778496))) (node (node (lf 11879587985) (lf 797232803100295312) (lf 139103322218701) (lf 3195173)) (node (lf 120409073901723) (lf 9224227823600260169882) (lf 1062975421309026468) (lf 3473785)) (node (lf 15235080355) (lf 106115691389089) (lf 139104127393965) (lf 100067101294636)) (node (lf 8560118005452542083208) (lf 123159329734800) (lf 16980599003) (lf 123158724870216)))) (node (node (node (node (lf 13221601413) (lf 126459138850916) (lf 13221601413) (lf 13221601413)) (lf 90671650296583557193433100) (lf 999917328870719638) (lf 69827243663455)) (node (lf 12147957893) (lf 169328347856932) (lf 123710025162911) (lf 3473719)) (node (lf 6375858207) (lf 68723570745373) (lf 7047274597) (lf 94568200896536)) (node (lf 125906229469349) (lf 1026932878649892996) (lf 1657385143260479568) (lf 125356405981236))) (node (node (lf 110512261243017) (lf 11879702699) (lf 696393) (lf 9408965512754617893054)) (node (lf 118207768879251) (lf 9076653869361651925158) (lf 123710025212065) (lf 3424597)) (node (lf 35736342732817) (lf 96114251522628260181950494) (lf 7047028777) (lf 98966515908636)) (node (lf 1324114369164197927) (lf 936859236700815496) (lf 1859795) (lf 1523770))) (node (node (lf 1433759) (lf 3288703017) (lf 68725987057749) (lf 3227913)) (node (lf 101715094462601) (lf 864792845495894168) (lf 15772442787) (lf 3375473)) (node (lf 123708011454621) (lf 140200551833759) (lf 1941613) (lf 102265856147496)) (node (lf 10920940892388331929636) (lf 14832738445) (lf 17114783927) (lf 138551351017536))) (node (node (lf 1237139) (lf 3691421747) (lf 121510330736797) (lf 3309863)) (node (lf 981886983818403986) (lf 68723839311931) (lf 13208400242012188368934) (lf 3195259)) (node (lf 29140078370853) (lf 141300197630113) (lf 1957999) (lf 109962706092076)) (node (lf 163831125229611) (lf 14698602707) (lf 17114816699) (lf 139651399532616)))) (node (node (node (node (lf 1122313) (lf 139653412798566) (lf 1122313) (lf 1122313)) (lf 130303739125901) (lf 9076798001593970114710) (lf 14093884496544902398014)) (node (lf 14295474309) (lf 1499191) (lf 1008928926708973726) (lf 3277117)) (node (lf 14966595743) (lf 35738356244527) (lf 7047274569) (lf 105563317338136)) (node (lf 125905692565637) (lf 14362935495) (lf 1657384043480219696) (lf 102266795671606))) (node (node (lf 1155085) (lf 11745452199) (lf 794649) (lf 141304224555201)) (node (lf 118209782145171) (lf 9076653868811560468630) (lf 141302345474209) (lf 3342687)) (node (lf 87046200935750735069642768) (lf 140200686117051) (lf 128108474212521) (lf 1277980)) (node (lf 100617059377319) (lf 1044949476249731208) (lf 2023543) (lf 123157785346106))) (node (node (lf 5435957257) (lf 4362477585) (lf 139103322218715) (lf 3244303)) (node (lf 1269787) (lf 94905178124558541550665754) (lf 1603340847951945764) (lf 3482023)) (node (lf 123708011454609) (lf 9371806279240076607646) (lf 68726792429613) (lf 116559507521576)) (node (lf 128104447402149) (lf 6510223433) (lf 25233899624) (lf 1753174))) (node (node (lf 12013723795) (lf 12550840499) (lf 8265136760400524181660) (lf 3522857)) (node (lf 10478164998020239958028) (lf 33539064438813) (lf 131407277777063) (lf 3416479)) (node (lf 1315106069726691365) (lf 1153027620231053472) (lf 69826438291503) (lf 125355869110316)) (node (lf 102815948431523) (lf 1744981) (lf 1711436586065690716) (lf 126458065109076))))) (node (node (node (node (node (lf 1335443) (lf 126458199326806) (lf 1335443) (lf 1335443)) (lf 129205167022243) (lf 14832804037) (lf 141304224653533)) (node (lf 14295441555) (lf 12282388627) (lf 1826911) (lf 3424565)) (node (lf 990879889489084556) (lf 68723839311925) (lf 9076870068535266394310) (lf 3383707)) (node (lf 99517413499043) (lf 112713432342661) (lf 131407344877742) (lf 102266661453876))) (node (node (lf 110510650499205) (lf 1062946280693907596) (lf 794711) (lf 141304358756543)) (node (lf 954862087250788484) (lf 11437512784544503480342) (lf 6510338081) (lf 3440961)) (node (lf 14966579351) (lf 69823350956087) (lf 7047258185) (lf 123155503644696)) (node (lf 1368103) (lf 128106595147973) (lf 2056439) (lf 117659958689846))) (node (node (lf 112711552966797) (lf 16040583343) (lf 14832853147) (lf 3318163)) (node (lf 1253401) (lf 106115288719513) (lf 1153045214564843680) (lf 3457381)) (node (lf 123705863954585) (lf 140200686117023) (lf 16040960235) (lf 125354795368476)) (node (lf 127005875364007) (lf 14027432133) (lf 8523800679) (lf 1572928))) (node (node (lf 10805715081) (lf 97318390276241) (lf 123709890928845) (lf 3490077)) (node (lf 120407060603027) (lf 1126004372998078618) (lf 1062977070778040516) (lf 3408249)) (node (lf 15235063971) (lf 1441187619047604256) (lf 139104127590605) (lf 138549740404776)) (node (lf 6789194545579406164104) (lf 123709085524113) (lf 1702429936701104186) (lf 2080894)))) (node (node (node (node (lf 13221568645) (lf 126458870415456) (lf 13221568645) (lf 13221568645)) (lf 1053944579064422562) (lf 122609976631495) (lf 139105000063196)) (node (lf 10537345157) (lf 1482805) (lf 140202833862875) (lf 3359031)) (node (lf 4228128799) (lf 33538661785629) (lf 9076870068535266164902) (lf 3539327)) (node (lf 95119098552453) (lf 125908377247941) (lf 7449976881) (lf 116560312827956))) (node (node (lf 92919001391241) (lf 4228243495) (lf 6510256201) (lf 9445881521099733975230)) (node (lf 1252030385236410391) (lf 100617327796375) (lf 53332555735073) (lf 3490121)) (node (lf 35736342749213) (lf 69823216705591) (lf 860233) (lf 139648178307096)) (node (lf 56628540203047) (lf 128107132035269) (lf 2056419) (lf 138550679928886))) (node (node (lf 148437157003280) (lf 35737416622121) (lf 16846119067) (lf 3514795)) (node (lf 12416393367) (lf 101716973658265) (lf 15369789603) (lf 3457383)) (node (lf 123705863938201) (lf 140200551866543) (lf 16846282987) (lf 94569274638376)) (node (lf 1035927981531652258) (lf 15906480325) (lf 7986667575) (lf 123158187999296))) (node (node (lf 14027071633) (lf 864788446912544912) (lf 123709890863261) (lf 3309861)) (node (lf 120409073868947) (lf 35738222026805) (lf 1062977070777794724) (lf 3506553)) (node (lf 12013887651) (lf 141300197744825) (lf 1135037413930598604) (lf 102266124582956)) (node (lf 8560118009301034123400) (lf 14430150867) (lf 16980598971) (lf 125357748158536)))) (node (node (node (node (lf 1351813) (lf 138553766936676) (lf 1351813) (lf 1351813)) (lf 97318390292645) (lf 1108007568553951382) (lf 69826438225983)) (node (lf 14295441541) (lf 1387141674136125476) (lf 140202833862815) (lf 3522871)) (node (lf 10805829787) (lf 95509714816837451367415836) (lf 7047274597) (lf 98966247473176)) (node (lf 125905424130181) (lf 1026937276696404100) (lf 1657385143260479536) (lf 126455917625396))) (node (node (lf 756688309946753156) (lf 11879702695) (lf 5704851481) (lf 141304359002337)) (node (lf 100615985504407) (lf 9076653869361651925142) (lf 141302345490641) (lf 3490133)) (node (lf 53330676293661) (lf 106115691405495) (lf 128108608659657) (lf 100066027552796)) (node (lf 96218610196643) (lf 8560226109437932765320) (lf 1859763) (lf 109963645616186))) (node (node (lf 11678236816) (lf 4362477613) (lf 68725987057693) (lf 3178765)) (node (lf 12416458905) (lf 864792845361676440) (lf 1876069) (lf 3408241)) (node (lf 106113677861009) (lf 7084410014100092207262) (lf 8389501029) (lf 105564391079976)) (node (lf 10920940892388331929608) (lf 15906480269) (lf 16577781975) (lf 139650862661696))) (node (node (lf 1269907) (lf 3959857203) (lf 139103053717661) (lf 3375401)) (node (lf 981886983952621714) (lf 33539064504365) (lf 1612353544764842022) (lf 3219847)) (node (lf 55528357437477) (lf 869299194036617376) (lf 8523735143) (lf 116559775957036)) (node (lf 96218878664867) (lf 14430134419) (lf 16846250171) (lf 117661971955796)))) (node (node (node (node (lf 22541666230281) (lf 139654889193596) (lf 22541666230281) (lf 22541666230281)) (lf 130304007577765) (lf 6510272597) (lf 14093884496544365527102)) (node (lf 14295670941) (lf 11437260579116744491030) (lf 1144037465621479582) (lf 3277119)) (node (lf 10671579287) (lf 35738356244511) (lf 7047274537) (lf 1245208)) (node (lf 125906229436549) (lf 15436677319) (lf 1007735) (lf 105565330604086))) (node (node (lf 147336437301261) (lf 12819226795) (lf 598041) (lf 141304291885280)) (node (lf 118209782210711) (lf 106115288719541) (lf 1153045214564942032) (lf 3514795)) (node (lf 87046201075363972919787536) (lf 106115691372719) (lf 128108541542600) (lf 109961632350236)) (node (lf 127005338443943) (lf 1794253) (lf 1040503) (lf 125356808634426))) (node (node (lf 3288604689) (lf 97318524526761) (lf 123709890977949) (lf 3260687)) (node (lf 87421711769747) (lf 105015911211163) (lf 195720049893412) (lf 3359091)) (node (lf 8265006124671624773776) (lf 1581121) (lf 1639378441399468076) (lf 117659019165736)) (node (lf 101716705222823) (lf 1513262256791027728) (lf 2056315) (lf 1835104))) (node (node (lf 12013756563) (lf 12148170915) (lf 9298167940976811344028) (lf 3195179)) (node (lf 10805813403) (lf 68723570860077) (lf 128108608413863) (lf 3441021)) (node (lf 1315106070263595045) (lf 9445602264933327044768) (lf 140203773485287) (lf 126455380754476)) (node (lf 129204227498147) (lf 22817767509) (lf 1711436586065690684) (lf 138552693194836))))) (node (node (node (node (node (lf 10872832132) (lf 138552827412566) (lf 10872832132) (lf 10872832132)) (lf 837765199746654370) (lf 120960574963908) (lf 1153060609606910172)) (node (lf 12147990675) (lf 12550824099) (lf 69825498701911) (lf 3473717)) (node (lf 1302559) (lf 35738221912093) (lf 9076870068535266394278) (lf 3408255)) (node (lf 125905692565667) (lf 125908377215173) (lf 139654017663150) (lf 105565196386356))) (node (node (lf 92919001325701) (lf 1062944631225090188) (lf 6510272537) (lf 140204578693311)) (node (lf 954862087519223940) (lf 105015777091735) (lf 53332689952801) (lf 3473729)) (node (lf 14966841503) (lf 69823350956079) (lf 7047258153) (lf 125354526933016)) (node (lf 30239724216359) (lf 128107132035271) (lf 2023651) (lf 123157516910646))) (node (node (lf 918820095555379332) (lf 8781505959783715651750) (lf 14967070931) (lf 3416479)) (node (lf 18143619768329) (lf 101717107875993) (lf 1153045214430625952) (lf 3539301)) (node (lf 123708011454623) (lf 105015911309487) (lf 15906726115) (lf 126454307012636)) (node (lf 819750800968704162) (lf 14832771277) (lf 8523800663) (lf 109964048269376))) (node (node (lf 11879456905) (lf 106114751766673) (lf 139103322218709) (lf 3178785)) (node (lf 120409073885339) (lf 1126004372998013082) (lf 1062977070778040484) (lf 3424633)) (node (lf 11476983971) (lf 1441187618913386528) (lf 139104127590573) (lf 139649252048936)) (node (lf 8560118009301034123428) (lf 123159329734856) (lf 17114833147) (lf 116561655005256)))) (node (node (node (node (lf 1155205) (lf 138553498501216) (lf 1155205) (lf 1155205)) (lf 1417261) (lf 122609976533143) (lf 140754468831452)) (node (lf 12147990681) (lf 1387141674136125476) (lf 123710025195679) (lf 3408183)) (node (lf 6375612447) (lf 68723570810925) (lf 9076870067985174806694) (lf 85772107743256)) (node (lf 125905692598437) (lf 125908377182341) (lf 7449944113) (lf 117659824472116))) (node (node (lf 110511187435657) (lf 7449468967) (lf 794709) (lf 9445881521099197104318)) (node (lf 1252047977422454807) (lf 105015642742935) (lf 123710025212113) (lf 3178833)) (node (lf 53330676293663) (lf 69823216705583) (lf 860201) (lf 92369446043676)) (node (lf 1324087980348211239) (lf 128107132035209) (lf 2056403) (lf 139650191573046))) (node (node (lf 1302673) (lf 4362477615) (lf 9224371956933029675162) (lf 3547567)) (node (lf 88520954929289) (lf 106115288604825) (lf 15772475619) (lf 3195245)) (node (lf 106113677893777) (lf 140200551866527) (lf 16040943787) (lf 98967321215016)) (node (lf 1384489) (lf 13758931085) (lf 17114783975) (lf 125357211287616))) (node (node (lf 14027202705) (lf 864788446912512144) (lf 139103322218653) (lf 3211559)) (node (lf 837756402579759250) (lf 35738222026797) (lf 1892455) (lf 3539321)) (node (lf 8338730055520019054755) (lf 141300197744817) (lf 1067481769849749676) (lf 105564659515436)) (node (lf 8560118009301034107016) (lf 14698586323) (lf 17114816747) (lf 126457259802696)))) (node (node (node (node (lf 1613957) (lf 139653278580836) (lf 1613957) (lf 1613957)) (lf 97318390292621) (lf 1108003719927611542) (lf 14093884496544902529118)) (node (lf 14295670937) (lf 169328817643556) (lf 140202699612375) (lf 3359035)) (node (lf 10805829783) (lf 1564735) (lf 57731273498665) (lf 100065759117336)) (node (lf 99517413499013) (lf 1026937276964839556) (lf 1657385143260282928) (lf 138550545711156))) (node (node (lf 900803498022609028) (lf 12819243183) (lf 696345) (lf 141304359002305)) (node (lf 118208171548823) (lf 9076626847213796245654) (lf 141302345474257) (lf 3359063)) (node (lf 53330676293657) (lf 106115691405487) (lf 128108608659625) (lf 102265050841116)) (node (lf 100616656707747) (lf 1044945627757707400) (lf 1728691) (lf 116560715481146))) (node (node (lf 1187857) (lf 35737416572945) (lf 68725718556701) (lf 3162383)) (node (lf 12416393353) (lf 1531963) (lf 195720318353509) (lf 3441009)) (node (lf 123705863905425) (lf 9371810785588751483038) (lf 7315693613) (lf 1376296)) (node (lf 10920940892388331913224) (lf 8707854109071898083468) (lf 16577781943) (lf 1638472))) (node (node (lf 1728659) (lf 3959873587) (lf 139103053652125) (lf 3408169)) (node (lf 1286173) (lf 33539064504349) (lf 13208400242012188368934) (lf 3375485)) (node (lf 55528894308389) (lf 1153027620231119024) (lf 7449927727) (lf 117659287601196)) (node (lf 102816082665643) (lf 14698569875) (lf 16846119099) (lf 123159530176596)))) (node (node (node (lf 40134926082057) (lf 130303739076749) (lf 712789) (lf 14093884494345342271550)) (node (lf 14295670917) (lf 11437512784544503578662) (lf 1144036915530088606) (lf 3350935)) (node (lf 12819095707) (lf 69823350956091) (lf 7047274569) (lf 109961363914776)) (node (lf 6641602578041397330052) (lf 15436792007) (lf 974899) (lf 1490998))) (node (node (lf 95117487743109) (lf 16040452267) (lf 14967087323) (lf 141304291885248)) (node (lf 819742003801809042) (lf 101717107974313) (lf 1013431976714698912) (lf 3375461)) (node (lf 106113677910173) (lf 106115691372703) (lf 128108541542568) (lf 116558702215196)) (node (lf 127005875314855) (lf 1925325) (lf 974951) (lf 126456320278586))) (node (node (lf 5436088337) (lf 106114751783085) (lf 139103053766869) (lf 3293455)) (node (lf 102815008792731) (lf 138001528610971) (lf 1603340847951945764) (lf 3424627)) (node (lf 11208532131) (lf 35738356260913) (lf 139104127639781) (lf 123156577386536)) (node (lf 128104984289445) (lf 123709085556937) (lf 8523849851) (lf 1867876))) (node (node (lf 14161240211) (lf 12148170899) (lf 9298167940976811278492) (lf 3522861)) (node (lf 14832345243) (lf 68723570860061) (lf 131407143526567) (lf 3473789)) (node (lf 95119098552483) (lf 1153027619828400288) (lf 131407411994799) (lf 138550008840236)) (node (lf 129205167038635) (lf 121510330785989) (lf 1711436586065559612) (lf 139652204838996))))))
set_option maxRecDepth 524288 in
private def p2482640 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14d427449db880e17a42f589bb871a0f0a48ec9bb123a14b439e49d5832a0e3c27449cd9126130a48ec9bb123a25263a189cd129227543a049d98916275e1f9841093ab17541cc85110a4614bc3a2872f0992142c0dc81bd13a61cfc21b870f00660ee41db83e507160154003849307ea10424e9c3ed11520e1c20384af076125264e685110856107c387873f0a4614bc3a2872f09920e1c4a4819509d1274605a8054939f0fbc20349cd8a321d1a4e5c18309cd272626584e4923b26ec21c873d085e10ec212873f0e1e1d0448e87470a4214543978745138f02544a4491d87da14441cc85d5129602cc1c4800709a2142c0dc815f0e5e24742948744871300a41c483b69383218c4e249bb938226ec3a149c19382176a4e2c381080d192e32586c509b127064df874b0b7616fc2e085c30e8e1d0439a849113821c3c05c841508320fb41cc873f138710cc39e49c1887a10dc39e873f073222a24dfc5bd0bb526f6035823900a926ee4dd843b0e1d26ee2ed85bb0b7e17042e1842f08721d1c3a087350e7e1cf41f689b981720e6420b49b784ea0bb414749b5873e14e41cd49b38bbe17f24d8c27505f20a5614a888d0bf926be37486fc935b15142c38245047e0b8a4d5c5c90c3f15d428e883a8c3b187c2ce861c9353167c2d0861a934f16844d2c4dd10d60a3a4d1c14b029a1f3235ac5ff0d670ff437e86e90d651936344864d0d6a0ff24d0c263130d267e2e4832d054126762d085fe9337124c02a4999931e01544cbc0df06920b924c7c1f7131d26260fb8988932b0e1c27249938aea164a472c63711c9106e1cc841a932307ec170498f868e0b8a332c64d0cc926361a6834f00a9262e24885d10c5922f614188bc842725a410982e51313037c02a498782fe07924c2c1fb05d1260e07383c2930317b42f9881c925b0cdc4964487890e186a4b3c11505ca0ba408c896684bb097402a42138102001c143820105c507ce0f9821292ff17a42f583c2929314ec4a4497d929a24d24bdc30105da1db24bcc343068a01524bbc1ed02be07ba4bac335056925ce0db82b692e306ec02a496f860a1caa4b6c1fb044525ae18083050efd25a61448287000d259e11e805492cb060c0f5495f8b86257a4b1c84b0bb5258626484e492bf176c425893692bb159c273495b8b7e17043b183990eb925660c2829892af174c1a982b492ab0f341e5860692a706fc0f549518bce181a4a7c5cf0c59253636285db0c961baa4a5c3990baa105a4a4c91d030623ea4a3c519128b1aa41b349438bc217fa4a0c5030c6524fe15a85a505c924f636d86fe92770e1c2744939836e0a0c15b493784e60a4a49ac51509b924ce1a085d30c5524c6149892f90d61372496c33900a924ae0dd892392460cf4494c5ab0571249e11b892582320152491c33d0561248613081bb03d9247e3258686909f213c360491d870e2434274491b84c2015248cc4df122f1b5448ac6fb0d81244e0c180069223060414c466384fa0a62322c6450cc5243e1dc83b7078a0e5a486c4cd11f5242e1cc83b89213174420a48918a46176c43883648d531aa444885da920f0e6428549058ace1822481c8490d4519f637a867c92030b34167878691ff14542ed48fd8a32176a47dc085000d1b0e37486c291f318d43e648f782b2036247ac75502b21d7a479c2cb059a1d52478c53b059a064c0f548ef8abe22d233ac8750ce923b6196861a91d70acc15b8123018123a62b1886291cf11d430548e58bce1822471c88306cd23861f6841691bf220436a48dd91b61b4a459c08b000d1b2e45987028d2b1ba4365464f8c9e1a5246dc7050e05236636588d78dd21c2246ac6e90dcd234e1f8800691a3132429b8506919f09fc466c27d000d232e08e8079017d232620a84130baa0e72463c13106cd23160c4819d000d230e04588c1813e001a45fc4850c2d22f6142800691770fb420a48b988ea183245bc7090d231ba434848b58aca0f0a459c7050d4122c6236845d078522be21587e8915b0a44455c64f0d1522a61f68410914f101c0428017000d228e27488a309cd229622b85fe91470f341c848a182ae015244fc5210fdd227632886f69137010411448998286055402a489782e60a3a44ac16703991b760a780548ca3194436e85a29127051c0ad80549123193c377488f82ee0a3a446c6490df9222e13a8290911308a411281610419221e23283c2910b0d8c441c6a311031bec37c487f832e21f60c2800690f70fdc2dc48798e0a1b2243bc6a110eb1c143464873800e072403982b690e31b9c37486a490df0a3c436c4d910d71a1c434c6db0d89219e139829090cb193c354486388be218623883c28d631bec358485f88b611ac1e1485d809e01441aa46478dca191c36084d690b7119c303485987821202324c6490d09215e2f085fc90ab17f4429c5db10a31be4427c6fb0dc9213622d83c290971b94424c6fb0d05211e16e8224908b17bc2f883c2908705440a080549083054c1bd483f830206460c88006907b0584003483b835613ca41cc083000d20de2318477078506b60d6857709e520ce4198835884a10e43f44833900210a43f54831884a10ec391482f8fea10943fb482d8a321eaa415c519101920a61c38406904f148c28c8812904b148c3d4482384aa0d82410c299103f020c0498181000d) (q (ReplayFast.packedGroup 6 0x120c3aa80330a721a14125c5d50732276448583b914b60f0c25783e50afe2ad420c41138942114418785590c061be437d86e50daa1bdc38287030d1a1cb42ef85bd09061c4420f872300c21ca42ea85390732152c48580a90b2e296a030c5bd0aea146430b86190b26165408980610496122602686610d3e1aec244454b8baa14e41cc89d91216296c1e1854b0a1606940df8a710e2d242e1e583c7076122fe2ea8399099214142cbc4190ae622fa014c4b907f600a420f8451061e156430186f90df61b940ac87010d561a2c14688090b7a120c3ae8033059e03640398597014e005c54084b707ca0de41bf81231235165e0198159059e0364039830f08da117407f808d0786001c48f82910f7209c42fa820505d100a6228830f0ab2180c38086ab0d161be437d86d50dee1c1438184b90052219c167803311ee02e40ac85590f5e177c2de8aa50c322acc2ca85970a2220b41ec890a95670c5c1248374954b15cc2ba87ab0baa14e41cc8a5b07960eda47ac5d901720364004802f117a0ad4341c33f067a0152014c15908a20c3c2ac86030e021aac3458683154a176416280b901b200a445e891f052e0ad40b983350ea51a0e228830f0ab2180c37c86fb0dca170c25dc4830ead12e621b84511532128425c84bb15662a94341871111ea10cc20f87590eba2ac631c85d1092213141e383e5108a2ac2552c30f154a1d4255dc41f0f4920ee2e1883a9573170c3d5489f88da0f0a299c8b10e5d147e44f85330a3e1d8a44fc89f0eb12ace25d84b90eaa1e74341c1730b862964318c6830df61b9424144bb89722a641878451097618c43aa8aa58ab214bc30186f90e021bec35586e50d16176c2cf88968d0b107c3e546318c720564162834106f112ee2e984b9153210dc18784510e361c4431c83410c6218b42ee85f30e321a1450744b9953210dc25c85d309762a9438d834105862acc31685b1056606ec4498378956712cc24a837d155f09a448d4aa5858e2a940ac834113d60df41308aaf095e2aaa557c5d30c5e18b42d8854d056606fc2c2435386a20d4c02a4aa987ca1312552c2c70ba610cc20f87c70f9600cc24880b901b210540ab85b7124912ee31c84bb0e360b1c219841f0f8e1f2c0198a9d8172036225cca99086e114425c8639096e2aa438d4a87809e00b454344b9954a0f1c54c84af097210dc219841f15662a743e587e9059e0f944bc8378953b0c3c2288a9d155e1e7254ec4b9059e2a7455bc26906fd2a7616783c709722a741f48261006623dc55ac0b700a92ace38d871f0e4621141f285d1156325e43164aa5886e0c3c2288aa50e2e2abe2ac82730c0622b64568700954b2a642288aa902b22a94134826115552ab62be83c2929f253c2c24aab898a125402a4aa9861e1e742ac85c30c061be437d86e50bb610cc20f85110a321f1c3e587d10066242a553c85114d12a960ac8aa3859e0dfa550c02d00e118c6248841f0e4518be31885a50c5d2a7e219871e953b0b3c4bc837c953710cc3e34859877e216254cc42f0fb9120e29785da88fb120c1de847c93cf00ac4f34a9785221a1634289af0bfd2a562ec85b89527153c1044a9182fe07ec1104a8f83f605ba546c03103d92a2e37e85fa9513177c30d4a8781b201cc0614a85837e00cc0f64a838dce1ba436b4a81876626d41dd46538dc2194a495c2c3125529fe20b841907e6127253ec5e114f711542ff4a79860a1f5253bc1770a4e075a4fcc517146627e253ac5530c1929ce13a82ed052129c613982a294df16a42034a6d88be113a492c2b7056a09044924a6b867e0152534c2f91285299e2d282b294cb00cc4bb8a63811a2986040800694bf16843008a5d8d8a136252ac033076d006e00d8a5494b70e644ec8505099e0f0a52cc27313e5295e0bb8936923f0be44454679923e19e252ac1a503a9173605585cd05410ce619c80df05c1294e0a7892c94a3099c12f8054949f1b1426b493d8bf61b1649e86c4949b15542fe4a4b8116231232cc659009929262d784c7078a101a523c5e70fc9291609080f4948706fc1594a41909e1362439c5b10b4a00140398873056e090415a4a3f83260b2414c4a3d879e13aa51dc317056928e605d82b6946b0bc451a4a378b861eba51ac13106c528ce26f89150ced28c605c8416945f149426f4a1780f2285a516c0b9056928ae18b82b2945316fc40d4a278b5a14ec2734a2581720b1c15a4a238a6e139a067c0cf03c928860588006938325fc2f485af1381287e0db82b2943b0e342754a1b834a13d250cc04504510cae0d3832b053d083611d81670419285e08e80f4942b16b4265885f0c0d284e1c584e8941f0bd45074a1183fe089a507c275112d272e2648537139528364ea8195141707ac27384e9079a00341c84913832a244a450c1451141282606c8a07801222f2502c0b9056d280e26485d5073214d42854a018b9606ac14f49ff90960a424fec88306c127ee2eb85d90ff6107c40249f98a2e06ac0e949f7923a27d6425828e8d6f1c1435b41a385020cd417241a18342000c0d149f3861e0a3a4f8c3d10a920f0a4f7c07513db111407849eb82aa09a4167837c8d3b09ec14c4333809a0ccc32e86d10d3927a642885fc93cf06540f549e58236278e035805493c3066c0c3800693b716bc4ed49df871a101a4eec4c9070e) (ReplayFast.packedGroup 6 0x99c139815308da092c34683790c72107c21b8719083229a2125c26704be015449680df05c207fc458410182a611b4228828d02020b441bf83750c72092c3468051009e0d6a125c451125a010421b872d0e22177c458848303fe1b9c11286e90aa62a2a080c15308ba11b422883fb0bf20ebc080868d108218e420f84370e5a1c8c38c85df14d20cb4125468d862e25e420f84370e5a1c8c38c85df14d2092e37b86f90e0a1bec38186e50c32176c2b985750a22092c394410188ba054c1d7892d116207fc2fa82e105c604044b4818d04410ebe1f280311589034e069877085cf15f431540d38bf20fec35d80d302072b245588a3681a717e41fd86bb08a2034c131810310b22ba41d782e7083e2b8c57043af81a6099c0818a650bf20fec42c84510d76098c12f868d075e2b7a346c6390be62aac257894f0c5d0ebe139841f13fe177c29980550e82128424983ae8a670c4454b43af923a1cbc4a487410dc602dc38284130d922b6a081c4510bf20fec35d80d304c6099c12f824901ee040c1d782e7083e1a3431c8aab07b212bc31785330df61be45348ae28a6715cc36a86e50b32120c28c85330afa1d8a346c41f04e6114420c8a690ea61ee43e184830a5e015405b84930dc6104c38283990d921a32415c5730b311a3641587be875f034c131825f04ce03dc0818ad8875302dc2498412820717e41fd86bb08a20c5c1b78369125a01544bc82e7024e048c26288f707520ebc08184130bb6107c115c52f0eb9040e13984510dc61b9c38286e90d1a1c0c37e8a69157e2b4c3e1829f099e177c30c81a50ae61422069c22b0206034a574ca6915cf1c04572c6ab0d16247a571cab10f712b86139841f0832296a069c5f907f61aec228837506f60b3c31c84b70962034c56fc7350f5e1d4418885df09062b7642885fe81a7107c2fc83fb10b209cc4ff80d30df21c0437d86ab0dca1a2c48e83110521034e2ef8273094211442ff85fb0622155448e89490a661d043a286e30e0a1a3436480d293ff1d2c3b38311054727fc24140d395b6104c05480d305460ee40d585350e8d2b6e1cc8747105706ac109c57509ed040e10985f907f61aec1158375059e210431c845102060b9e3cd882b0ea1040e20f82cf08a209cc20c8a690f861d4c08185df0a5e0b9c4af44198dee1be438286fb0d1a1c0c37285db0906144429185190eba1d4c3b387630ec217844cf80a9117d084e2fc83fb0d7611741158841096e2b6c1094413882616a420c4213916217d4046821295b700bc562422b8bf20fec1468597045629962fc83fb10b225e44968a5b0df21c0437d86ab0dca1a2c48e83110522247c139879a94b711445348abf0f860c44368c5df0bfd08ae236841f051a17e41fd8597062e1144368822b0f4a1e6c4bc85e114d21ebc37b86f90e0a1bec38186e50c32176c2b98511105a092e2ea8a5a8457107c18b845107f617e41398a650dee1be438087050df61aac34686970dca1a2c14f85db0906144429185190496178417c82d9051e08ac0d8817b0cde19ae37a866a84971ee43a987bf0066092a532c273062e29a43dc89790f86177c2fd85550f7a29943a984830dc62b4c3828a030d1a069414f4a65859e14ec53249af8baa0e6420c46d1851a17e449685978d760f940178071158a010401f843f098a0db447b8073014d110656b80290ee21f142cb84410da2098c12f89af0b862a9a56ccad500a926be2fc83fb08fa1144217875f00aa120c56a86e7135e1eea56ac0df05c226460fd8a628da32a9c2e189908cbb1b4432e4aa7885e1e9a4c8c5f907f61f142cb86bb13220dd41678451085e1d7c3dd882b954e120a220c5970bf20fec23e86bb04ce00bc020807106f60dd41e3863d08f2110421f80cd12122b3a2cbc31715b217e41fd8451125a25e451b8ad50bb610bc56785110b2e20aa56cc5f907f611f435d805104ce00bc0208071078e11e4220843f010202340038ad915b616ec2e185bf15922ad43d54adb885e2b3c3d3875f04e6120c29786e312be1c140b881770d1a08844058a0102ce280c4064ad9859e05fc4bb89a1044214e444a42e78bf605c42a9822885c30b9c2d882e0946f16f451b4ad7885e10dc3924ad58dce1ba437e8a69085e1eea4c8c47d010203fc046800712d22642569c6e30dce1c14374868d0dfa29a43cd87530f7e2b461398a00959f10bc20f8800935f26bc5344acd93120892565c443088a0b92564c5c10b861e92563c4370e5a1c5c2ef8273152d2b1603883d300821202561c9690b712b0619d837a957f22c439b4abd81ee120255ac39908212ace2fa83c2954b010c080896905d12a0605984148497092c2cb4a29856a0acc05a8970923706ec159490b8a8a0f0a35dc14b02b211f234fc015014d00a601486608d0b146429687ee8cc310cc3eb44b9917a0ada030c3170ae61862014c41f08a212e401485f907f6018418785590c061be437d86e5085e204440085bd0b2e120c29c875e8b2f17541cc890b08f215fe220843f0821152e0df8a030e4d018618785590c061be437d86d50dee1c14381841f085e1564408880d0bbe0182089c5bd145100a6228830f0ab2180c37c86fb0daa1bdc3828703097210dc250811300521f542ef854b0fa2107c030454b886e12e4089802908a20c3c2ac86030df21bec37287d50b7a))) (q (q (ReplayFast.packedGroup 6 0x115c139868c854717541cc8504801f1f1400782c5066a0dd2007c0d30546003c2ef848f0e6a0c4422b86b4896b0e6452a448f8bbe09cc06e873a86b7197402642a38b3e16742e1873501bb115c299400f8f8a034c1fd85f9051a10cc217841f001e037456086390e861e9c3af831104e60a8a06ec7af04e627fa007c2cf06ea0374496833b005a1fcc40480d907ca02cc053800f00e1034e069821b886e1c7210cc02303c907e634c86fb0e0d03761bf8375067618f2069c7c5005217e406982c506ea0c5c1a08335067a0cfc3418041020a020404680f5077a0f04226844b1112001c45e85530ada2784266822102ce037407081130d821d4c3e187bf0906177c2ba80e58dce235c30c40e18bae16e206ec02d1341034e3e2802901a60dec1ba82cf153218e4070879f043628dc34b87530a5e07e44af817102ee08a450c82230f7a010c06e8081019a001c0fa81fd00aa08641e140dd81ba039402a421b8aa61b043d94219891e04a2070c0e1043107e6020822902e2257a070c433083e07e41ad87a10f4a086c4c481050b5e169422680d7019a105407082dd129612d41e6853f07750d6e10d86bb020a05c4071895f0a5e2b4a0fcc04106b604141e480e701c32acc4c440dd81c203741e1800713c207f411140e583f207d41e180e5000d0d6e02080d700e1034e3e2802906b625e451b80d30d2f178413a869681a7034c3d946c18bc20be457385fc8d2f247c345c6510d010d6e069831700a2013c020835b020a020406d80f5089210bc345863909811a2e3d387bb04e6178417c891f05b61a04079c7050d2d034e19d892d146e01040828081011a211c2a98acd0082034c56984830082034c0b886ef0dca1aac37d868b0d8203cc4f0852f09b21ea2569c1710ea2257c4f085230ec12b365488006924f01ac4934acb85aa0aca535c4cd02dd296e05d82b4908b21141e1848d0c5925064a082ba9337099402a421b808a086a4c8c553044d26260408859811a1b26003896908fb07ec171421988fa21644c48045008608643644989959a041242cc0411322089235dc6bb008a11f435d821b8086086c364c96905c20b8c0738ab28d7704144c482208b2f17d4171447d8452088c02181fb14c111160fe816e85bb15a42b083c28497236c37140f38082034c0b8893681a7041416e8220805300a43b880d308a2092c3e280f315aa165c07985f907f611f412f826714d60a0435d844506e2015424086b28d77051c02a46b3883e10dc39144818bb202f415a44458bf20fec23e859704be099c0798a6b05022b2c24083c7083e10dc262899b0e4503ce2cb826704be098c2fc83fb08fa0a3435d8a6b00aa02d435986c9096204a4222807501e51b2614683fb0bf211f42cb826304be099c53582c500aa1acc05a8ad307f617e442c847d08a2296c36486f90b7a1bec372889c95a7174c24a8957127f16c431646b3816a0b14140893f056a0ac407485d70392000c05343d387a20f4c11245978b2e114456a8ad30bbe165c35985f907f611441408acb09020f441e9822902e210dc38783110bfe2b66446829695a7165c2288ad315ab2ba45584ad38b2e1acc2fc83fb08fa0a04565848107a20f4c11281f711260dec31c8ac7886e1cb247bc5b105651ace19a83410bf20fec42c847d08a21acc52d45978bf20fec35d82c50b2e0dd244ecae90bb614bc3a946c995d21f0a2cbc28d07f617e423e8451066a1a0c2cb8ae90831110638286c909e1092e0698441113a2aac12548b18172104a125c8b104961eca458c45111ee2ba44584ac58a5e26fa458c7b3154a22c247bc45115d20cd447b8ab1886e1c6247bc3350d060fec2fc828d0b2e106244ec0d3088222c4558844111ee08dc45880d308a2227402082650eaa14bc5628ae90f612b1614085f503fe0d2c17487d501c62a5c2a98555044e27843e7489d81a611441a980550faa0d242ef85bd0f6229a413a889c936b26d428348f7888222c406988f715632aac55287b0955711445744aa5850227c62fa81ff05c523de22080d3062e22c422e845111ee154c4f885610f9e148c54b87d506960d4c3d8804104ea0be4110817110dd2a5e2ef89bf10a217ea47bc45111ee1ec413a85e105f229a437b87010e0a1aac34b868b05b20a3c0f881710445110606987c50882099c12f85f900aa1a0c09f8ad7058a2a5c31e8378952f174c05a82b5011a22f2545c71102ee1c9a4d1c1c3000d110606987c5085e2b3c56b84410172268c162837514cb0364017868281a700a40698770929305a42dc484186220be439b441988661ed2069c41901a610cc21b871e8833034c20c870388661e8220cc8410e06034c22885c304e610cc20c87b50bc2227453444198866107c3f4827308a2252439e85330bba177c20c87f29293299412f82671291299621988b10bea07fc55285c311ee08842a9856102e21fb4291894f9482176a4a4c055125a2b5247bc8b103fe17d455282249083034c54d470381a61102080c1010099199e0c68006888310cc21787ea820715cc28741018cae1bc433340d380521f1422080d3020604043b8410388a2167c2ce85c3020614cc0a98734820311440808ae9086e1c5c13987190d1b107c21b87230e1e0c442998ac70bba106631c833b1315040608083af886e1c5a080c28d0202098c168845104c6) (ReplayFast.packedGroup 6 0x2f362ba84f0979716cc2d38a30979326cc1928884927f24fc15a4bc78506175c0e182ba978b18342d684e69787105c2088125178301cc05f4a7f8126001a32bc413082e29fc2db8127090119560c5829887230e44272403d8cae195401e4bbf87da101a5dec4cf0b712eee22086be8a2f05dc28b439180320e425dcc90305212ede2ab8594911f09cc4474bb58bd6117c3054bb382ee13725d8c6c70cf62bc25d7c09511f52eb61c7801509d92eae1e584ec916f22dc57a4ba984b22bc25d3c4c90a152e96054848511912bb63078b1115da182a5d1c87909e92e863cd85e10f592e7e191812f06c52e7618282f30f09065e179819697371b343534b9784762e5a364cb990d9111f6143847c97330a2407182e4972f059c1044b95922e135a5c9c18b0d3925d614089749723258c1484b8f880e005c1c94b8d8982131c24a86969717116424684c09713168430c49d1858a1a0c15982b5038a27425c3c27905820ada5c2c5d9017223825c1c17504a6155c4fc4b81892222a2573c9b311bf237c2ca4197860a0c2418587850eda1cdc5b28197030a2b9a37fc8690dfe17f25bfc5fd11be164a5bec55502ee0a52446c88d051d2dee2ad8ad496f3090c0e34b6f8e8e02645b74b27964e1cd25bbc0bb07ea252a463c259118d2dd62ba85c50b2a07442794b7384ee0cb450088b715f92dc61fb827f0b711fae3f5839910012dbe5738746863b1ef450187b482130c74084836296db178417f88a48213042416d432b84ee0caa5b5c5c30f3d2da60e981a505650936126832706c12d9e2eb84d10386141a5b2c29904fe09f45934b6383320a625b0c2f305f21e1a5afc32d0c312d76124859496b710f43f34b598aaa1f7a5abc4d70fbd2d562e18a370c721e9a5a9c4c90a6a139a5a8c4370fb12d3e1a0898a969b21c41b04b4b84aa1d325a4c3f30b71106e2ea841a968f13342754b45836607525a1c1b303a51abe2ca86af0b352d062ca8b3f8ae6154259ec21b0fb12cee18f825905da0d8259cc175166f14bc26c4b3595d61da2599c5c30f052cc60bb84d8965f09e415e8298965b0bc4595c13506c52ca60438b278132001a31dc63b0fb91abe11783dd8cae1abc1ee4b258ca209dc3cf4b238c6e1f92590c6370c76204247cc8f90fa92be62ea853515f10c6e126831b06c10cc62b3860c8223178c0888330963f0434087861a865f178c19785790c312c762b38770820706940814b0785da2c1a58dc31f15f91b2e3658362963313340034b178aea171430b44a78b32129c30e43318662186a58ac3830a6a139206dc0db090a113a589c8dd0b292c462f4855f0c192c3e481828e946b0c7c51a4b0d862e15cc3154b0b86fe0de419f8a50960f29cc18f8b069613240c1b04b0792060d8a580cb01082d2c1619383290cb5145e28b84d8890f178c18f84869607136448bc9170b292c0605e849d08212bfe12081c895fb178c57a4afb8a0a142c121858695f30e642648a030a0a090c2c381c70a8a057c2734af786c21b2c57a45c787b2130a243c5c7090d2bd62e285750c312bce2a9860e95e3007c29881d695df17a4576c5eb11692bae2b5856307852ba62ab8a2e95cf021c0034ae5882a0fcc1e14ae387321414570c5b308212b7e46d861895bb182c30785e90bd62b6e2b583c295ab05d426c4ad384a6166a567c55309b12b36566873105de1cda566c2f1060e1db2560c04f04d52ace2e4829e9527173c2be850494db202c294875e94cb01041104a5583d2035c0f34a498afa133c2a84625898e189425f425d84ca0972514c28103f605fc0db816f0b4e0adc15980b5068e0154016826503c9281e19a82c514220dd412f8a51016a281a508c263059e0dd2503c28105620ad42d285d705c607ec0e449ff83f6165c1e149ef851227c41e149b187ca01c24d1c43b0e2d1a3e13986d905222124347499f8bee113a3f9c7a1087a1c5a396c72d087a1fca457c99f115e1c7a4cfc429087a1c8a4ccc98f0e4a10f43f5498f887610e438f4959899616e2490c9a302251b3e2fb86cf05c923fe06f834905c12106140834b0deb17cc17146f3804601c2378c25f04ce1b82374c5550ec11b86496805501be0b8236fc28705d11b6e39781770e891b6613982a08a1b09cc14f45098a12169c28646cf81da001a35ec5e113611ae62f58840809b1ae402646718dc219c22f2c6f50bc91aae37a86ce8caf1bc432b467b8d5619ea33fc6ab0cfd168e37485a28d5b1af435646cd8db61b6232fc6db0d99179637985e48b471b7c2d1404d8cbe013232bc6570099196e32d804c917f14d445f48f1858e28a246bc281133122762328a48912b16fc47e48478b7e23fa0d6c5cb035921061f78a6c905f158c50847058a2a136237dc281131d1be613b899e8dcf0b0c49046c1806623c235dc27d12b11ad611d88948d332b3c417448f847e2a4a069c0ff13dd003e3e2802901a6003c247468d94ca1a3234bc3e500a91a362ec80b901b2281c15a448f908210bc20f848f08ae2ba456a87bb0f7219743e185df0b7a03742ff827104e61be43cd86fb0bb20b1405c86e5056a036444e802d0d05197631c853389221302247c91d0e6e2b94377400f8f8a034c007848f066a0dec1ba82c3086e2b5c38787110c720c4422b872d0a5e177c2de8add0bb5123e00780d30f8a10dc56b870f0e2e)) (q (ReplayFast.packedGroup 6 0x203c21d872a995b30946468cab8e0e204c3e881131953096444847078bbe2bd4589870704b2245460d87ce984b1d3c3b087650ece1d8c6128754994f11a425f4c6996021f425cdcb0104b225bc2cd8b9b026d2c063c387cf0f3a31a45804c9b8fa6096464d4ca590261e5452b87aa99471d843b38bdf0ec532860c382dd044d327e60286a10d46236c48a8b01102e301e2ef8af494bf32346038c9d14be09643b24a5f860a180c38088ab051e09cc52f87a8993b09643a74c079936301c3c987830e9e27e43ca4c07860a0d8460386a299371d943d6881513f2206250ec1870ad2287209bc13706c932260fd8003130a041436f8473078525be407880b0ebe1e443d387cd060a322209bc13706c225bc38a421f83f6000c4c28287008a01041e1892d131a134c36f85f5023e235c1ac8c01048a087c2a84a6583f6000c4c2828702fe2a4453280450786134c36f8c011933047c02a4c97800626142f68c9588ea324e575860c992309644fc4c8f95ea1e52612c30518492ea611b8ba8991b3234293851d102532363b085130ec531a61398c6914012ea637883588cef03fc20345258cee1d3c3ac8761060a1494578c4df10d60a5a33bc6770a63149c29887ec8cef19dc38a8c1d0e4d19de578867717521e2c60e87ec95e3212448a84df0f260c1414b44df8aaa137a295c71b0f8e1f4c3e787550a5615545198af099170e04239840699130d84481888e990f18241e8860a990b16742fe4ba397461b8a641c32d156526764248881133a0a42640c5670bd618324c2c0e70bee25a44c24c7f8bda31f658888b50c1931ee29786c309b11bd619d86f4922f15d448b4bf788de2fda63cc29904fa2c9a63bc2050dbd31d6073810484070cdc10182e28dbf17d436f4c738512001a638c5f701ce0b922cbc5490b2d31be08f80f495030fd45404c6d864a1e7a635c817064a1ea211ecc2d056605bc11e835682770b1415a4101820204ea547c28709a205fc5474c698c9e1b1a4cfc0e7133d319e523845f0c0d26e62ec89b896eb14745ba4c1d860a3072240c2c309012c0628e893e945317645804a0d858e28a24ffc28713fd279e4f38a0c94fb0bfc53e4b6585fa2d9261dc5c30bb52fa629a8be890e7000443940ed8bee03b260bc265182d30ce29d8c329643174c61d4a318bb228c258ac4c9162924864908a3692cf013c4b34a398bb228e247ccb2111f129262f78a489527133c5494c038bea300a4d8c0411361319628e8c6384b2074a630c1d318bf19e41474c5d8ca21afa62dc1ff05d131662b1860898af154c30140c38186036262ac92d05c530762aa8bd88d9f158c30740ed81da0a24002800107821b3c60e82e898a706fc2eb8ba6843309a410c4c51866a0a041594c17831a0862483c55309ad120629c85d7037e0e64483850b04d209842404907837e14e460b890693cf14ec4f34c178b6a169c0df8539182d27261c3853b1391313e0448006974f14dc5d34c4d8abe1822240c5b503d71a0c2408054806f303c01b81ea98970a040dd8347056531260bc85570e09311e134802303dd3116001800917aa005c0f784e9046a13240e64c4389a206e42834c2d856e048c15940998e8a02646164c4187f216e261fc285018130f626b86c50c0509b60f38c0f04d930ee0dd835105651bfe2aa86ff183530e60f3800b03d9287e1418a1e986f153c1754c358ab226ca08ec0790239305e15981ed00621a0a311c1bf0a0e0acc15b81230c451b4e2e285750aaa144c5ef8595062e1b4c1598879034a305a2bdc5c5064e15ec30c4c33805630c60ca81ee97bf177c2aa8bde922309f44884c2f8aaa2b9a616c007010e1d12615c5ed181130a63e582550eed309e3e882550ef930962aa8bdd1835308e1cc83b698430dd412386dc983f0cb457e4c1d847a082260dc5550e0930662e28212982f144c2794427982e30643fb84270fe9306621884211001305e3908725083a1c8a08ec11d0181305624685f10c59304e14181c3056d00e601c80d89823002406c445388a617fa006c00d072d1fae3f58725086a1fda607c1e700ce07aa4cdc2371335303618883030fa5302e2ef8a7a94730a1451c4c0984f60b92603c84911020a3c2d08600980b0c14494c25906c10ac649482b0980717dc1e14c01847a09040b74b498be217445a44a3d87aa28f2331c1890cc50fde1fb8075089d2ffe0d281e485730b3c13482610d06015405a82b893a3175c4e84bfd90a226ca4a9c2c712a52e061cc8b8097f702540034bf9858e02d406c4bf7948e182a5fac6e517e7245426e4bf1837e175c16382b297df0adc2db8908863b14bc18e81bf0ea52fb650187b88dbb04fc36e4beb83022ca218ec52d0a460c725f4c4c914062de41514b65861e0c4c3c287370592064c5b2411b8682174c1bc8377023626f25f3c39917092f962df85210bb52f8e0d584f497c311043714b7b922a2dea5efc51316252f7636289b297b7124420884130b5e0fd405f81230c592e562aa8b9496272bd42ba8b1283a309cc43288ab0c9e07441b04b3191b62bd20e8c29f03a20a3a27bc57509ed24fe2aa8b308237045c08d893e97b305dc4d3c4df134e1bfa5ebc52702ee074a5eac009002a07aa5e9c08917a3026c00346238c4609141ab49e193c21db227bcaf511b213da5e7c5130b8a2f32109c5130425) (ReplayFast.packedGroup 6 0x2c0a295c1fb043e08940018985078627fc5248ba8872b15541ca878b07ae28bc228893c8a2f149c48b85168a4b0f4408244dd90f22f3a254c5f50be6161a0e8c2390b0d04de001898503f6087c65087df026e0a1c0fd85f305c6263410f8841018e000c4c287e315d6089c1128171030a249c037852303a21bbc61d87a3085e1e9c237862483a3148c45581d1122a1b9461d85db0f06167c14941d18a46137209bc003130a07ec10f8ca10fbe1f940e8852f026e05c45fa89be83a304dc0bf8756826f000c4c281fb043e089c57587e2818f325c3f1809d0f12000c4c281fb043e32842548cad17fa0a1c09b863109a2031c0b78171044a154c29781d1195626fc37289150f8a0cd44af8b550f5107462548cad043e2ff414381fb00062614650863109a2031c0b78171026e08942a9852f062e074429288410a561f3c3d48c0510e230ea295ca650f89149640b8a650fa9074637a833512be1eba09bc28703f612a426880c702de18c4656821f192e0274001898519420924378821d124e08dc644811f00aa01bc0e88136894f155454b41d1823e13440b78171000a024406981d114920f0c1eb83810a4a14aa0e8c2d506b218fc2eb88eb07da131c5148399133104de3188237043e249c644811f00aa01bc16f828703f612a426880c702de08743788249062e32b45fe8c97013a000c4c28ca1102a1f4c29481d1108218fc40e85bd137e224437186ef0dd6236c43286cd094e024409b84c7101d129e2348473101e0f0c59f84a683a3325c0fd821f095232b45fe8003130a328440a8529050e02743cb84d1018e05bc0b8895f0f59031e3188317095232b410f8bfd192e0274001898503f632840d2815f0386088411382490de2154c0638797102a1eb42e18bd70cea1432063c0c70cee1f3c3d483050a5e170c61d81d10ddd19de29481771466074a063c7930f061e1c29485c30bb6224437186ef10ea19ec15281d5018e024438a4631843e000c4c281fb08fa27fc17085af0c62057c33b8226926f130c3ee463183f60b84001898513fe11f42d285af095232b410f8bfd09a2325c143809d194205bc0b886310f2e2054294899b0de202444af82d505661eb2318c09d0f120a1c04e8003130a07ec10f84a909a205bc0b889ff08fa16bc1708cad17fa266c2f985a50de2024416a82b3146e18c414b8937195f0c143ce421f80062614022821f13fd32b60dc8a8e97fb000c4c281fb1942325c143809d0e9e1d9452f8287013a1d3c64b8765000626140fd8ca10ec208840b8852317fa1d9c4df86e5122a2d52655c30513212ff637a88410eaa1d4418289f5987609cc4fa4a5f8ec2092437887550dd20c1429189910ece17cc42082e30ea20c5c5a68c3a93232ff44df44a9992e02740fd8003130a12a423e89ff05c216b42f98045143a037c4c88b750e9e1d843b1876714be1d9428a8c9a94bf000c4c284a913fe01140fd82e101be2dd44c8847d0b5a28742f98c97013a08840b88a5f1849326e12486f10eaa0c142ba8c2e96eb09745484991895211f42d68003130a27fc50e80450be6325c04e81130122297c4c88b7510261e543e8852919352dd6254847d0b5a000c4c289ff143a1f7c290809d095211f42d68003130a27fc50e8c97008a024452f89910be6044c5ba87d50f32326e18285db02ee3266425829696eb0274254847d0b5a000c4c289ff143a325c022809114be26445f286e30dca1bac43c89150d9a306c2aa8b7496ab0894110855302e213624c8c47d0b4a07ec143881510321e5c0bb8515039e0b545f2895f0dca1eb448a82b30a2e057c4c84a5f83f60b8406f8003130a27fc022847d0b5e29444cdc2250cef0f3433b44a9843e325c4cd84a9000626140fd8ca1050e027452f82250442154c0b88c8d12de0cd437a863d094232645aa8c9b195a1eb43d48cab090532b64af87930f2e2f94655c84f183532663a7895f0ea1297e25481fb043e325c49382370de2322408f805500de190c31f84690c49266e10f8a9104ca249c11b8c99191112a610f8cb30952322408f8a5f13362a4252fc09d043e32cc001898503f632846468a5f02e2088412486f119530c5c5e4874f0eca1d8c3aa83050b7e1aa41b04bc9862e1e240bb8ca91029297e04e821f196612a4644811f000626140fd8ca114be000c4c281fb043e328404e8553044a1bc418b8bc90f2620543b08ca98f9e204c1828be5192321c44944bc9800626140fd821f194232342aa876510322fd45f24a5f996625bc5288a5e92df0c5c4b7834b191a2f243b087630ea21c144278c3a97932f246348c8d1922326e3ca895f0f5532465f286ef0dca219448a8c050e0a1e4a5e4cc9b0ec925be6468c2502262e6c40a881912de176a5cdc70710261e543e88a65980a31ec35247078e0e1f5464f879894bf0cd41bf809105a1294e44a896f909e1c12254c003130a07ec10f8ca1013a249c53282250442154c0b88a5302560c5c5e4834d131a0d2c421814909521d7c21d8710895312a440987d10f56170c65444a9995e32345808b9b04b2297c254896e979332340958317184a2f244218347193632ac3d788170faa324440d4bc9984a323408c812b062e32b40a48055068e326c65887070f2a1f443d58305179132c6658881c996717b44734cad984a32bc6568cb18faa1e6464f881a995f)))) (q (q (q (ReplayFast.packedGroup 6 0x12b64818866895307ec54882210eaa0594206439581a204dc2fc8003130a07ec10f8ca108fa0b842f980df16ea1d543a88767064a0cdc1108171030a309219bc249194503460e7828701a2061419c4237846a072a068c137000626140fd821f1942034431283a704b21f7c0bb8783046e1e641928bde846f000c4c281fb043e32840688287026e18940e78259191a17e42f98ca905c50346001898503f6087c650813701a208942a9823704b20cdc31883050f52204c0d5827318be319211bc1cf191a1f3c3e8879d18d21c140d585cb062e1afc23e88790be613cc2ba87d481a3000c4c281fb043e328409b8249066e034423e85f3046e1f3c3e887d505ab155428b4237826e087c001898503f632841248395066d034e0e78c8d193e034c2aa881281a3092419b831718d20c1460286a310920a5a035c137000626140fd821f19420f0c4ff84d30dbe17d418b80df16ea01ac11382250aa205c40c282490de208dc2b982d501a232342c4884118d20cdc1828c050d461a9c42486cd051e165413985550f510cde3c987950f0615544fc40d180d607ec001898507861b7c06f80d10a550b560fd8003130a0f0c36f80df043e01ac11286f1044e06145ba84d313fe04dc6508755081a0b543a7406b843e07ec001898507861b7c06f8b7513fe0c5c09b8ca1050e01ac25487610eaa1bc437a833704421d9c3b18171095912a610f81fb0952061411086f100d61f12254c21f03f6000c4c283c30dbe037c5ba806b0cee328431284a88cef000c4c281fb043e32846468527066e1f3a312c17104421bc43e781770f0d12a60358553000626144ff8317026e07ec10f8ca109521e1c16a87d10e0e210458044a98006261410f81fb13fe0c5c09b8ca1050e1bc437a8337066a12a22a1c7ab0f5e12b660d85df16621afa254c4a90f261ea4409881715a2177c45b44a996aa1afc46d84a90f2a301c3cc44a98d8e22ac35f8ca508f3236c43a8ad1180e1eba035c003130a0f0c10f81fb0dbe037c5ba806b0ead10363b08763081a05c40c28c1b0e9e1b1c18288ab0dfe1684147440d862e07ec143822102de300412481cb1082328a1ebc3a7193e1e4c5ef8798874f204c0bb879481a70d74383881314ca1e52035c2a506ba000c4c283c30aa6087c0fd86df01be2dd44ff81370bf2031c65083a7191a0d742a981fb0dbe037c18b84d30bf20a1c0c2822102de09bc600806b00de072c420863f01a6096400180051242176c37786eb10ca1b341b2859b098e0f5c54b84ad0fb90f5e3ff842f10210e9e5e4896e854b04dc16f83ab074d0a76152859f05390eae2aa85270c8e30ea1d3c0d10f3d09be110816f046a09ba1d2c4bf0fb90ce614c808f05a50b7e001898503f6087c65087de85ab034419b84d1026e000c4c281fb043e328414382df067205c40bb82270f9e1ea42a9830504e60b5418b8c6b0be611f219cc1fb0006261410f8ca1026e034416f8339072b0c1429789f5183a1ea219cc3370f890b7e656875685ab08840b78249034a0d8435086a310ea2204642829e81a332b409b8003130a07ec10f8ca1050e034416f8a5f03f6000c4c2821f19421f7c09b80c7000626140fd821f050e13440e1816f0bae034410e82d5049205c442080050c4a155429383c303a22d9c28783a507320e9c1eb83f908a216e42ee847885bf07ec14384d1038605bc0c2878885ab07ec47f80d1050e13440e1816f043a09240638003130a087c650818502e2175c4208337195a04dc2fc863f0a862d9c285823903a226f41cd826f095201bc2dc840d098a0b5419c85550c4a0b7a19cc7f9085e202a16ac7930e9e1e6429385df0729034614381fb09a2070c0b781850bae210419b8cad0006261410f8ca1044a034419c839b0a862d9c4d684a9048a2f1c15980b905a90ce606881fb043e000c4c284d1038632b465085d70a86142a16fc7610eaa1d9c3ac830517ba28ba068c1fb050e13440e1816f030a32b410f82250bae210419b80d10732143c4d684a90b5e09144dc8aca81a30b7c14381fb09a2070c0b7818511fe031c001800501a20d1c02a8149014903462eb81c3000a2f1c15980d101810b7e0fd821f044a175c0e184d1026e17e40638003130a0b7c1e98339078617d42a288d716ce143c33b83ab136119de001898503f6087c6508cad05be0f4c1e182250a8a150c5b342df800626140fd828709a2070c0b78185195a087c11285d711fe21040638ca1000a04140528675068e0b7c02a89ad16ce143c3c882b70172032c33b839a8f23035c2a18677874e01c233ac5d703862f1c06682b2866f031c10f81fb000600143788221030a0cdc33a8a07014919d60fd821f018e04dc65686f10442061419b835d0cea1d6c007874e8ceb07ec10f80c7026e1bc41108185066e05c41ae87890cea003c3d146758a5e257a23cc5fb0dfa1b0c26f4427866e031c001800503f6087c3788221030a261409b80a5140e32b40b8835d1942109c23c875b0a521fe2213c42708f310bc0078790884f1e344af87a286730f4c23c4337800626140fd80c7050e0ce437a815302961b7424e833708fa16bc2d28427081210c43f5841088631c7421887d88c63149c0fd830514ca0c5c23e85dd0bfa1bf43618b54872b1554001878b072a28bc1e186c30bea1b5c5a046258a4e15542fa85510ae6) (ReplayFast.packedGroup 6 0x10d43d68819100e0d04248898b182a18bc2d785ef0b020f0c449889d156a29e221ac5c30c72179c48b84911662262c1a0834506861e8c21a889300aa2aa43d049178bce2ab423585e70c72182a1ebc39907ad20760128b0d103a16f440b884582ee14a448b481d903a10dc42244fb87c60f241e2805512c202f427d82ba955b18e42e085bf0b762b24402834112663054556495188d62542422c8450b5e179c2f785f10ffa0f0c4dd8465080d211631c85c30b8221143d68b4f100d211631c85c3108a2cc44c583410f45211631c85c10b761fd45648ab310b60d042af8844903b17042de85bb146e044c404881d0992291c4488b2b886e1ffa448c46707da16e44488bbe93ef1b6c4fb43b58dca24545d9400b873214d426483f307ea001c1e1838b162a0f24274800b076924fe3728915127d2c0614a8998956711c44a8c56512a128a62be893291cf13342dc47ef871a15a42764025804a1fbc45bc4370eb51fbe0128b0d159617043ae84910b7622a44ad843d0eb100962e085bf161a2b2c2dd8437087a00943e887cb0f922e043e34025887a10dc2e185c10b7e2c3456588e7004a1f9c3f487ef07da16ec41188b70fda1cf42648469177e2c041c685b9169228a2012cacb161a239c21b85c30b7e2acc2dd8823116e00943fd8b2b102500962488399135e22a420889d90f461fe41fa80bd0a6a280c54981c503860f0c02a8025000d2ace18285c10b7e1fd440282951046200a473c43d086e239c3f38b310fe1239e21b85c10b7e03142dd88b7167218d44738ab316621fea473c5e70fea239c3a04b318c6a2cc259fc7a906621daa437c1770a5221ba59cc7fd10322e044034b318bce119c3054ab38c6a179c4c5849109420e6445483d706a21cfc52f8ab2965727e43a34b13887610dc3fb4b0f8f461cfc3ba87b7069611dc231896e961b10ec3ee4b018f421cf4141828517a12b7e18282ed0ede1f044c082810b710a562ce859f0a6a13244ee899502e2154c14a4ad185da1d4a565c5bd0fc929e653c87f0958f1674526411b823624ca559c84317192a0e2ce859f16f929e621a87fc94cb05dc4d2c59f1349297e3fb846f0e7d2046408846f0e9527fe3ac89ff0fd928ce13288d6945b154c5bf4a298bde0f0a512c6870c921b343528599161a0d821ffc5b307fe13aa4ffc25902ee21024fcc46913d30fb441449b187de0f0a4cdc819060a1f424b5c02b070a308a3b7ccaf0f590f864b587d3061e1dba012c025070a0f841dd4749981a1d241828738930b29e440e496f954a0f0a49ec18d001207a201bc537006d24c600b8406806f132448989e7006d248653a84d6922f167c498490385f22df247fc55716710196032803491d70e2c00342a994060aa44d748b78b3e0c0c5dc88c69123005c45e486d8f5a1e8c23a87349083167c5878366904716742cf830516f9206e40185670eed1fae18f87ea901b0a0415b47eb85da0d8a3d7c25505de1e6618c83608f2319c458247678bb20a0451247078602208a37ac30d10cd1bc6131800e8b2316441b046e18a4630ea36fc2550ab22b9a363c5bf10a919de2ac85fc8c6315bc3064625858a052c1ba41c782ce071a2e5c8d50bb5150e2ec8a2c8a5711bc307452586322cb2254c303165511e6570850e881b09dc64143d78ba22f6a1d3c30513650e56139832515650ce6308835885ab27a45f242a58592244210fc5190b7e253462440d3985a312c02a40d180d632b41528756814b1e4c294874e80d7000c4c281fb043e3284063828701a2210447f8b75191a0294124806b030a0a6411382c10aa60b5406986eb0d9a165419c85750fc10ce656387fe85ab1d9c3b18575137e035e541859481a72f944df881a80d704dc0fd80d11082087c03588ff077e160c06b80a501a60c5c23e85dd000626146508b7505aa07ec0018985043e328409b80d1108223fc5ba8c8d014a0e5412480d3062e11f42ee8338872b1d9c3b0876319361d3a19cc171044e154c31283a717ca1b9437588810d9a17f42ca83050aea1e6216acc8d0bf2309412482d506720c1414b86490dfa2d642fe43398f261e543cc8555066f245c38242d58f9e1f443ea82d50f0d02960fd821f01a2034c18b847d0b4a031c143822102be061415982bb0006001406680a481a7087c0fd80d111fe2dd4420806b077e04dc2fc80c7000626146508c8d0b06035c06981850442089c124855307a20f2431f8395066e205c3ff8113112204ac263808f15ad0cde2ef8b1310261fec0898891085e04ac263880c81a717e419b8c250672154c112824901a60e563e787d117be1f52069c55501a61e4a19bc1710442092419b83d70c490ce664685f91736309206bc33501ad034603583bf026e000c4c281fb043e328414380d10de21bd454882250442154c0b881850b06035c18b83390a861ea219cc339191a0e543c9881304e60a4c23c8680872b0e543ca87990aea1c142e585df15be1afa1cac86d14ad035e0fd821f0de208840c2815f00d608941e480c70006001461082470dc21b7403880d701490ce63b387610ec61d443a785df0b8a1c141398c5c81a301ac09b8003130a07ec10f8ca101a20e542548927067205fc5ba822701be149219cc395043e000c4c281fb194204dc06887510eaa12a41248317050e10340b2852b06721d3a295c30506c2)) (q (ReplayFast.packedGroup 6 0x17043fa880112ad0a5614a8832900309642e08801106617044ee817101220d443a0495d8ac213aa4abc0230e39248e1628899038a248a25cc52914c90a9e16381bf054e12e249ec2c7037e0ac247bc0b512ad0ae60df82b8804b17c401242e78bde0b9a478c1bf057207b2207c50f081e18ca464c5f3173122b61c78891833613aa443c18f12b9210e190824f06c120661c583f5000d203e0ff8a4888a7167422947f38b3e05dc12c852718c11f460df872d00aa16d42c081508f870234003472d86a623c220ec1b712c90576028815c87af0f5c20e842d0fd10f5e3fa84230fcd00be017805486a30c0c09a8840854f0b1c0df8bd4823b14dc4f34113804e3044493801503c9009624b862c804716ec012880f004616fc2e181130c72047455a87ab09220d04161862d0c5e16c42f78350823b170c2dd80250046044c4078639018a0a9c248811d07ae1fca153c6390b760a9c56441138b82008c01285bd018a28dc089880909021cb23c0c2c3037e28e4240803686a32c842c242a7837e0d04161811d05620acc24a8c3e823b06fc1a082c311ee18b2011c11d0b7e273408e880f022616fc5988819054e204c011882706a10a9e08e85bf0b861eac4078113156a124401280c5051a16ec4e683ed115210541ce80bb13f214ec414846508b202841e184cb13a9047608e82a70b8610dc3d1474b8bce18d431442a7823a28dc062880f0b76170c564849111520e643f9411d9596047401281bf0b760094153880e89f31acc3fa4351958e15545274151936a143a08ecacb023a008c01281bf101e16ec27c896b0d921d2c2be835107da0544436474b804a06fc2dd88d106a310f41a887ec8d9310f43f844f98b82201c2e08aad10060d462cf88ad158d05462f888871551047601281bf101e16ec08e8151054f0a9c248835107c710dc5ad43518a720e64570850a854f170453c41519662203a08ec5bd148e16f459585bd0b82202440780c50b76119c1f68891126213440038b770e59008e011811d0b7e2ae208ec5bd0046044c55a880f0b760a6c56f85bf0fa2266c17686350f7e0d2c4c54023804604742e1876e823b16f40118a37101e18d42e1879d06062fdc39a4023901e00942de80c50b760a6c0a8898515be047405e834b004502f614680bd16c20c143d840bd969e1f4a011c74907c202f45a08491051a18cc2be85811086008c5b08305001e28cc3d8402387c21d243e982ed0f820a0436488d705ca010c011826501ce0f8c03840bd892222a41f6896b037e232405d80bd09f218cc1a88353054e210c1328c17194e001c034898689f3160427c805510860994653893d00d2001c0bf81e8823b17043e583050239054614d880f004a16f406285bb0bf2054456f8635023a262c1a587390c6a2fda39cc7390de70c0c176873682a317e425087d506060c04176874b10221e043e18981195a235c0a882650082041407380e3000e0634379882f07c70f8c1e14b558c6e179c08d4b13900e0be43dc49998ffa0be43db480f93322c4a3e6c7a70f9a2b7c181830506020bb43a1880f0ef21eec1a58281173232b41728aa5000e039c44dc8d7031a226c1e14adf851a16b42d785e70be62b7c3e98b610f612d3e17687c096831f2418287fc96731f2417687b68e731ec417b8738823b170408e87ca913709942b5889a961b16fc3f04ab58b7e170440248e9861a182c30488e90ed52ace0df8c39117926662df87e10b861e7c48b8acb004a03142dd899912d706fc1f68b77073214e4208850b1526125c268800712d60f0a556c5bb052a0e6c5d3486d8a6e13244ea886c823b17042df85bb1592201440381bf023921b645e85b8903b0fb41fd87ad0f361cd4436876b0bce18342b58563103a0f0a4cfc34b05020aea4acc52d0a461fb208ec5e705da1ee41a58281023a0b9240ec497133d047608e82ba886b0fb464540bf87ea16e2012c757004a0d742dd8b0d086a02fc5658639103a16fc2e1802912b20d0456487ab0f46124422c8a29910e17bc2be862892b30d7401486390b3a167c2dd8c15122e262c2f985ef110e1fe448187b6903b00945868acb0c7220741a0834312b22b2240ec0c5004a2c34565881d1679273621b87fa92b3224c299481d8c7216ec60a89170922262c31785ef103a0f0a48bc5c10fb520762d784910c7222744ac8581112513ee2f78a28817f10d4586802506ba207431c85c3017e17bc2f884fb0c4e0d041a2834307860154449889d07c61e8c01484c289f7207405f85f10bde16c42e185bf086a2c34012835d0b76245c4e68029110e0f0c3fd87a30c7212443178581112613ec26249cd804a2c3440e8917017e17c42f785b10b8616fc2dd8437155218e4248862f0ff61e8c1e1858109f62732554c9bb177d245e40e80bf0be217bc2e08435161a00941ae83c3155200a448b4aa98b82207405f85f10bde16bc4e98a79886e1fd24e9c9bb080d245e23287f4817f0094586881d086e170c06285bb122e0d0456487a307da02fa48bc5c10b7e18e42dd898b0c5a18ac4028aad0fea12542c08893122d256620884bd07be0e7205fc491121218e44c58341068a0d0c05f889300f619745c58959110d245e23284c707c6015240ecb0d0b7a2cac2de85c11012044c06285bb0e5a14d41cc89d2886b2c3401285bb103a18e42df85c10b86) (ReplayFast.packedGroup 6 0x109e320860a881f08b419943db85da1eca1e2c00706a7175c609435192f61e141778768852b2e7405e8796847b2b443a742198bda18220d1c2bf037e09e42688181047900962f48bbc8017002c5864023810a025445e8973000d002e5b5800b159616ec25c81bf122e12444ab80b9058e2fba005c5c30f3e002c1a88acb004616742dd84b9037e0d4c1a082c305620acc05c8781090216d42d887250e561c9c38f8959034615541ed8b7f0ae6103a005c35100162b2c2e080230b3a16ec39188070eba0b1c0df80250682314449e8a1f05662c4c05880b50fa20ae42da811d000e055410c8ab302a2200c00885110ae6155455083d916fd00962e0800b0eba008c3918acb0f96009418b834b0f720a54419402580461704012872286a3170c1a885bb15962b24011871700161d441e287a108721e9a1e2c399006614e425a8a9307720f141e1849713ad0d46565895706a20d4e4ab85bb122e02e421384b9058e06fc51c82b70b6e0a0c4dc811d17f6256416384fb037e2b2c2e185bd0b761f34003880b06a6269460b81790ef113ee217898089b3305c003411d8b6a06fc08e88bc8973002c3ab442792ae245c05c800b127a1d7c213845388721d62213c0b9127a002c4ad8b8505cf10bc3ad429585da06fc16380330a72254c0f6817104922c244db40258b82002c3ae81bf058e2b2c2dd893d0566287c05880b50b6a001c3e88151023a305c2b9880318521ddc291855702f22c0a005c2e7052a002c56580250c720d742e180230b762b2438b87ad0922056432e80290f462e2c51442e780162b2c1a080230b82009431c85bb182a0b9c162815906f10b9e31c84fb06821c8c1e18491131618bc2c08893113a2cf214ac00b1596009431c85c3004616ec14a8ac90e2e12440ac874b098a13042be83c710990a5600580251596179c31c85c100460d044c583510e4500965b582e700162b2c2dd8341058a114c34c85c1004a201c2ce84270b3e2df414a8802884f0b9c2e0800b004a2b2c1a082c5084e16ec229c0b90276248c05c8a08884f201c5898311061e1d043bb814b140d0b9e012800b1596170c01187170e56068c1738a830e4d0b9e0118b0105cd068e1a0835d05f20c4418787190e1e1c4c2f981a3084e232437d80df000e1b74528800f01361c8208dc01709d100960058acb0b86167c08d8453004a12e43d385030f5214a40bb828f0d0e21a426c855311c9140e56581cf0b8622d44b544b99596002c31b85e70b760d0405c82c5126604ec15885b70a0628c2229cacb001618dc2f385c3004a0d443d38453085e1e8a229c09111d21cd21a8c2c516a9009608d8acb001618dc2f385c3004616ec38b834109f6009431342e795ae1c8208dcacb001618dc2f385c100462b2439182c50235002e56585c30b82255c00582e70f961e7424880b9121226bc1f687c708661f22173c5bb0b7a170c565895705ce002c1a8879f0b762b2c48b84910172242420985b70b5e250418b89290b3e2ee21a8c73d0edd0b9e0058957159616ec2f3863505ce1244314857d0b02228442f853285cf255c00583510b82114c3fa82e70972200a173cacb0c6a179c2e084d512a20b9c0b8817310362d4c295c4330fd10b9e29782591596167c2dd828f10821924512812b0d4a0f6449484c5062e123417383c288a7255c0058351159618d42f385c10b3e216c2a9845310de200a229c00b1596179c31a885b12ae0d442e084d512a2159c2af881b078630a40b98b8b025621021a8cacb0c6a179c2e185bb06060c041768351092218a42be858108a61cd441b88a10981114e2f3863513160bb4181834b12f62afc56e43518c6a17042dd8ac90e821ddc3dc846f0d9e0d2c2958c1515b5002e0058351108a1f3a1a8c00b0b86167c1a885310de61ea43d3876f0f5a05dc44684528de714c41a8800b12ae073c56585c30b7a16ec379873d95be2002298c35112ca002c4ab85c3154e073c29886f3885e1cf2298c0b9159617e42dd830105da1bcc21787790a621eea379c303039e1bcc48e87450db6267c3778529034a19ec6314531869604dc46487c286a3259400589570b860d443a1853109721ea2298c7dd0fe610e42988a650fd91fce1cc8b850ff2208c3fe474396821886048874886a325940058957039e170c2cf87430c421ea43d187a702ee02444fb825906a118860e786210e7b29b4532880a8c43073c2cf86210e7a27dc09a81cf087227fa39ec0f70e79188605c8acb0bce167c1cc89af170a2f2c29787f902ee0a3c343886909b2154c3048acb0b76188428781a50fe51d0e2fc896512ae2b2c2e1830306020bb43a18985103a1e8a3a1c7f701221d0a4c2c9570606170c565830105da261439ec4390fce024439e49858bce0e644dc8b8507e62c3c59c87750c1a0d2c2b5896e92cb002c4ab85c110061a640bb85290b82269418180910e8122d6264839917d214d45018a9302d2057c5a488b516a5002e54c800a900302f43a483e106962622313cc870785002e4ab8acb0b8617042dd800b0f961e7431387c88017255c40089650fee170c3d18acb0016260621c87e680170e644dc853514062a4c0e1800a92cb25944ab496b88721e824b2c5c30b762b2c31387a701221cd42e1825908720d443d0817113b9189e1f68095099202e420a88bd0b72189c5e388fa9003))) (q (q (ReplayFast.packedGroup 6 0x254600a8006928315d42898c2e81d303a402a49338ab215d4573483d8e321cac2f68c2b002a0b8c03a883c922f107c403433782ea155c19b4909883e1d720c8c1910e5d23ae50f800691d3175c52148e5907e21fc3a648e184f20a6246cc35d0c2201dc56b41978d3a065a464c30b0e1e0c240cb888591261c4a05dc3f50176105223bc477110922d6594873a913b1cbc3a6889381a22ca232ac279057e1952446c0490d9513ce11684f28c47132408e8622910b1594306486f8bda182a3fbc56303fe088a365c46318e91a662f684ad1305188626584e6895b11dc071c56b0c19010e2f685f9026e0cc4021847708c6038c00344ab8bae06fc46844a9862e0d7c5b4407780ee1f92251c095121901de03b87dc884f14dc27440778f8a1e0404b87890f0201dc213879f0c420c943f185df0945129641d86e2884f109c04b8780884f1e243c08091084e1a64192873b095a12a2213c78106060c0404887310e7217b421388630ac61fda251c4a50bfe128c25586cb1511129637b870111b621942528a8886b311f41748c01023e0d6206ec27301b921a628a84f090bf17e409b8a608d0f0b34343485b859a064c14c484d8f06211616686550126233a410c2cd04f62082385c73517d61cd40438c788c270c94309870a90832e9430d40c7818e0fc45e8483b8fc6177c32847f385c61fcc174483387862c443bd482f89a20a1c3af4823826a0c2c1b1481d878617d4071481b90161e02406c4750e75006600c80068e7b04d422a873c9017025c3c4429d92960e6414e48018dca14a45f947fb8a52176a3fbc641043105960b2800509b105962f6827b09b20a640b281610b720b8c17483f30fe7047c0784693812620f2309c6130d26168450046938aea147457a88d910751a4605b84128cbf0a2443d46138d221c24349865f035614743098af48e170c942ba861d0e16197c4d540e38512038c62d83c2808717b4198846308ee010c0cd882f07850a7e5c4829e8fd706144b6447991b621d41cc89af053b02a414e41038a1a040c30e429d8baa0a7415081a50b4226a430c84850ae611e23ddc251060e0d8239ec30b110a1b4234cc0770f3d0e4e00983928ccf142c282815f16f1017e02f8100883b148420e4501864a0c7c3cd441d8dc621e45f143c582fe199a03bc7e500ee025c28083c500ee020c34c82c701721072280c5d90d31107649c8a7e80ef1f7428083c5083a01dc39e839f078a109434c8833100e1e3c402803307ae177c18288030a2a1d2e2aa88548e7b0f1416385d9017224e45d787808a030f1428084250f95140616385d9017224e45d7842f0f9101de28080768ceb14dc48989528a030f1420ec725037e175c16380b9147224f449c8113000d01de21280770bb21f6a1ebc3870a760eda0aec8130a760edc20e88ea80ef1c941e282c707ae02e4280803301b205740d2807712722ebc33a86d38a2a2e8c2ed415d901a057415843d7878a020439e80910d3101de1e283d70a0201dc1cf87df00660b1c29d841d07720edc1c58007117a02c406c806d124901de16380b9127201dc5d784e1885e1fe203bc2c7006602e406c84e102ba249c03b8c33010a1eea270c2c7006602e406c82b5056216dc45e81bb082a279461940778a760b1c01980b901b20a042f68767124a249c0368c3303de0eec05384e100ee16e2280c3c5058e0e74280883287af0f141eb86d30fbd1cf616380b912721f0a369c2c70066020429d841d0f85195e212880287af0f14163839d0a0202441eb45bb89961542281c2590da5006e00d80d88847108c3fa45018172195a1e2c7dd078a1f12243c2c1017214021e2c7570e7a121c16080830126025c1e286748a030d4c26c43c58d3202e41e24487890e120c281842f0e961cea243c4830a0216ec37186ef11b622ac3bc84868a03120c2dd873d0dde1fac3e68091084a14043a047eb8b761a6233ac42f0ff516ee39e84090bb202e43c08091012a02141f688bd000e105424287eb0cea1fcc48e859f0b761a8435188db1092186c4d485e305221e123f9c6ef0e7621942dd4675862e0c7c33a87be8fd71d7c26884cd0f2a1d1c40985010a521bbc2ed44878f0a121c3c7474388721f5a281c6e511021d0c28187968e871b9444083030e851f4621c878a8a03219409a842f06060d8c18b87e10fb21f6c2eb828101720aec47083ed0a021d7a2cfc2f10b3d1f36212878e8f770a042ec80b907da2034003816b0ebd1e9e21287f48f0310bc3ec477994e61eca3b7c4250eb91cf639e87568ebf17b42dc474b81221f623a1cc0b0fc51cf629086dd17c91c9621287da8a6317b41408530894b12941b146f38aea110236ec57517c10d5e0bf825d03c9057608c815d06ad1b3e16386879222136232ec9710561184e30984f28a672bfc5c344fb83fe1542126c30104a214cc0b984fb049a0ca40eb805980b20402313c5e304ea0bb43f5831b0212040418f805d06c114c631385308cb70c7c3d946378ace2d1a313c2bb02ce0b8a2ddc135165a0d8c2cfc7390f0914ce180825106c114c615d82e304760722281c5df061629ea27dc25106cd13660418a7e81a70b1c0df85d7060e0bc43b487850502203454784d901a507b616381bf0bae00cc29c895303da05c4124828f06c209c451544d98162136225cc12d0266196a240c3050fc5) (ReplayFast.packedGroup 6 0x1c3c388846f04b214bc30685db0aa61bbc37588650d9a0d9c18ec05f0b3506be0d78c6c832f23642ed841f0a2214b4412882d0f4a065c3d041af863e06bc3d941b18bb6107c28c87b9063a1efa0d7c5910e3a0c0c18b828103620b1c3b388e90b961bbc4328295062e1c7416388e90b961b8c43c81cf064e0c945828671035e17f428c858a8bfb13d42c545cb8bb6107c28c8804836303dc18b801f05521bbc37286b10361171e29781d483630c0c45582970eae17b40b981770ee21f7c0d883fc85530a0400f85ed11b218441fd85db083e144429785190a4614b43ae876313f61d843ac854313721324154839916ee0a8c1f9849315f603c461b43a785021c5415f83a68b23196c00f83170e3a1e241d4c2810bda0b0417180830d261a721d3c5f9107a1a7214ac25b042304cc1b341b188a20cc20cbc03314060e641dc81bd07521a5a072c5750a32176c37186ef11b622ac30c85a10521007e00f87e2813306c4206401f8bbe0844182801f013203940cb83a6803f10dc1928211003e1e7c18f8317060a0a541d385550612164438c87bf0f7a0b1c08e88e88b230c5c18482810b171c742a5cbf10fc112ae39484ab0e4d130e38987670eed0c262ba851905e72f842ed42958e021bf443288ab11aa176c28c85230a5a05f405687bf03da1ed20c5c18b0ee1084621b85df003e08442a5871d06120a5404c80e50bfa065e0cb859081cb1bdc38088db10ca18642c783608133177c2ed809901c90a561ae82f309860a52184c3090a96172c2c543098612171a2e5c2cd011e2e4c39845c784aa27f44a9458b8e661da42bdc0d114c502662ed86ef10ca026442a454b8bbe0c2c45286f70e021bf446d886511aa18641b082df8b1e176a108c21105bd140e39a84d5811e1e0a261c08f0e6d102e0e7840b058e121c399876909532834531448791ca2382205c715110a1c3a16fc73b04271e24047871c8423007c192831f062e177c452841f0dee1bf446d88d50bb6146429182110f7e140418e87b8842310cc20f817d0f561ea438b87830f4a1e8450188bf0166024c0dc800682fb107c1fd828113f602b41638767056606fc40240ad88661ca4359854b0e3d007e3f1801f015a05f43ab41978d421a9446d88d50c32162c2ed417d860a24a4095c6a511aa120a056c0ad0ead035e05c88be815b10dc12c8329064e0c9418f83050bbe236425084830a5e264437186ef0dca1bb437585590d6e219433d88810d5a1b341b388a500b2017c080859900ae15d430a8b450ce6191438e879f0fc21cec3b887b3015a0e8446b840b0fae16bc4dc87da803f007c3f1406b8422075a00fc43701ae184400f874f0e221d8c0358087883e10cc3ae8759090e2be2035c5df0ec21ba4291885506120bcc185889d0ea5007e2ef80d70c220d7431f88d90942096400f84d5090614bc37186ef0dca1bac46d88650cf6220436688a512a6021c30c861b06c20d942bc848505e604ac58f80590af6075c0b882df0aa60bcc1ae8213032e0b4c0358b53011e270a035c06b0f7d021e4a985df114a1354250831f064a05f404382df8e2a1e143b4873305be298a043c213010e1daa0bec329064e0c942ef8953114a09641b3805903aa075c0d9866f0cd605f200fc5df01ae14bc24186e5122a220445284c3003e140c3c9401f85e6177c24186e51102254c45286eb0d9a2454377867b10ca1b8c46d82590a5e18441ae863f11b212a430d8365090a04ac2bd8555003e1ef22bdca970b3611442e344a98c22140c409872718d609e42eb82c111c205c425445038aaa135a261c5df10aa15543c98727011e1d1206bc4370fc6035c308835d0c7e177c26185030ea214641928c3b04962bd2281c5750bbe184c28e87830dbe176c3b586e30dca236c4408b1b114a021e3cd80870e69130e2ba84c30e9e1c4428c827905821b7c5b1874c898715d42ef88d90942147412c86df0bb61b8c37786e50dd6236c43288810d9a2c6c57a8b170af622942cc8317065212141ec805f06ce084c38a87850ed21ccc1408aa5029a31c444f84c284271d0416087130e32224c38740d7886e035c10989730ec9084e2778c8d0fbe177c2ba82130a060d7c30c85cb0e11140e2aa85750b2a172c36b40d789de323406b881509ef176c26e86e285ab176450240d785aa1c8c2778c8d0aea140c27b8793193a035a27bc2c109ed140e388825910f913de13c85d90bbe13bc646850301720adc15a81a5062e13da391c30b083e1c8a43ec72701af176c2aa80d68a07140c388474184f20c2c18488c9011e020c14c809310fa1cc2391c78f0e821c8a16ac4ef191a0b542ec85df04261d843c9872712e209e416080b91475084e2ba8c2f04b2084a16ac5df083e1d74401855505a921ee2fb800712d221ea3c8c567142a221a1eec2dd09cd084e2ba85550bbe26cc4a086f704b6093c43c88db042618641928790810f0344043406b8e8e01ac3be410f821e040204cc58d06c1007e3a2877b01a2026200ec01d003e0f72035c06b16dd021e39a8087164d25ce30987ac866f147419b46df86121b7a3c8c791035d25c612c8af68a071cac39485030e4d25b64aa8396921f00cc29c83990126243a4b5c5d515c5239604188e492cb09545db495b8d3a020c46249578bb202e449c84d892a70c2461a48a5861622923a0c08f0e81)) (q (ReplayFast.packedGroup 6 0x236c372891504aa043c32a87850bc6186464785730b1a175c0df88d109ae1e4a087c61106ba1db43b48b1b0efa024c0d1883881af1c74026848700b6043c1b086a10d4a236c46a85db083e06c4219852f0a32148c3ae85e30eb21d8c06b8760821f096408787530d0221242f188db0dca0b7c30c448781ee2b34193823a821f096412a8753021e29cc64e410f8582121a02ec36306c2017408745178bae145a286c5d70a1917f62aa8c7a854f175c15345cb8b8a184a2cfc5d30e5912d629c84b48b1309ec5b1423b86ba08ea2b3c1870c6d15761e383c90c1d11e62e484788a2f14dc311450d858623c2261c2c112ad12c62e286f28347175c0d144278bae21b2153c537054d0ea60ca8c448727002c34742b985822382126c5d7057108ee07b859e838f17b417241af88c632020bec4cd143905ee00586d882bb002c28641378016120a05dc5d9017503861e7839281a708ec0e340ad809a007c02d85f911b2184438e85db0dde1b944328915015a1c1c069807f176604dc397407f8bf204dc2f686fb05020c543a2846b08b6159c1e181ff09960ba43f9855100fe03842c440d3803e016c026871d0bb61bbc43280ad0e0e1dc2056c5f901a602b41938733026f04dc53140ad815a1da2069c20f0f1202b614085ed011e0b041d4869d01060d24049800702c2198c17487f313da0ef41e08630809b01340568303060e05ec0e7815d035e1464069879482f7059429781af0e9d02b6026851100b6007c46c835d02f602b416385190a460ca4136824d06c21a8c0be884906920d1c14b8055114205c40168427181d093629685190a2217b412484a9049a12ae1638511104e2a144ac44a984920b1c6138a850ee509b6163835d041e1c1c351817d10920d241a3829700aa22840b8802d04da109e15780d888171e4c1d3c79506bf13244434329858e236420f817d06920d1c02a88a1005a036405c86cf0f1d02b628c8523015905ee28885ed11b2059429785190a4614b43b187610eb2175c264817b0e9e0ca43a683310ace24144b084e709620e2c0c3841f000e02ec3ae43298e0e1a84351841f11b621243ae82910172168445f417b8582256a0b2c52f0e21013602d871d02ca073c0268303060e06bc06985db0dba1e52026c05b0e3a05942ed86e30dde1b9446d8865115624541b0825506520a442d086190b1a22ac14b886506c604b41b0824f04b609540e7804d0cda135c0bd4329839e06bc3c4424d8662063c235845b0fee0f0a0b2c01f049a0c0c0b28789064f0b04137c6bb09b10596183830301ee1da4160841f0eee17640b2424d8bb61bbc432836103ab09643ab41af8582239434e415d8e2a1954389405b803e23642508317063e0c941938329035e016c38b879b0e6a17b4237814d173205743a8819710421bbc375878310ca1b344c4876b060209540ea83670a5a209441681010f42244c23b84c9084e015c63f838b1119075618082550ab9057629785db0dde219433d815c83670a1c3e1415d8e6a17b45cc87170942023c3c1824d10b21daa02dc65b00b606bc18b801f11b218442f682810366144428c852303aa0b1c3b388e9073e1a143a38033173205720eac2810bda1c3c255872708de2e644d68913178906ce18b831f036623642ed86e310f20754180826f055212a418b841f09850aa614082c711d2145c2f68747179e0c52137c2810bda1c3c3898b9918e211f4552889b000d07562ed86eb0d9a1bbc432831706520c9c46c84a103aa09bc39d84a904aa1dc2137c2810942075416388e90bda0d9c02f85990b3615d42a9874704cb11bc30641d5850217b43878b9918e2265c0ea87130df611f45528007078606342b5805504ca28620eac25506ce017c2cc859b0ae615d42ab84aa83670a042f688d9074e0b1c3b386cf11d21ccc3ca85cb08de15d428c86eb081631c4366896518fa1e4a02dc05b0cb5059e1ae85ad0b4a17a42f583c3008a041450b8081011a0aec07a8007009e057c0b3826e80b706bc18b801f11b217b4140858b0bb61bbc37286eb0cf6245436681d505520c0402d872f0e9a31c430a405b91b20c5c140858b0bb61bbc33d86e5122a1bac36682a90602145c2f681b300ae016c18a8c7111ae0cda02dc35f0bda29dc02d85fc8367236418b83010a2e2c1433881b28a2f11bc235845b12de1cc20d9c301050217b418b81b3062a31c430a8337906611dc3bd43158e8a0cc439841b38bb60d7c377867b0bda0c9c1928bd714ea145c0d942a986be0c5c2f6828105c60ca42fc82a907521ccc3a7846f18e2265c63e8793062a015c02a820114c50c561af8329064e0c9418f8b0506b619c434d8315066e05d45a142a98bda0b94250870f0e2211bc638860d0aa6165c2cd869907861c4c2b2872702ea074c0eb8ae900b61aba0eac8d9003e0c5c0d782810b16176c377867b0dd61b344328329064e0c940ea82a88b1717b429785230e5e1d8423782e508ee2c444c141d5850217b42fc84a103aa1cbc23782e501ce162c12a874d0c2b2a9425683c28b1717b42aec61506cd075612c8367049a017c02c85990b3629dc0ea8575036619bc355855c855306bc1948327062e007c46c84a10b160aa437786eb10ca1b341d48c9d0e661d3c1b3846f0a5e17b430ac05f0bfb29d42cd42a98bb60aa42978591811e1d3a2c5c5ed0942) (ReplayFast.packedGroup 6 0x211408140498086013402d801f11b21844035871d00c61a8435186a510ea236c42488d5123a107c2ed86e1029a11bc21980870a2214640d3886706020122031c71d11b2007c02d80430322053423780f90a221464291852d00c601260d781110bda1df43bd877300920cda031c46f029a17b410787070b22023c3ca87930f1631f4024c47700661b2c531808d030606e4024806303d103e600f819111b211bc38e806b00b601342f684a101f204220d7c1110e9903e64df86e30dd61b3446d825506ca29d407c85790b290646026873a81f326fc37186eb10ea1b34072831c80d7007c02d8045009a010c39a871702ce1d44377807f10ca1c1c088876a8087013446c84a100b60fec12c804300d6172c29789bf0dc61bbc37286eb10ea236c07c88650cf62454366836501ca017c02c859b03ae154c0b88b3d015e1e2459d8bb30f7e1ef45a9841882071ce439940af811e1cea035c043009a011446c84a10e6a1c5c0b3879b0dc61bbc07988650c4e1352021c259039e013446c84a100b6007c2f680af0b9614bc4df86e30dde1b94375887511b603e4432867b122a1b341b0836501ca017c02c806b0b32166c0eb85730aa6040c0218191176606bc08885ed035e1d1c18a86db08d6116c26484fb078506be132873083231ccc3b48111811a217a021c7150e1e1c4c0218a8a820717b413d871d0c1a11bc0c840e582162c7c2d082a080d7017c02c806b0b3502be00f85ed009a011402d88d90e6a1c5c0b3846f0a5e1bbc3728865122a023c3c1870717662cfa026c05b009a06bc0d881d501ca1a84352887511b6235420f86e108660c2404c87b90f7a1ed43df81a30baa132423c83990f0a121408140998df20cbc04c8111015d068e38c87530f721ef43da87bf03461b020eac2f1060e075411d40e5836206bc026805b003e0d841b1884304aa07b43a9876d03aa02b4072878483db04b40d881af00b6178c0f686e3083e176c28c858f0c321c3432786f9013202be3398645015d07b643a88db097219c458d809883ab1c643a988450ed906c6026805b04b214bc4df86ef10ca0d8417887b2835f0134022805b0e2e059c3cd86e30dde178c17888db10ca18641b0825904aa163c3a8876b01ca2132026c05b003e184402686a10d461a9443a88db1092235420f85db086614bc28c852302ce021c0cb81a78e2a1e4c3c7878b0e9e1e5450181a3853a12d40dc8818810f148c28c852f0a2210cc2f6827b010e1acc0b2871f0e521c9c0c984c916a626b4151408788660fec0d181a710b6021a0d3c7611006243c3f641a38ec6216c41341678bb614bc0228166832f0c0c43340f991b621d42bc81a7053d0136022805b009a0c0c1b08363125204b407c870d0e1222ac46a886702cf1c5c0cb875081f3093c12d88d90942016c072858f0c3a107c24440e5860601144df86ef1156219c3cf404d8e3a039438e8167060e011402d801f0c220d741b280f9035e068c28c8523009a043c3a7404d8bda20843a687630ec2066402641af8a5e068e4df86e50d620ff20c8c083012611ac22d87f3000e08141e1416780b60d84072871c821f043c3b440e583aa20843c4407f90421e0a026c27b0106024c00381fb09a20d62022c05b0e3a013403f80450d421a9446d88d501ca23540d885e304ea168a072c91d0362107c04785e3163610cc30d84850985011603f80e507b6011206bc53706bd02b628885190a461efc1af87bc808b016c07287070e3a0114163801f06ba0d8412480ad0a22146429684ab0952063c44381ef09920b7a056c05b11b21284026807f01ca0d84127871d008a035c2ed86e30dde236c45580ad03da29cc20c40ad815a1efa072c07f0e3a068c072410f8a221464291840a81cb01fc022804d0e3a2364250805b003e0d84124825501ca1c2446a891d137e023c288851909560e9c3b440e586c20954127810f0caa1e14056c5e300ba186a03fc71d008a013402d801f11b2184405686a511aa26fc28885190a4601fc194830104d902b630888d9003e1c74026804500b602b438380e500ff1464291852d00fe1dec3b987310efa00cc040867481cb176c3718879179a0394084c57b0ee103962f68281058e1cc41548747195a1bec1a480550bae06fc60b8a21056d035e02d80e4815b1c74022804d0f120b1c0e7808f0d3a020c4888190808b016c05680450d421a9446d88d50362107c4df85e3163610cc288852f0c3618643b187590eba12142b9896a808b02b4026871d11b2128402d801f06ba035c14681090e7225ec176823d029a11bc0d8852f0dca24545d987bd162206bc19883c30b62059c0228105010231ba084c36106c624a412d824f0ea6040402e85e304ea186c0fc810881af02b4026871d00b6035c1b081a38f12023c1938acc81af096464e808f0e5d02b6026871d003e236414085ed015a14bc28c85230a5a162c39787630ec21d641a48347029a11bc2eb84c900aa2c4423b85b907ca0f0c22384be809b1c7402d804d01ae068c35086a30d4a236c42488d5137e107c0d885190a4614b42f1861b090a121c53984c38f1e1e543c580b9135d121e26187e10fd2200c0df86c083471c7406b82c7003e0134243805b11b20d741b0824904aa068c28885190a5a12ac254818f0f2207bc28b82df80661a120d1c9bf0dde22ac3bc89bf0dc6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1abe2ba800b0a2e092e12588fc80b30c04432836702e60162030c1c30d5e018415942018622302a08bc379046a045c4f141b5850e08040da473784d22a8239ac00503f603443f942bb8bae0aea284c3ed0baa16e2277c1b90a11100e27784028a6713bc299429d89de0a720a8c1510fc1168e2d187e0820304043f0435f86be1f82177c2ef0fc106460c887e0834f069c3f0473398861f82398c8e90fc11cbe62987e081af035c3f0453189de14c233ac6750fc1199e33387e08e5b2f9c3f0435386a61f82012c0250fc1093612687e08e5313bc55a472391a21f8208ec11d0fc11c4e40787e08e1f2acc3f0470d927a1f8237dc9230fc11bce4b087e0884f109c3f044b5896a1f82286c50d0fc10a9e15387e0846f13bc11b46e9935e1f8201bc0370fc1106e20d87e08dbf13bc64746dd995a1f8236dc9b90fc10a8e15187e08db32bec3f046cf978e1f82361cbe90fc11ade4e887e08d6b2c543f046b196a61f82357cb670fc11aae54987e08d3713bc439469993961f8234bc9dd0fc11a4e4a587e0838b07143f041bd837a1f8227ec4fd0fc106e60dc87e08387070c3f0439987321f822c0c5810fc115f62be87e089a313443f041bf837e1f822e7c5cf0fc117562ea87e08a6f14dc3f045398a721f822ebc5d70fc114d629a87e08d1f13bc35a41cb89de072a0e4c4ef039116162778584839b13bc0e6450f8a1e1f82284c5090fc1141e28387e08a17142c3f045058a0a1f822c1c4ef0b051a16277882689ff13fc3f044cf899e1f82264c4c90fc10e7e277839e8a7f13bc29f453d89de14f21cec4ef0739150627785408cef0dec1bc826305a119ce0cc84cb12b919c629185988cdf09cc327466d8bc22152335c075079d196e28c86c68c9f002c5c845cb826e212c2e5458f859e163c1bc82691259184e2f086128c8b00cc05c8a9d1256226231bc33505020b8a116c259045918c601982cf03dd189e13a82f9051d1896167858e8c470cd43124621804e30c230ec095052e243432484e50dfa315a30dc55915a518562f188ec8c270bf433b4045853216d402245f381161aec46040c3809e019c06144a784f628fa119c457094d085610a82330411147e1bf8379067e2aba201c5111276147a0e9c3ef0806074a299c2c104f200140588533056908b609a830306cd075e16e8b4683a716cc18e40598cf621941b081d303ae043411680588b9b214430145cb8a5e002c18781730ab227cc2d088548b4713245114023858e176405c802280ef002c1f9841113b2125c03b43cf88922912009c013079e0e5a20bc195188d02ce1fa80b3082d164622a84de8b1f0dfc1bb8155125900e660880388b1709d400582ed172115ee18a828e8af3002c2e0878e8343191c2ed41518342057c0a8452b91de11e61c3800b132a13ac288817108f112fe624886b097d146e19681088a2f178c5af44fb82e6074a278c5e10ca1046e2fa811a89bf15641898602820317541f685b904fa040226ec10d00b113562ca859b0aee017a261c43313b61c8225fc27502f20bd414744ab8a2a25f2254cc4909ba1afa244c00b090f148c2ed44799932176a23bc3bd078215ba205c8f90c150ff636188fe876f10ac3dc43a78e2210ac3ae43958e3610ac3e5439188761c621afc8c513b90d6629184de869309e415e82b2868f05dc0eb43378ac21882197c28514b50c6618c8a7d1106208a194c3d10ae105ee1b1887702f50c9e185873a863b0b74275431584e609d43cd411982320d52184c98b0fb90bbe4aa856512c10b7e139879e85531b5c4b242a18aae2b5214fc3190f590a762a7823f0b0909b6643826c82d705ac0028c4084db242c30442658be61f920dac1b502dd0816185820484b70e44273425794061f8211ec027117908ee20f852a8427010c3ec42118f2a0e643c7420586061e5a0fcc41f0fb507b6219878a83d314a45d941b18f4210cc3d141af84f20b042a14069870e14ec0c984e9099a230a01ac387076e0ec403480090069069e2d984d1020106464178190834709dc2e6419198e61d7a0b3c5f70b71046e2fb89ba822304c4583410f834a3062084c8db10ea178c42086f8820721fc3bf4101926222ca07cc931189d0396192873c815b17b430640998bda0cc2043c257042101ae2ba851b09e1018e2d785f50bee274a02ec80701721caa021c4370085016e09888c716960d9a026c7b30bc62c92024c47716220f0a022c11b1145007e2de801e808716f402d80430092011435086a510ea236c46a841f0bb6059c37084330a3201340d38395034a02643df87bd17da1ed2026c099034501160248043009a011446c84a100b6007c031806b0e3a021c02e808f01f2043c05682ed108603943408a72815b02b43b640f9809226fc37188db01f20cbc3d940f991b2016c024805d094201344df86e301f20f6c072c8db10ea0d841b1825b01ca040207cc05b0092010c46c84a1008a0134109806280bb021c02d88d90942011402680490e3a059c3cd86e30bc6236c197861b00ba0bb43c182cd0e15021e02d88d90942011402680430092018c38e86110ea2021c371841f0bb61b84219875d0a321d843ac8af90ec5021e3a985e311b60cbc30d805d011e08f2035c20f04aa0d841778351011e1c62031c35d0e1e1cd448e87370e5e1b8c2f187af11b6186c398832f00ba) (ReplayFast.packedGroup 6 0x13440dc86f28dd31bcc37481a5015220f2422c71505f21caa216c5ed08590986130889889df132429b89d509de001a3bcc8f30e360b243884195832a1de2420c2cb12b51cfe161863b0a3e1cfc408c147155e0dda3bfc55b10811cf616181bf0efd02fe13f80be8817204420540e9851203a439e484182f2269a41ec00b14e120ce2918af0905f14ec49d41eb8bb21a0c48d81ea846b022c48888c0839b08d40e6467588ce181a153c2a7016219d2416c48507b212f2413c2cb0cc61362412c2190f6d208613c88f685fb0bf442b481389820f1c262480f88d6181a3b9c99311ba2bf210ac2c904f60ddc1bc8aaf12ce04542fa82e10d3a244410a47558aae191a39fc68302b6147a150c5230542176a385c5230d8326fc150c6e5122a0a8235ac1990d611a6e1de83c10ad915fe2ea83990afd1a360a3815b00a916762aa85fd0dfa17ec2ce8487109e2cda31ec6350859179e26481930a6e1b0450545a58bbe092e1258af4898710ac3fa442d8c7a182a211c45b08d60f0a209c45b0785095e05c82570732104c0e28820883302e416281590d190dce1f7845910510cf613c85d70b710a4e2ea83ed102507f63058c5910c507860fe85630445069e38587828203069c08041d188ca11641e1419f84b20d9a01cc0390f8a291c4128212807317ac2f483c3104a2bbc0e88039086104ee3728be48073291c1b985c503c217b401c8521011f07242ed403986e607840e780390b4a16c409d80b9011e2bbc0e88a4706e617140f0803902e217b429085db0dde22ac21287b904ea0a4a09dc2c5056e04ec19e819e811f023c3c443738bd617a41e18aef0d6a074441283731301072602686e2833f057c0e44001800200140cf41e183c225fa173c72f037e28e41cd41e1811e0b9c01c81950306001c57781d1104a291c2f685ad0832078427283831301078629b853b03b6078426187e71472108a20ccaef06e710bc0e842e795de074441282e686e314b43ac41d18c76203a047c1d10866023a106c15b0d05023e0e8808f0072064c10688c5010610dc388420d8072291c2f68189033a20e40c4819d032610dc38c80070e3e14d45b9820d0e2d07460478039031206740c98825148e17b43db875b000e07443f3853516e61e8c106c2bd0d35074601c8825033a062400380830e7d023e01c818915de20942d684e50032020c59e4039811e1e243aa88250bce17a42f685ad083225fc2b28a3d09d6139c1c183cb0c1e18ec01c81d105ea1dd4216877283a31edc21687b4807316942d68229044e098c528826706e60dc40e8820d0a822cf4287839b016e00e220cc5eb0bd20f0c2d6856509ce14442758383104a17b4327827508321eda3b1c05315811d5641285eb0bd216b43aa83c30f921594275838315351d563aa8825011e291c2f680430f1a1edc3ad8b3b10e22b123aac755104a17ac2f483c30f9215945138a9a8eab209452385bd0bd617a42f6804307861edc2b285a304962c6a261c78d0f6e1abc3d1436587c61c72047c825104e0d9452385bd104e16b44bf856509ce144426185db0dc6236c04785ed0bba010c3aa87b10b460afc3b1879c898725fc2b285ad09d6023c1c188250eb61a1c261473f887a1c82261c3e30e41023e523882512fe15942d684eb09ce0e0c28885bd0bda16bc4138365011e176c371841f00861ec43e58b3d0582146c3ce408f92fe16b42b284eb07960e0c41385ed104a0d943e487e70f6e291c2de85af07c6130c21482c1011e1fd412c87a30e7e0c8428d86a0904f16c414c40a181ee0282412c5e910c6276a226c3e50765112e225844d0b71208e1f2815b098920862498055005e0f941dc4447887e111c20348198a6a13244ca481387321042036c4c100da12f2407c46b0c1d20164e087f788ce182a3f9c159098d04262e481088de30d7437847dd8bc2240a067c2cf019d01ae2e2806a8e6f055439b45178b92145a30ac5c90c29191616286448a3f0b0c28f463d88ce297a250c4a10c7911fe250847e88f7128423d464189421902321c4a10c850fae25083ea87cf12841f3449d8942127224dc4a10935131626287dc898313043ee44bd897a1f72263c4c70fb9055e0ab87dc82b7056c3ee414182821f720a2c1450fb9051e0a387dc8917122c3ee445d88ba1f7222dc45b0fb9116622c87dc82b305643ee44b7896e1f721f2c3e50fb912ce25987dc895f12bc3ee449389261f7224ac4950fb9123624687dc892312443ee446588ca1f72236c46d0fb911ae23587dc87bf0f7c3ee446988d21f720a6c14d0fb911be23787dc88cf119c3ee46358c6a1f7231cc6390fb9054e0a987dc8fdb0f445d547bf801614a42ed86e5122a05dc3df467184b219c23f0c55f13291efe56786068e27159435a46f38baa0e6428546d98ac61c4a07cc5050db2151437940c781a2031c07c47ab899611e23ccc43b0e3912ae2df84aa8f2b15542938bd8819f22640dd80cf12551e462ea839917851dfe2eb8c508efb15cc28747798a76284a3b6c1550d6d1dae29c80330a191da600588fc8ecf13242dc4763865a2bd21afc08b06bd1d7e5d88a2e86cb0b2c59e40b3873202ca190c2f10f31093e127832106c91d3644c80d88e8f13442eb82830b711d1613a82f7051d1d062f688b88e7b24b417244fb84a613ea1b7c2cf06de2abc39cc0b50561)) (q (ReplayFast.packedGroup 6 0x127e35a877083e7061c3b8403d8cb219f401e81f28927002c278447584a624ca21ac0391209102e0c78770823b047439843a388ce2efc2e884910c6a22a41d184bc87ab0f7c1e142e791221dc20dfcb0b0ee100de17381bf006d03e626480f8872b23bc33a43918bbe1bf436b87090bf6164c30b845110590e3e1f6851a834f1c5c0d382cd0f05069e0d38750846308c42794341817e233206dc0f311b6036a17ac2790b6616a41f683f107de231427384eb13760e1c1c78007073615040e1834114d505e6291855702f2002c4a7404987aa1f5c3ec80f70ee20bd41d689c10c7a102c45c80490f9e027429185530f0e05e426d89150dca26fa024c9c108ea0dcc02442f58f8a10d41ca87d9092612a43cf897f0ee2022404d8091117215bc2a38549000e18dc24f828307220bd413a843b1062193c39385130a1112a623a84a889271f6423a8493095302444f4883089271dc43ec8435084a170c25487891006148c2ab84930bb512a614d8091077a12a421d87268953087c24fc43b0e2910d604e87d8872b1f6421a8091072a024421a88310759124e0bc8a4087ab0f543ec443f8bd23132216c4290f1d09362ec824c87ab10e43e280f70c76054c123842d0bd217ac1e184750c1e15741ea893701120f3c08243f98b5a133c3048c870add0986130858e8797146425843098b862b1437188790c3d0b6e2488309104625e206dc277065a178c16d80db0c290dbe1b780390c110ef61f68790875b18ec40241218892048424d4397890e1554291864686df23bc22d8aec835b21e40d640218042171a0edc2cd0066076a1a0c54f0a1d0ade31d860e855f133414385b8855700e43b342a7913200bc54e4117822e0dda0ecc1bf0a720762126c28311cd091e31d87f684832aac4f4423d8a7220f20f5c4cd105d077e22f89ce83b714ec0f741d985860cfc3418aaf1519058e267855082af0abc1208055005e055a093c12702bf025c1094127858220843f241138d520d8a065c2130fc9008e3ed80230f02032c3ed85d901720b1c08988bd05aa06ec0df815f124a01540678127073a22c20afc02d02af055c06c41138fb6032c2ec80b9058e3044089815705562492065c7db0bb202e416385430b6e032c45e84151822124c0ab865c81971f6c05c870d058e0ac40d280cb0b7e1b4a065c7430fb6008c16385430b6a22f40ca84e08163065400340258dde22ac53940138026032c0ec4017849a1f9a009c017058e057c00980b90bb228e449c89508027004c21782c702be009c557801703d602c400983fb02c6060434f8623030605fc0b8802503be18ec0ed877b056e1e3a0efc1590a3d076e20f801282c7005c00a8a2103d5057e00b815f036e217a0afc1bb11320b1c06c415186821f92009c2c700261b9c44c815102be001c05880d882bf005400b4151802e0b1c0af8977155e009e19f87388027009400b82c70a22077c11e86450a760e7c00a8013010a058c1d983d9004e076c1238007002e05c4012817f054e0c5c19a815106de195c2ab84250eed0dbe38288170ee61ef20a8c6bf11b610940a842a782aa0b1c1ba42478d060fac00383c714de287a013c0250c8a0e7c1d982c7010a05641f28683004e12dc53788ea83d70b1c0f541db858e0d042e988ea82c7021429d8645002e076c0ef851100320eb41c0816102fe058c3228025002e05c4153815511321a0c12385730cae16fc5dd8934854f0b1c048804b0e6e0a9a15bc777097e1ee20b1c02502b22fe42028091098e0e940258639093e1cdc1e0868300aa160c1234013858e005c11e86450a7600543fa842502b2033c0b180b5117a0eb400983970e6e0ef41e5859f055b127c1d24163858e009400b823d0c8a14ec00a839f02b2033c05883b3107e001c1f2816302fe167c3ff87f90f1a12a43ba423d802e076c3eb823d055a005400b81db058e001c0b182d504990ab61638a39049b10a43fa423d804a0e745c287d708521f6a0f5c92b0e99076600b82c703b200b434182b0819f00cc06c4017802e147c13080ce804f0b1c1be8bf9155d005e0138429055a07ac05881b7000e025415681bb03d6032c05a8055016200940138409073e06dc20f87e7000e005c1d9842507c907ae01382ad037622640db82c701b2304401981eb000e021411e41eb8852009e12682ad037622640db8027004a0b1c0f580d917f202c405c8055073e1fa40038095002e1fd41d9842f07c907ae1638033005a07ac3f4424d855a06ec44c8027058e093406c802d03d61f6a126c2ad036e02c405c8007012a0932156c2c706de033c0f2802d054f1a0c1ba424d88661fd211ec41f0fcd078e0168bfe82a3202457e87b880bb10fc24d4027858e08f401381e5019e0ab406c4027847a2abc0a18bf8804b0b1c0df824d004a0794013802d117a1ada012c24d058e009401681e30e1e1ada012c81f10b60554028850d0a220a9c0b8824d0e7a06fc2eb876b058e031442c854b05aa0adc1a080b110c6000c0bf84d102a215cc2c383bf078215142a683f9004a02440258aa107b21dec40a805d08521fc240ac5551232164a3bdc793102a1ef43bd86bd8ab21af2012c5d7004a100430643f987f21d1a431c1bf058e21642eb82b710bf02c44a8485b8d6e2166142828312a1215e0ab814500a9213e4a68bb2909b055c1f284c4907b) (ReplayFast.packedGroup 6 0x14644a2811304920c5c00882e10c4a013c07840d188e2038a048c30106061cec0488b3d07b6032e0688bd281231204181873b0602032c02081490122034436581c7077e195c3e141c786061cec06581490602010424080910d9617b42564091829201040e38837020a020404883cf0f02084c3f286350981032e17680cb0f65071e2f4856311721f643c0846f0086183c0d9c6350fc9032e24083030e760c040d981c70cfa158c4c687410195071e181873b090217b418081c701ce12b20e3c3030e7606cc240830101a2071c4c687e5042602145e84117857a09e41a48117056908a631d876c8413126c090805304120baa112c3cd0ae100fe003804f04ba00fc0c68228802308941e982230022011a3f7c5bf0a4209444a2405984a20162101c44b04051a8e46389450d462204563416383fe058a182c43b086e1f643ea87df060a10ac3bb87db06e60e1c1f689e90ef611441e1899d01f21fae3728894892709d424947d580160e5a248c4910fc916c62d88a66855b18d4156420383f60ba2074c20301d11f3e16584cc8f93158435b479181a61542270c63b09c221ba3bec4570bd70c444ce446388c61cea2d4c3ef0bd60cf20b3c28102cd0c9e2288469064e1b42230c4610e7510362d485b30bc610323bdc46513bd042619681088eef10f43eb44b7896e22523a5c5bf0d570e5c3ef438b8a461d2a173c38b05cd1a4e41483850b660fc434940f98a6a17541cc86ab01f11dd616583788ee71e343d1804910cd005e11d80168ee310ac401476d8bd6182a261c0c509851dae0dc816e8ecf145429087608ec72aec3d1474d82b22a8a261c21b098506ce14481b2894b12942ed47498b961d6a39ec00b0b921e0a256c4ad07850ee60058b32813b027439d4385870e0dcc0eb400d87620ee41c2800c8833107c20c875c8e73084c3e240c381b2030a0a6c14d0e75031e131837e817b02f406387488e6b1154398c0910e750cc601c8330896b116c0ec404986020122213c38b096902ce2ea80b280930c34024873a83d71cbc29b84c9084e27540f541f588d21cea0e0c1c103ea29aa395c2d30be5054e0a9873a83471cac40381a30f811c9e3d981770e891c3e1ae82cf11e61d3a386c2ff12851c1631d86748d770b242f9411b968e07ec143811b18aa099c11146938d6e001a200c27d11cd07861f786ba83bb07840ee844485ab16bc200423d8c6a19d20c7c3ed0d25055e131818e816708f40598006824f09e41608127035e055c16a46f1862e1b345ae83748dcf091442b46c58aaa29343628b368dbb185c140876c83af07cc0eb46d38116133400344f58da613d236cc0230f491b4e3ab81ab0f3d035606a84c68d7f066458e84ea875f0ebc3d1440187de100432e46bb8b5e027c34f88d28ce717a4339451f879a0f4420343a387461dc223bc51f0ee10c7618e8770830f061c3b8418f831e1dc2107c20f08ed0126107804887f3083c1fc41fd83fa1dc2071c0e30ee117ce2f9877083c307843b846b7915a1dc235ac20f0ec51aa636c87708d3f1cd43b84683992a1dc212ec25d0ee1000610780008cfb27c43b841d383a61dc233bc6dd0ee119ce62c87708cd319dc3b84329841e0ca232ecc930ee111162228770866f0cdc3b8405b841e016a04cc0990ee10f761ee877081af035c3b845898b121dc21e2c3c50ee112b625687708cab19543b84351841e0d421abc3570ee1195e40e87708acf159c3b843e1841e0f82322c7ef0ee1034606887708c7b2bac3b842dd85ba1dc223ec47d0ee105f60be877081db083c0764637841e2e5a312c9ef0ee1188e50887708c3f29443b84619941a1dc21e9c3d30ee1185e5038770801f003c3b845cd95221dc2247c20f091d171e55287708b6b26843b8404180821dc201fc03f0ee107d60fa8770842f085c3b8425f84be1dc2025c20f009507fe0ff87708ae3083c2b8421d843a1dc22b1c5630ee115862b087708adf083c2b741fb83f61dc2131c2630ee109ae107826a8413083c1044207841e081a105c20f0415167e4448770844f089c3b84225844a1dc22b4c5690ee115ae2b587708447088c3b8422984521dc20c6c18d0ee105fe0bf8770830b06143b8419b83361dc2133c2670ee10cd619a8c51022e25d22c7cb6d10a230ea2c1c3e9098915762e685da8a9f1fac3b844d3848a1612222c4d3088915363788770878f131426083c707d110d621a877083ef07dc3b8454b87da229a130c2610c4914f60f281e7006614f2110c2210ee10e261cc85d50a7208f40598389000d150e04887490cdd031e0638770883b14842e185db0b86107228fca5106f509be137877081b301cc06c40c788d2031a18ec31d104e1e3218ec38706e60c720c3c2dd09d622b40c388fa83af075c3b8451b900e1fc44f487fc87470b2c1374385870a25b216dc437087a0b6c3e587d50f8e0e8c3e442db948e10dc3fb87f50ffe0b6c1f142f38a42170c179440d90ea236c2068619034a1df2289c253176d143612a84f38a462512278c68306ed076624584c0823b076408e44e1887e108a26dc5530ab213ac0ccc1990ee106760ce853514250aa61fe82a8899b1aec3b844bd8ce61dc2198c3310ee112de1e586e283d70fb41f888d30736244c0f544b188ce18321adc5bf10d1063e29d818f0c6104f61ad8669027912a62f485450c11))) (q (q (ReplayFast.packedGroup 6 0xe5a092c4f30a3612b43c8850e8227002c393884b0ff504060a8851d06f90236046800681c707dc171400380062f540e6862081630fd40584077884e02ca02dc7e300b601dc3c48743012216f4109846712b2176c3ef817901c600942f6812481c7084c0658baf0e3901de02d821300ee119c4e0810102260244065871d010a025400380e3024b16f4056865d08fa154c1f78317024a057c342852f0cee1d820afc66f0c9e1ea42d0824b0e8d049629181a08227040410984670b7a1e4c29185db0dca245448380ac82031f7c2de85230bb61e24012c0250f6501de02d8077014b0d5c38e40778426016c03b87df0f120d7405281350b7a109439283ed020204943cf4101812216f4192817b0202044a092c09100461b6c2ec80b90a2a044c18b853082031454054818e814b17b4406810080ef016c3ef82130b7a0d740af81810bb6211c3fd8425014a1d7409283990baa01da0c0c5bd0426057c0c0831f0dde21945968730836b211c3fd84250e5a1d720c0c7850ea605dc40087fa82bf057c212802282bf1cc428081cf018a16f40ea813506c6013435041018b9e182a02dc05b0426025c31740eb887a1c7202dc7e300b61d04109815f01d61a1410989c108ce0404401809708561c72075c213013a057c4e08467012e230c38e818112220afc3d486a905aa197436587710e3a084c1ae848b0796113c35088cb146a22ec3de85a708fa06d407583388d971cbc10946a9864a084c04b871d026216f4354415f8b7a148c2ed86e5122a270448384b080b71f8c2de86cb0e82121c10989c10962154c365815f0e3a0d7437786e510ca245404e805b11860b5439587470ece135a2bfc57f02491b2e3b0815f0e3a084c39d86d70e82119c4e084b10a5e154c12c8595085615d4365474182be1e6239dc15f0e3a1a5421d876102be1c742de821308ce2704297842b10062f34080472f88561b2e08088028d530c1c089469f8d26027c23e88b28d2716bc601846513891a0e24884c48cfb124424685ba8cbf124424688a885cb120417246578bc21eca323c2791529190621488068c7f0f8c54f463989e615f231bc553132118d63bc82f30e2d18ce1a2834300a918be3bb871c8c5b107c011462b88521f5a19ec4c9067918a624081510b01189633087d88c23132c25683c2891f18dc247850689a313444a44293885e1e9a092c18f024a0a4a2f8c1c5040d17be167814b06fd0d5e0658788836f06dc019835703ca02d45fc8927056117a6246849111750416020810488371214054841a842f041410b82e08137026c46945e78aa6156420584e68ba703e423140898112026c00342e5869615f2073c1fb060a039c174412182420b922e8c26506961712092c1250939134e267851b0b76143c248839a88c716ec26985808283118c1e1406d898201b40a0805488f715cc2dd446d88da0f0a07bc0f708f511fe07b847e814703dc05140a781ee029a025c0f70095011e07b804681e303dc07840ef81ee03ba082c1050e7505060a0873a88df11bc39d446d88da1cea22ec45d0e7504fe09f873a8083010439d40ff81fe1cea046c08d0e75026e04d873a81fb03f439d414f829e1cea0a5c14b0e750206040873a8113022439d447388e61cea073c0e70e75037e06f873a8b9f184432044a18c2212822e4c6110c7d1276308849c8b0f18442c345c58c661f922ddc6290fc9160631687e48afb18ac3f2452b8c5e1f9224ac4950fc9147631c87e48a3715f43f2449989321f921a6c34d0fc90d3e1a787e4868b0d143f2434386861f9224bc4970fc9144e2c087e486770cec3f2434b86961f92279c5cf0fc9132e2f887e4895b17bc3f2448d8ba21f92240c5d30fc901861418060871f17241c7405981960162156c2ad098d0b6e21582da80b70c1c02d41dd82fe077205ec3e1017911d628e8474806f044401b424b8b8a092a0b5c2750fb905a60b4816a872b00e41ca411b83e6046a234c5270a250f760f983dc854f0b1415341a7834e1d4212bc53504ad100e187877e87b70b342f343d388061d9a0bdc09102f50efe04889f48693024449443358bee197a0b1c5f502c507060f981c0823b0b0c08e432f857a0cd2182c2870d3d0676264819c83b7064c0ed43038bda1fda180c0910f290bb626587e0838f17a40e342eb89961f22114c45b0451078613d81e0804f0b1401342b58bb20cba11ec255169a1b820e3c55f0b75052630586090ac6108a088c0230e5e10241cd40f9891a1f92065c0cb086e1f64048843b0eee044418280f882230dcc23388290b6614aa07cc43b086e1f64065843d0eee10ac088825506e60e1c048800b0a36201c23484650e760f0c098894701f1032e06580e382f21f7a065c4370fb2031404887df019609d407180111382256432740cb838e1cec21b87d90fbe1f540a480cb0f8105260a487b2838f1f7c0988091001613cc12a85230b161ecc0718149886e1f6406285ed00210446048837305ba1a4c23287ab0785038e3ea87e28023004422f871d01c6154c08885230c8e1222088c01108be1c740718b1d0fbd038e45c80ad02210046341801101c60f0c2b5871d02231cec21d823d02221f92071c0110d061cec07187e50e3a044608887b281c7158c3cc823c80231a0c06883c30ac602b425882190e7604d40ff85630122002c1ae86410d52) (ReplayFast.packedGroup 6 0x30c06784370fb20eac3c181270f362e8417f838b0d8e029456440cf819e2d42061c7df018a00fc146832102d60b4421b80cf0d0a1eda059c7e304be02cc01f87df01861c5c388848102ea14a42ad851d0b961c54197871914ba184a061c757007e097c05987df05f20d5418981750a52156c28e85cb04a62dec36a861b0b2a0f642b9852b0922030c16a85dd0d89030e18981590a3a1e0c3d280c3083e131c5d087d903a21bfc14f435585f2097c01f8159016614741aa8503058a0de21aac7df02ea14a42ad830f134d0be605982f9007d097e059825f0e390c960a9837a864305dc188883284bf00fc28e82f904be0b143cf42f982a21e7a15fc2f907150a7e27984ad0a3615f2122c51d02b20b2c32e423d8a360f0a108c3e50fe506ee07c83c28103041404083cf00d9057e28e8159058a05441bc41278a3a0cec13d834d0d1a0dec2d3829c81870cec3ba406780ce030a067c03f02a6027428e873105a219a4310837e80f30b14192403f807e01e452386ca802300443c4407f948e06cc33a856b0ac619c403f4079807e1f1403c80cf019602cc093879702461eb2093c127019e00fc3ef80790f8a0c2c098815f0ab6143412a88e31909057e1ab8777072e16fc32a84271591049e3e280cf019600fc04e878882470afc11a40cf8e3a033c01f85e90d561f8a067c097007d02ce3f1815f0fbd01fe1e180f9024e1ae201fc7c500f21f7c3ec84370166291c0d9871d007e05e40678409091a124401185810db60c5c2378307047a01fa067c0790fbe00fc3ec84370e3a0c8420f86d8807f01e43ec84370e3a18b403c80b30f8a1f7c3ec84370e3a06cc523835507fa00fc370807f80fe1e0c0dd82cd019d00fe0d98491148e19f42468581048a215c26283d90ae6102429186e30dd621e436685930aa600fc426812300aa033c14f82cd06b6084201fc1b30922291c33e848d0b02091442b84c50db611ac22d8a8103760fa4182803e87fb148c04883678cde1e7a1aac7df00f21f143ec80b3086e1c741aa86870f110d5656481b30f3e148c2ed86e5122a1bbc455819708de2bcc26b43218a460c063aa86e085cb05e43c440b3967a1f7c03c87c50fc60aa43ec84330aaa102401182e50616115c30186fd11aa1b843d08487112a02cc1dc42e5815e0aee1dc8396855307e43ec42518a4615542ae41bb8366291c24684910db619f42c0846b048a046442e85828247124424682650cfa06ec2c040b3812602ca067c48d092219f42c0824502320d5409180ce824f119c0428546814b109c3bb40798eae0c043ef87c505521c74098825105ca1f7c29482a905761c743e281270602029403c81b306420d2c34f86c880f30b943ef852905520aec38e87c5024e0c04052836700f20c821b3ca470fed0c8612c81310f820bc44a2842b0eee16fc213880685cb1f7c18087c505521c740988127014a1cac128c3070aae149c128817506ce192c35342bb8f8a0aa4190830080f3120413c826506960b9404f81e11812171c071847d000e16e403c858509fe0aea190c7df0e3a0964294830b02621a8a154c127012e1f7c3e282a9024e0c042f4852904b2120c15086ef0dd6219436683210fc6291c0d984670cea1efc2a9863d0f06165407c848108f50c8612c852906420ff43c2879704ca1b2a338c2650fed0ff60bb8091125e223a154c127012e049c35087de824f1f6421b871d0fbe1f643e28301024e06cc37487e2824f16c43ec87c506021cbc3ef82590552123424883fd024e291c2dd8581062e09141b088570d4e1b3433841278922096439d836108661a9446a81270fe11cee2468317035e1604132817a87fb1244246830705e20ff452386db0b76116c13643fd89221f0413d8265069a0a7442b834b0ce21eb436b88d50dc10aa63ef85290e7605d42ab82a907fa294c2b986a509e61eec18b857d083e291c403473b922e291c0a4472f8fbe1f643e283010dd30c2c22b85290aaa30f2373c2ff0f611b6e0d98a47092219f426086e70b011b2e0d987f686030c043e2821b0fb2027405240fd81fa0152180c3010fc6291c0d986a988de182a338c491098a19f41ec85730ce1049e370841f0f5a049c40344d389e612b426946a1872e17a62bc85e907710c0618087568b631f7c3c485290016213a0f4c6e5122a07a2172c26505c90c06057830081cf099407343018f8a1f7c1808788869f15cc33e41bb848a0d3c02a40c182a2147416180130902051c34681bb12560acc2d882850c52124406046918a26215a2f4c0b90bd11a160a9851d06760de207ec1f701fa0b8232ec37f06f218861a2861e842f0244648813681bf037c10b45ed8b020dec2d3c4950c3d03561e480d48257002c095822c8a8f13040a280ee8a632b1442588968a03151c2a282a281cf0a1c07344f189221ba221ec33b0af9109e1cc865e87eb116c0ac81d8879718cc2c0436381f218a2106c1bf041a097a030c061000d0a76132852b05c6160414e84f2869b09ec071411782a2120408b4325837e04fc0a7861f09e1097e1bb837904be1a32134c15b156d083e134863281ef083c07b40e384ca0d34071431d8f1a128c1b9831d03e60b7435b88fa863f12b42c042d582a212042be429f892a1a42125c495155d07562488580839b10dc3ec835704fe060613e88c082f70a7c3e0415f8b86)) (q (ReplayFast.packedGroup 6 0x1f7c0068011005e03f43a7805700260ee413182ff0bc229f421784390dee10943c6878b10f21e3c1c486ff02e2034207ec4550622002c1284081815200bc00887df010203ec09187150e22098c07e81170e3103f619d80fd06e9048e091811702961cc43ad87b70676188a091c7310f19045e2f0800b057d03ee07d871c81fb0cec09f814f01f903ee00882cf0ead03063198378817f14e431840ab89e6133c28d8506815300fc3f1802f00222c8c52381fc80df0504305405d815202ac0c78806805f01743ef802f001a015c2ab87e30626115461e405d8186003407d80af018500be061806f09e600440068b23148e182c1fc802f0afa16ec1a2805d017e045c06081810a11045e40687808217099421e41018eb6004c3d140fb887610bc07bc09d0e410356319813f06f101c61bb837f029e18ca037c06f0f320032037c06f00e1034650d853c80e301c43ef40b3802605540594071843e1e22033c14b059e2c8c1bc820f0bdd00463e2800d08761c740378071002200343ef8781060e148c0bc82550876019a038c0d50fbe004403881cf001a03441468057167a048c180843b034d035605780d18022030e17287de80231f1406a8071001a030c07b80110caa268a008c0f7148e00443c040c38f8a003407d80d5148e01c43ef85230dc21bbc3728865122a1494085878101a20404061818b022e1c640e6829903ba230a08bc3c1013e022c1828006820317e40808788821717e440d81018dc21bbc4328525026a093c37185c3012209cc14a8b9f0cb2179432840fb81aa1f7c01f85230dc21b9448a8a47101a18342a98b5681ab003421d80d50fc503de21280230f3d03d63eb83890fb503563e2800d00e21f7c38e87d50f0210e406a8455061609442df85c10b86008c36c83890f4103560578788819f11cc23083c281870f0c22f89208183321c30480f70c15019e38a8135128a10e42df857900ce0ee2040c42f001901d628d816280e301c421d800c80e31d5c38e85b100df025c01f40678e5a1e2a01fc781001900762898638801b003400e803f00ce291c28e8379019e14ac259860a80cf00fc28e801d0c66056c006837f00de054452387f700ce1a0c261406780de00fc0ad851d0d061c7401f815b001a019a01dc51d0186092c192400d803a00fc006851d059e1c741ae82da802f18f4307400d807e0034162801d007e147438e8a470fee054403684c2801b0074523803f0a3a005c01d800d0a5600be3048c8700e9003601d801d007e1474523801700da00bc38e87df00e213cc29f839f0c12182c3fb8553096612bc006837b04921d5c0ba8b830ebe1e82038c03b003a00fc28e8a47002e15f4305846b00ea182201dc01d007e147452380170c16116c01d826d0a5500ee28e8495096611da017c01d002e00fc0178a470a3a1f7c038803b0b0101c6523851d0b5613cc3fb860b0c12108c2cb80710ec500ee01f8017003a00bc523851d0afa020401d876281031c1423380d500eb15142b7403b803a00fc00b8a470a3a15f407c8495007e005c00e8159005e291c28e87df06f608e4135806f007601c414f8423055900ee2548219190e15ba017c01d148e00fc28e8148802f0074523803f0a3a1fdc59e801d148e00fc28e87f706d618cc19d87df007600bc426801707ea19f440981b100e208f200bc03f0c661474017884d002e0072017c03f05960074523851d0fee0da41b583430c660d1419d831706ba1f7c24880f90c1611bc017876280e301c45c184bf0e1d01c65c18752807700fc165801d0a3a0da41b583430c660d1419d835d0fbe01d401d884d002e0fd440986730785005e52387f7002d00ee52387f7062e124407c803b0ec5015e29187de80771fdc017c7d9083e1ecc1dc80c500ae1d743c7872705ee1a043448433072621d433287e9065600bc1f28071055a00ec22880fb021604f203ac46f0101007600e87e280db12340ea401d803a00fc3ef806d00ea0b0c06081170201029628f8b8e80eb01b400e803f0a3a1f7c03a80f5014a2044036803f0a3a0de208bc51d0a46092455784950a5615cc5ca40f58a3a085415d40758a3a054c192826300ea0de2036c06d007e18cc0a8833b003a14743ef8269014b0b243d983b9028d01b601f8633003a14743ef806d04d201d629182c908061e22036c03f0a3a007419d8151068a18cc1a1811700ea09a416483b902b61f7c2918555090e1b9437588810d9a01b4262845107b217ec2c985dd069d01d613482c9155e1d340ad83b900822abc3ef8555090e1b9444080a504be17ec228810500ea03d41e0869b0b3d029638a80a50e31097e2f083b6845f056c0594117807e18cc28e801d022e09a20a3c5e105fe0e2a08bc7df007e007408b842b028d05ae3358104828f0b240a8849115920cec3dc878f0bc20afa08bc2cf059205442488ac906761c6442285e10715041e265845907de0fdc077844e819f0de41bb81471379030e28e82650b0216ac14e40b3859e2a1a052c849123d00763f18757003a1f7c01f81750ab614742fe8a530dfa1b5c27982fd08d215cc052857d04ca1eca052c55b02ea17f437e82fd06761eca00ec75701661f7c01f851d014a054408b87890aaa14a40bb8137064217f437783250dae19ec124861f17ae0d1c2cd8595020e08bc00e40a58fbe15540598529007e) (ReplayFast.packedGroup 6 0x75c00641b78c3a00320dac2dd0019069e23c800c8347105c00641a1968e00320c9c337001901a6034800c831f096c0064035806a00320c6c95b0019018e031800c83170f5c0064189918a00320c2c5670019060e1ff800c830326ec006417f93d200320bec9c9001905e663f800c82ef05f400641758cc600320b3c3a90019058e5b2800c82bb2784006415b975a00320aacb110019053e477800c829320a40064147947e00320a0c9d5001904fe2b0800c8247157c006411f89d2003208ec4e30019044e0c1800c821f062400641038ad2003207dc565001903d61c6800c81e3139400640eb89ce0032072c4eb00190386276800c81bf064c00640d187060032061c387001902fe29d800c815b11142c3850e815314742658362814b0fbc0b34037801a0474161803680bb003426484eb024a26ea02dc8270019015e00684c9103214d406a403f801a0d7c3bb403b8ab20c4c4d94017867600ea006c0bf00ae02a43ef80170f8a1f6400680a50f1202b438e80130eae05dc08984ab0db9003602b87d9001a16f43ef879f015a1c7404b8789007e1d5c02e851509ed00fe29483b501a1005e00b800d0b7a1f7c05f805b042610ec185871d181610e437e88d50186037c01187fb007d037e3cf800d00b602fc0728016818f0b1405c808506a62fea061c425002d02fe02b87d9002e1cc43cc40ad8876005a02ec017084a015c3ec843b087203d438e4057885e005a028c1551249013606f861e808f0fa449b402f88de21ba00bc02f001a03ac05480170fc611bc0264017802e011c3ec404d845218f415b4047843600bc05483a3008e1e243ef8529001a16f42ed86ef115600bc0ac80a90226295c30b879e808f015c023802f001a005c10980a90fbe014429180a9005e01740268159001a16f42ed866f12be1b8c17b817110ea1ecc3ab82cf04c6188c18b892d03c6057202ec15900260b143b2863b037d01460ac874f0f2e2404063404d82b21d443d682cf018d011e00682330fbd00be0068739002f005c017809d00a21e2200bc02f0fbe1554006804d0a52005c4c8830b0f8900be0178017808e1cc400b4047809a1f7c294800d002e025c05685550642038402e83ad015a01343ef85550a52003406187df0642011c3c440ad80ba0eb43f1405d80ba1f7c0548017015a02fc2aa800d009a14a407080930f9e22ca070c78505fe264202ec7df0152005c05680bf0aaa0134294800d00ba030e2288a9680bb02b402e8788817f025c0a340ad809a1f7c19080bf0225011e05481e1013e230c203818503f60e04056854f044e099c02340ad81521a6c2b685f506090176054809f116606140f081fb00b9005e00b804d0fbe1554294813e814b0af42f9405d8152101c05280e1044d005e05480ad028e030c38e8017009a003456286e310ea02a4061809f075a1eb4184805d0df21f04349808b119e040c003829903f611f41828c5505d20db4224882281870af4597808b041a18ec0814017809a003456286e3015202fc00b80c2817f05243f140ad8fbe0134006852903d226fa028c04d0fbe14a4006893f137d01360268756802f18ec2338bb5002d01360ad804d101600343ef80bf0a4601442aa816280a31f7c00680bf0a4602a402d80fb0fa6119c04289c1012a001c398817f00a21ec417b80ad058e06da056c66f0f390146054800d015a25a40fd847d0c3215ac174811f04ba0ce42e68051008d02fe0ac82cf0066036404b8731015200343ef8523029e177c05f8baf01e216d40d28c190d2a1c2431183170dbd02fe00685df0fbe0b3c05482630622293437b83c510f202fc087853c809b003402687df0a4605042aa8175024626440bc809d16c21e120bcc30b0dcd048e00685f90b921f7c2aa85230b7a02a44df88d5072215d433b88c3024505d63ef81410aaa148c006804d02c50506017804d82821f7c05486bb028e0134244415b8c5e056c04b87890fbe00bc2aa800d12b2058e65587c482b718bc3ef89590e62025c0a78555015200344c8831105fe1d2c3c28677175d031e31d80c6829f003402689be829318ec181404d809a1b8a061c0c30f59013600685bd0fc618ec39f846710de01320a3c7970c76119c5da8b350c1d05063ef85550a4604fe00685bd034104f6315802282471c741ab8786822f1e2407ec0cb0f8903ee343878681e306e42da40a9801a02a4075c5bd0d5502a600687df0e1602a2061c7c110ea0cb41c781a2815303ec075800d0b7a1f7c15087e3005e03c406180a90fb20eb43ac82c9046902a63ab802f018602a410d40f181e21e6407dc7570d0e030a07bc6b506f903c63ef800d00ae1b02071c23f0b0d035615185010de6090c2c340d18a5230ea054c093054a20e2040c39911b621d419686150df2103420d403f836a1d62017c00d00b61f12008c48d0996125c2c0400d801a10ec00880810fbe02a400680d1005e1c7404982cb08aa16740b888cf053100be008835d01021de4006802f0e2208d4218402f805e0204008835d0ef2024c369803e81a30034040842f015e03da040c00d08760202038c07104ce035430f408181521f7c040878902ee14a400585db0dca24541ac4081810203ec38e80a90bf200bc008800d0fbe03f43a7826301a21ecc19d86231132050c07181f712d20a24170818d01e21a6c11140d18152)))) (q (q (q (ReplayFast.packedGroup 6 0x1bf400e84510cae180200ec00102b214740a48211098216bc3198495003a015203ec00100f3056428e82cf04d20302030c037004a0034030807580c61f8a030c26509e607dc107814100c203d4089811080c307dc2828001043e050439980a90735013e3f18025006e018c000821f015a164438088ab08721bd43d040258fc600dc006802500c202f40278079060201d418a864e80eb000427981f700ba06d40fb800109e601741578075030206fc46982f5078501761f7833506062fea027c00109e607dc10f820f058e0174156831d0e620fbc26580f908b2041c227804f022a0fa41d24061806e0a34006802500c201f400084390f3e1f1c3da83190e6101f6012800b09e601743e283010122176c372888100fa04ac3ab407d84ca13cc00081f701ce01f4157811191a62b0a02ec1f7041e0504163867710f60c72012c4f30002009403c805d02b21cc40658110830f1b8c0aec4930f6504a607c84590981044618a83110602193a065c51d04ca0cec2f6405d80ba0c44056c73100010176012800b00f20c042ed86e30dca220437788ab00ba0c5432b865080bb01e400081f704ca0cec23e805d00fa0e6c15780a998e6142202ec02509e600040fb8265067611f403e82af00ba234c0b885b904e20a3a03ec5530e6a180a02ec4f303ee0abc43d805c80f707dc2858b790a0901e600081d703e6066c47d402589e600040fb82cf041e05041638263063a07bc0f383ef099600b40de81b90b7218cc02a8899000e01f403d84990251003600680250fc600dc01f80638b961d5a01fc001043e0442012c7e30002003404b8789007e16f42eb81f700f202a408883010f8a32ac2a985db055e1b9444088bd064e05dc2dc8063004902a612d824b036901e601f8001001a025c3c485bd00c2044418085db0dca2204100873080c31e2400080c303ba075c39a87c502e202440db403f8fc6003401b803f061e177c2de8001058a175c042809500f2154c4d989910dee144446d806080f30004187801304b60c0419040718002031c00985cb0edd00fe01f8553001a00040638037002607dc03887310622264418080c30496061a038c013094201e41888991084a08aa01fc00d0002031c009825b06020e6c0fb82af0dba00dc4df86ef115622f4042815d015900de4058000801b16f4000800d0eae0ce43cf883b04e6202a006c5bd0f3e000404b821f0f121f5c139883b0dc614b44df400180e20034000871d04a21e6406587c5164600e433a8363029d000638e803f0f12032c3e280370876000201bc71d00e2003401f878901961f143bb825b0876040c09f80a9078500061468071006e003405481510a3a0a7c17b877703ae00041e18329079200540508153098d0bde12d877682ef0fbc4698177038607cc22283c2801b1c74006877708760bfa0f5c1f70b52053c0f5400d8e3a01c43f1825101961f1401b87570eee172c0064251866e1c720f5c03903d6094417b41c1807207040bb8283038607cc22289b10e8d07060fb82bb055e175c4698007050a0972056c5d703ee001c0e081c3015905760ae81710c4d01c603887e306620cf216dcb23056d03f607e82da867b18bc17fc25b0496086409183c281fb0aec01c84050c1901c638e879f06620cf403882ff01fa0cde01f878885ff0bfc38e4071867a0cc43cf871d05fe05c40cc82c7066e01c43c4433d8e3a1e7c2e185df067a0bfc0b8803f0f1209cc3458a58867b177c38e879f0b860bfc0cc82c70f121d5c139865106731b8c56242ff83ae1dda07ec17114b22124372830f001603f417f83010bb50bfe005830f02e2296407e868110ea07dc0ee84f10b960e9a07ec8490dca192437e81f7041e050408982ff11a6180c2ed84510a5a05243bb871e80e30a34168827300e20c041df80fd0e3501c6005851d00e20c041888963051d0cde0ee824b058e07dc0da80f1030212b428d879101550cc641883bd131d0cbe2bf817e81eb083c0fb81fd023e151407a857086570c3c190c55913210c7608f819303010c0e2fb825e860314bc1b84057823e03942888636801b096c02b8103027e0f0c418824a8007000c00642ff8bce003217ecb19001902c6058800c80ef01dc00642f9863a003217bc33d00190bd63bd800c85df0e5400642eb85d60032126c24d00190bb6270800c85cf0b9c00641c7838e0032088c1110019046e08d800c85d3129c00641eb83d60032172c36f00190b861c2800c85bb100400642db8d7e00320e0c1c10019066e0cd800c858f102c006415782ae003215fc4a300190aee58e800c8333066400640d781ae003215bc43500190abe35b800c855b19140064187830e0032155c58900190a961ee800c83e707cc00642a1897a003214cc4db0019026604c800c84d70cc4006419d833a003212fc2af0019076e0ed800c84bb0aac006425b9032003212bc43f0019094617a800c84830904006424f9082003201cc0390019092e1b9800c847f095c006423d905e003211ac4ef001908ce24f800c844f0f6c006422385da00320cac1950019087e4e3800c84371fb400642198e26003210aca4b0019083e29b800c841b1c8c00641fd8b4600320fbc4c900190116022800c83d31a6400641d383a600320f1c2ef00190786358800c83bb14d400641d78d2e00320eac6c300190736535800c837f) (ReplayFast.packedGroup 6 0x1bbc37688650d5a1d5c3cf80010fb21f1421b8091042e067c42183230fae137402f83a081530ee43ab879f09061b8c43a81dd00021f640fb84f103f101d63c4808700ee01d400e81530a3a13cc06580b1015202ca058c1f70a3612b409f80b08167054c28e84c102a6147424a816b0c3e18cc19240b18f2202b2043c79f00ee0ee4043878904e60c0425240878002021c39c40a988ba11b2043c077010e1e243f180010e92172c20f805d0eb9021e03b83b9003a1e243f1808700ba00043ec81c9014b2b14484408782a60d74012804d8052003c133892d009901de03b80010c4901fe0b185590cc21f9c3db852d0cd901de027807700020aa203ec4f303ee12441cc80b1082101860ee839907e60182005c1dd03ee0754151800b021e146c112811e80ab0b240a3817500a901be5918039190e00e412b806e80f70344070407189e6144c060405d801a002a02ac27f02ce001a00fc0010fb2007c3e2404f80022cf201fc0df03f9009600087d8803b00043c0401988a200a453487b6801b07dc0ee80d4801717540fb81dd0732199c0f04001801600e4006805d003a000400c401d83d6002a000c00b00720034000805d0bae00740fb8055007e013c1cd8471004a0a0c14083c30246146c2a885f10a1d009600584710072000402e85d7003a07dc12e814f0786060c28d85510a1e05840e28207069604842e84001800207dc0128508807f01543e8800b001a013c038880d00aa00fc3e2812b08a501c6006800100e20096141802480e30154000800d018e0b1401f800b00ba175c0278301101a09740a78085012a060c0038171038631443c485bd0bb61bbc45584250e8a1ee2027c00b001a013c02ec5d7007200041f7874704ba00961428bfa801b002c00081f7001a13cc01281b305de04a407c805d028a041c0a6406783ee048c092402580aa009441a404f807218340aa804e80c307dc030404f81f60f0a012c001001607dc00684f3004a025401c8509009e11c41e181230a3615440b688fa809f2efc0aa8180804b0fb424b805d0e62021402786b8801b000404b800c8033053c258400d8016003417f806707360064180801d07f61e2402483668033000404a808503ee083c012814f03fa07a400c80f0804b083c00083c1000e08d40dc81130049019e000800b010a119c01c81f70baa0fb428487310a960a1c258814f0916113c027c415016e03ba006c725001600e400081f70baa142404a8341001a07dc00580390a1209c4197801d07f61f4402485310ead0036005800d0072083c2e781e3176a004612b83c2801b002c000800d164600440ac804b82520bba008c00b001a13cc008804b164600e40fb80550736013c07d812307860fbc22f8407023a018628584d100f5013e005803903ee013a02ac00b0186077410c822303be0f0a027c60718ce0494430404b80162c8c279801d007200040fb821f041e0504033839b03c6142c025850507ce090c39b851b0c6601541e184990b010046005800d16460004027806101f6048c1e184970022021439886b9068a03ba030c00b00721822027c00d001607dc01c8001164613cc02e826d021500360058039048e0034005801d00020fec02780610ede016c3e68049062a14c2030c32f009e002c180800d0b7a007401c800107f607dc1f6850904e2016c3e880490bb61b8c37788ab112e1d440848752809f0034005807102461c941078001012e00e40fb85d50a1201841458113009d01c610781f703fa07a4078801900c30214000404f8e6606e4012c58704722952006c00b003a00e400083fb049e091c00687cd009200943b782df0a6100960058039048e003400e800103ee087c107814104c20e6c01280fb024618141f3873100961cdc496817903ee083c0a0801d001600e40768969046a038c171402583ee083c0a08039000207a430680f108be001c0c080b3051203a2006c00107da0254006401d80160704005803700020074012807f03ee03f406b80370576096c1dc83010fa2176c37788650eae08b43e24037901a09aa012c00b057600e4258801d0016173c15b401d801607dc07e82db0e7a0aec12d80d70602023c15d81f7055e000408d88fa801b07dc2ea81908017003400e8025009e00dc030803f07c21f1412a800b053613cc03882d705020d2c132807d0bb6251437788650cf61c1c08680630eca0164043840f09f501f60fb85110602096c0eb82e30b2e05842474061803a013c01b803f00c201c600580710eca1f04241884b141d01c62e580a90ea60c0435e817103ad01860278025003a0034279800103ee0a04052834b04ca1424321829f0b02126c10480b50d9d013e012801d007e00340008097009e1e243e287b30eae14bc2c5404f89e607dc14080a504ca16e40bb82eb055e040c1e14025803a0034000815f0fc600740128071006d009600e800d006e000436e80c7004a1094589402582a2009401f830100021b7400585db0dde22ac44587b2804b0004162825b03ae08741ba80c90df50076012803700ea1f8c027801d00c200dc0128001043e02f418a800b00fa0a42060c1bd041901f632488490dfa1b9430985db0a5a1ed200ec00d009e018401b802500fa00743f140ad89a60774055401d861e007418080a9861e002c2e585590cda1d4a00ec25b03ae154c0b8857b0c92)) (q (ReplayFast.packedGroup 6 0x14014802b013e022c17e804880a3137c12988de809f0a840e840498116030c461818905c2011e1898056805705fc2288017802e1e22014c3ed05ea092c28e8491091a208c1e18633063d005e0008311002e1b42013c001002f1bf446a8768801f1c943f18017000a1e0404b8095001e0b1402e85d9017222f4028400f8002021404a82bf043e030c22a800f004e2f9437285eb007d009e24683ed0e9e001c120875304ca097a007c001010a11542ef800f17ca1b9444086d10bf62ebc189855303e60682007c74f000e0c4400781f300ad005e41887e3000a005c013843101860fb40bf809f01160bf4323844308fe230c1e882150341009e21880170002027c04582fd004e10ec38b841d0e21009e06f823c802f10c400b8005004e1e24000831108aa10ec388899d0275009e0bf80c3017e0b0c00d80a102b600ac0d183d107d60eea00dc2b501760cfc0a884470939005e2188005002e1e24000831108761c5c38885210cdd005e00b817f0186001422a80bf0036059c24680a100e622ec223847f0092086c18984df0f1205c456c40178002001422a82d10036009c00b84de804f000424680bf02fe00141638049047a064c23f85ad092e22ec2318bc106da014c2c285c48037001400d800f0f11006e00085df017e030c0028455058e03842a985fb002f1bf446a8894801f080438088ab0dea1e7a002c00500b61f8c0238005002e019c0008047000a005c290815306ba1cc401482c50fb21e240078be50492187c3778027016a19ec00d40298f3e011c0028017004b10740004017804a00a400b8001112a1b9444086130f65005e00b8756805300940a980010aea156428c85bf112a0cac2d286eb0e1e1bc2012c00102a60d740ab87310e9e1d6c02680290ea602cc35784190ea1001602a800500020094027841d0e2d013e04e8b50804b001404e804f004901c660f800080ab01543f140678b961e2202ac0470f120154000830f00c316fc28c855910aa16843274055967a030c0fa82e10136101a023c04700b6015202ec2c511e90156023842f00aa1cc43fe405580aa01740e787310e921e3202ec05d043e1f6202ec0010a3215642df875b0e9e0c3c39a855c80ab00040a581570e621e343ad852100aa185c3db899904ea193a02ac00102ae1cc43ad841d0f45011e2178046809f02fc02a4047808e1f62024c2c7017e040c03d4047813a1f8c061843b0f1220c40448bbf04821c6406780ff18ed00fe0008783083a1d3a002c2bd01510006002804f00021f643c08661047e07e2012c8b70e2100765b687848017147426580f9109a0f2a002c01d000200143ec800b009206cc00f8025086e1c7401f83c2804b06cc03380ad09fa009201fc1b309e600e422d80f909821a442dd40258a3602ac06981c680170074002800b002200e40fb80d7007e03ec091804909e606cc0388025041601740308007033a0f0c22d80f90b02217408c804680c300e45b8814e80bb037c0fb827d0ed50096012886e80930014000801d0e72004631d8229003e0042005c01d000a002c0d982e4803f00e407d880e8017000439c801d000a007c005830107720bb4047400b80c21c740ac800b0002086402e8763001a18ec000804905da029437186ef115601d437a878480eb236c0798277065a178c17d85170c2a0b642b9848503e213040e3841280c300045a840498f1a1d6c02482730a61007e00e8005001a18ec0058001077200e40fb820f03c6007c0ac8261059e01840c781b102460564006863b00ea01f417d81ed0cde14b420f83c3096a1fa203ec7850f6a0c34296866e80eb00e4000878d00921f9c21183c30f6e14b40ec832d137e0e6c371840d01b5018600081f7032a00cc022c0d9014d007e00e800500021c741f1871d0c76002c21b801e804b116c0a7401f8002083c1dc81f70f461dcc34084c301aa0204412400d8c7600e4354400b80021ce431d82b6800b1f8c0008075001a007c3ec804508ae00142ac8313083e1f6c00583010aba170c3814005803e01d40068005008a00043ec84f303ee009403087030602163c3d9406184ca09ec0498083000e080c182402580ea0004006801f0fb213cc0fb81dd004a0a94265806103f1011603a80af000b007c0008075001a1f641d785c3008a115c00283130ab2157429788b702c9011603a801d001a007c05880010fb2011400286b3001618fa002c0010fb218fc000819d004a0014051404580021f6431f80010fb2011400586b2808b07740a9851d09e607dc012827d054a112c26580f908ba04141e540258466040c0ee81f70332064c0ce84f3000e0f0c2658b70803f01d4000820f01be007c1668227010606e4003819d0089007e000801d00ea00343ec803f041e07dc06f811f079a107c27c801f0786140431f401f80021f6427984cb07e60b7403e863e801b1f8c00f80750002084c01287d90866107c05b87c70f96043c0064025800201d400f8087004a0c4c3ec84570da21bf446a85bd0975009601283a308ae00043ab852f152e154c119863e816f10cc20f87c703aa1f2a006c00d03c1021e043807481630b4c054c1751169021e00080af1679007e03a820f00aa007a03ac78900ea1f8c3cf8311004a219c22b864c80ef1f643be80dd0dca04dc3a84075803a01dc043878900ea02a418083b90bb6) (ReplayFast.packedGroup 6 0x44007800d0f02010c24880150fc600043c485190b7e061c2ed40158012123454080e70119004e007878080231f64007c009012e002400085bf001a1cc4007852104b21e24048858b0cde120c4a286e30dde04b4099887910ca0d241188bcd0665003e3ab8009000200343c48091112a1bbc3988865052a14642df86e310f219bc2c5821f0fae003c12a8707128a08c4086806b0665003e0048001043e003c0088519001a1e2404887d70c9e119c04c8013062900460018009000214643c4854300221d943d6821f0279004600480010e62003410288950dde22ac3728789052e05c428c864f0b42021404a82fd0022267432d81d308a2154c0a480eb0a821f5c0098003001200043c485190a861e7a009c4290045003e0048097000216fc00985210032003c129800d026a0c1c4a2400f8032004c00a800d003610e4095878b001e002200dc12b0f2d006600080130a4216fc00682590f12024444a89450dde04bc09c88ab0cfe19ec00c8173141e13ec0d4803c8033005401b87e28027004c3ab4017815e002200ac009000216fc28c873108aa003409a830b112a25142ae86e30b1a1102009c0090872087c3eb400b818a002659e871d0002003400b8009060e04c400587ef002a1dda004c7990012002c0098026802f0274005401385c2230a008c0610001003600187c480171c740018116800b00041e085d28007007402d800b001200740af8001001600740ac80090a3a000c1ce8013002e150400c80050cbe12442468411102616cc2d783f30786063c2a2867c800b056428e800300220b6c006830d009608ec002401980021e2c3cb87830e9e00e417985730cfa10b200bc00b001201e400e40138002002c00e8009000600b400b854100c600043b486e300260cec0ae4013802e1e7c00087690dd61b3437288810dde22ac0ac851d04e60064009831108661f64147812902e2064c15683c28033000428c81590a3a0d7419287310492187c24a852b0ae60bcc2cc801b07b2006449b4017800214642df8003073a005c015833b0c6600a403f401780020b3c0e781590a3a000c1ce80170a9a098c188837d0c6619bc0148100805b01e401f402b859e000c0ac851d13d60df45578495078d00a632f822e804f00041ce88af0cbe0d9200ec0030c5d006e0a5835d009a1cc43ad40178002098c16382cf0296188c319802d0082079434782208027000c3eb40118c821fc2005c7430007000c0058010800b000428c87a304e61d6c0d580048017002c02d800b000600e400b8013058a002459182db02a20b54314801d00360a4c16280b9054e090c158401b8006030c223801b093500760a180f680370b1401c83ed003609345fd400f857e030c0074017802e000c004806f05b61e24186842f0002146433787a2802f002c00180c3043e0afc0ef873100120b6c01f830d029e069a007c2bb030a0b9c47d400b8f321c745a883ad0005002625b8000800b13ec33c889680071f8c00080090006025c00b800b0e5200040078245012e156400287d908ae0c4c28c855c802f002400180010596001428c80170eae09bc1898474802f00040ed815704920c4c49940038012005c000801d0a3216fc00785db0dca057c00280030fb21df401f40038002003c0ac8005017e0b3c001400b801e14740ac800509221234260881300162af200ec00f02be000410f85190b7e176c371887909e9005e004800f02b2001400b801c800700cc0018044803b000444a86e5110200ec0ab80270c2e1f643be801c804f00042ef80770e9e0c243c1401780020afc06183fb001e001444a86e5110200ec17c82e10622015c368819b08a2234c0a440098012005c01380010fb21fac0028457001e220426f870d024e2ac2013c0170012001400085190aea0d744df86e30dca236c440803b03322cbc0138b6d086e18d41558718804f00042ba87a305e601c43ad82e90f6d005e0078017001200143ec800108ae147444a86e511021df438687150f0a108419d826500da1e3a00bc027002e0012013c009000a115c3ec40098002003c00280c3049600a4394839f001201a401a8511004e00ac232803108a2030c04f808b05fa0a642ae403186260a841e1402b8a3a01a412580c3029229bc46185b30b6e16bc1f88189013e068401583d507660194263402b800215242a2816f05aa15f41a181ca804f00040138029073e003c0048069006a14440618005005611442ba804f0ab20142015c00f001200140a485b30091009e004801580d21d5a004c00100520e7c007824b000a009c015800908a2119400a8311026e2674372401580020f0c3088be50dca220438684df0f0a0bac19d896903fe0b8a004c00f0a3a092c0618005029229bc2d985af07e202840048015089a0ecc072863307be242c2be402b800200a41cf800f004e001401584510f120c4436886fd11aa04da015c24b018605242d983f10142002400a83b307be0f0c02382ea804f0004014839f000a009c01583a7001e119428e824b018602fc0c583b1006212bc319852b078615140be402b8002030c0a485b307e202840ca80150e9e0f4c07283110c9e154c2d0865a804f0004014839f000a177c01584510f120c4401385fe805700042ba85df018605242d983f1014200240ca801507661d3c1e980e507b20c445164029801e))) (q (q (ReplayFast.packedGroup 4 0xbe000804b0056133402480068047009c01685db0dca220400e870d0f650086024848111d5005e429870c802b005c000c02d004e003401b85db0dc61bbc43c88651156008412a8001060e0a541b08945021a1e240cb8014800300340108255002600dc00081b30072009c01685db0dd61b34377886508de00bc30383510aa60d844a285950b360434018803c80430004008c00d002600dc0d982b680030034013802d0bb61bbc45588650dc621e401b87890122004412a8707128a04340008197052a00562c5804f066500060088789001a009c01685db0dde004c02c8757004e0034009802d0bb61b8c37586cd0f12004437788650e0e024412a89450066043418b8255006e00840208559100e1eb40bd8491091a000413285c5007a20aa008c027005a176c3c486e5002a00443f1401580660052004c2b9001100463be80108043008c004400b80160082000c1ad0001013e1188000809b1364004404b81060022024c0930011011e0e58000808b0024299800080872254000404180161354000400f801e05a201fc1af001100f6005805e8077063400440378086004201ac237000100ce20f8010806315dc000402d8b7e0002015c2cd001100a60668008804f1464000401d88ae0042001c0030f61006e16080088033000c3e940158fb6) (ReplayFast.packedGroup 3 0xd8418b803700021d5c025802b004200043ab802b0076002e3cf800d006e000c00a830704aa004c00481b30072010c377886506c20c5c03687af00661ee2004c0150006010c37288810fc6007426f40038022009c0178015000200b4001803700861bbc432867b0012008c3b287c104b20bc4012831b06c2251414a87ad09720c5c00d827909020acc329803f034a19040054009800600dc0178001033209ec1a68009008e01340fd81cc8007009c01780150002066400c801d002e000c34e80310052154c0da8103027e00cc3ed8a97092e12345724017803a00b400b4031833209ec34e804d0036153c0fd80350399)) (q (ReplayFast.packedGroup 1 0xd8418b806d0022073c00b800b003609e40248481008a0014159800f000d005e0d9801f04f60a7412b81ba8023000c0068255002a0c1c02186ef10ca) (ReplayFast.packedGroup 0 0x30002002401c8015001a00dc12a83070086004c37781b310ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482640 : (runProg 6 (evenMask 217) (s2482640,get4 s2482640 0) p2482640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h33 h44 h58 h64 h74 h94 h120 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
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
  have u56 := (R (R u33 Z4095 33) u120 120)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have good : Claims4 f s2482640 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4140,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1060,(R u74 Z2150 74),(R Z3183 u58 58)⟩,⟨(R u74 Z467 74),(R u121 Z1274 121),Z2380,Z3563⟩,⟨Z687,Z1511,Z2636,Z3879⟩,⟨Z892,Z1749,Z2850,Z4016⟩⟩,⟨⟨(R (R Z163 u2 2) u3 3),(R Z1123 u94 94),(R u44 Z2227 44),Z3245⟩,⟨(R u74 Z487 74),(R Z1364 u28 28),Z2435,Z3614⟩,⟨(R u71 Z746 71),Z1558,(R u60 Z2656 60),Z3951⟩,⟨Z912,(R (R Z1841 u34 34) u35 35),(R u57 Z2925 57),Z4038⟩⟩,⟨⟨Z287,(R u71 Z1172 71),(R u101 Z2307 101),(R (R Z3315 u120 120) u124 124)⟩,⟨(R Z541 u67 67),Z1423,(R Z2484 u108 108),Z3776⟩,⟨Z788,Z1586,(R (R Z2698 u120 120) u124 124),Z3972⟩,⟨Z954,(R u101 Z1901 101),(R u60 (R u57 Z3002 57) 60),Z4063⟩⟩,⟨⟨(R u7 Z344 7),Z1213,Z2362,Z3390⟩,⟨Z629,(R Z1494 u94 94),Z2577,Z3854⟩,⟨(R u65 Z843 65),(R (R Z1628 u28 28) u64 64),Z2786,Z3993⟩,⟨Z1011,Z2050,(R u57 Z3112 57),(R u33 Z4093 33)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4146,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1072 u69 69),Z2170,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u74 Z473 74),(R u121 Z1280 121),(R (R Z2404 u39 39) u45 45),Z3569⟩,⟨(R u7 Z707 7),Z1515,Z2643,Z3883⟩,⟨Z899,Z1753,(R (R Z2857 u103 103) u120 120),(R u33 Z4020 33)⟩⟩,⟨⟨Z182,(R Z1128 u94 94),(R u60 (R u44 Z2231 44) 60),Z3258⟩,⟨Z493,Z1375,(R u44 Z2446 44),Z3619⟩,⟨Z754,Z1563,(R u60 Z2662 60),Z3955⟩,⟨Z924,Z1851,(R u121 Z2937 121),Z4044⟩⟩,⟨⟨(R Z296 u69 69),Z1182,(R u101 Z2317 101),Z3333⟩,⟨(R u74 Z573 74),Z1431,(R u121 Z2516 121),Z3784⟩,⟨Z795,Z1591,(R u101 Z2736 101),Z3978⟩,⟨(R Z966 u67 67),(R u101 Z1934 101),(R u57 Z3012 57),Z4070⟩⟩,⟨⟨(R u71 Z367 71),Z1225,Z2368,Z3472⟩,⟨Z637,(R Z1498 u94 94),(R Z2591 u122 122),Z3861⟩,⟨(R u65 Z851 65),Z1637,Z2798,Z3999⟩,⟨Z1019,(R (R Z2060 u103 103) u120 120),(R u121 Z3136 121),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4152,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1094,(R Z2217 u108 108),Z3211⟩,⟨(R u74 Z479 74),(R (R (R Z1311 u10 10) u28 28) u58 58),Z2414,Z3575⟩,⟨(R u7 Z723 7),Z1519,Z2647,Z3940⟩,⟨Z904,(R Z1760 u97 97),(R u56 Z2872 56),Z4027⟩⟩,⟨⟨Z186,(R u7 Z1149 7),(R u44 Z2236 44),Z3262⟩,⟨Z522,Z1388,Z2464,Z3708⟩,⟨Z770,Z1569,(R u56 Z2666 56),Z3961⟩,⟨(R (R Z940 u3 3) u17 17),(R Z1865 u108 108),(R u121 Z2941 121),Z4050⟩⟩,⟨⟨(R u71 Z321 71),Z1193,Z2329,Z3341⟩,⟨Z578,(R Z1444 u124 124),(R u121 Z2529 121),Z3823⟩,⟨Z799,Z1597,Z2748,Z3982⟩,⟨Z971,(R u101 Z1939 101),(R u121 Z3037 121),Z4074⟩⟩,⟨⟨Z386,Z1235,Z2372,Z3501⟩,⟨(R Z647 u69 69),Z1503,(R (R Z2615 u35 35) u49 49),Z3866⟩,⟨Z864,Z1650,(R Z2803 u120 120),(R u33 Z4003 33)⟩,⟨Z1023,(R u121 Z2100 121),(R u121 Z3143 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4160,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1108,(R Z2221 u108 108),(R Z3233 u64 64)⟩,⟨(R u74 Z483 74),(R (R Z1336 u94 94) u122 122),Z2424,Z3591⟩,⟨(R u71 Z739 71),Z1554,(R u60 (R u56 Z2652 56) 60),Z3944⟩,⟨Z908,Z1799,(R (R u56 Z2884 56) u64 64),Z4033⟩⟩,⟨⟨(R Z190 u67 67),(R u71 Z1165 71),(R u60 (R u44 Z2240 44) 60),Z3300⟩,⟨Z529,Z1392,Z2476,Z3756⟩,⟨Z778,Z1582,Z2683,Z3965⟩,⟨Z947,(R Z1869 u108 108),(R (R u121 Z2945 121) u122 122),Z4057⟩⟩,⟨⟨(R u7 Z339 7),(R u56 Z1200 56),Z2356,Z3384⟩,⟨(R Z597 u108 108),Z1469,(R (R Z2563 u49 49) u58 58),Z3829⟩,⟨Z803,Z1604,(R u56 Z2768 56),Z3987⟩,⟨Z999,Z2011,(R u121 Z3041 121),(R u33 Z4085 33)⟩⟩,⟨⟨(R u65 Z424 65),(R u121 Z1265 121),Z2376,Z3512⟩,⟨Z668,Z1507,Z2626,Z3874⟩,⟨Z882,(R Z1655 u94 94),(R u56 Z2815 56),Z4010⟩,⟨Z1053,(R Z2112 u97 97),Z3158,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4141,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1064,(R u74 Z2152 74),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u74 Z469 74),(R u121 Z1276 121),Z2381,Z3564⟩,⟨(R u74 Z696 74),Z1512,Z2639,Z3880⟩,⟨Z894,Z1750,(R (R Z2853 u103 103) u120 120),Z4017⟩⟩,⟨⟨Z179,(R Z1124 u94 94),(R u44 Z2228 44),Z3246⟩,⟨(R u74 Z488 74),(R Z1365 u28 28),(R u44 Z2436 44),Z3615⟩,⟨(R u71 Z748 71),Z1559,(R u60 (R u56 Z2658 56) 60),Z3952⟩,⟨Z916,Z1845,(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58),Z4041⟩⟩,⟨⟨Z290,(R u71 Z1174 71),(R u101 Z2310 101),(R (R Z3316 u120 120) u124 124)⟩,⟨(R Z545 u67 67),Z1425,Z2485,Z3778⟩,⟨Z790,Z1588,(R (R Z2699 u120 120) u124 124),Z3973⟩,⟨Z958,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u60 (R u57 Z3003 57) 60),Z4064⟩⟩,⟨⟨(R u71 Z363 71),Z1219,Z2365,Z3428⟩,⟨Z631,(R Z1495 u94 94),Z2579,Z3858⟩,⟨(R u65 Z845 65),(R (R Z1629 u28 28) u64 64),Z2788,Z3994⟩,⟨Z1012,Z2052,(R u57 Z3118 57),(R u33 Z4099 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4147,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1073 u69 69),(R (R Z2196 u35 35) u41 41),(R (R Z3207 u94 94) u122 122)⟩,⟨(R u74 Z476 74),Z1282,Z2409,Z3570⟩,⟨(R u7 Z710 7),Z1516,Z2644,Z3884⟩,⟨Z901,Z1754,(R u56 Z2860 56),Z4022⟩⟩,⟨⟨Z183,(R u7 Z1141 7),(R u60 (R u44 Z2233 44) 60),Z3259⟩,⟨Z503,Z1378,(R u44 Z2448 44),Z3620⟩,⟨Z758,Z1564,Z2663,Z3958⟩,⟨Z926,Z1854,(R u121 Z2938 121),Z4045⟩⟩,⟨⟨(R Z298 u69 69),(R u56 Z1186 56),(R u101 Z2320 101),Z3335⟩,⟨(R u74 Z574 74),Z1432,(R u121 Z2519 121),Z3787⟩,⟨Z796,Z1592,(R u101 Z2738 101),Z3979⟩,⟨(R Z968 u67 67),(R u101 Z1936 101),(R u57 Z3014 57),Z4071⟩⟩,⟨⟨(R u71 Z368 71),(R Z1231 u120 120),Z2369,Z3489⟩,⟨Z641,Z1499,(R Z2592 u122 122),Z3862⟩,⟨(R u65 Z853 65),Z1638,Z2799,Z4000⟩,⟨Z1020,(R (R Z2061 u103 103) u120 120),(R u121 Z3137 121),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4153,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1097,(R Z2218 u108 108),Z3225⟩,⟨(R u74 Z480 74),(R (R (R Z1312 u10 10) u28 28) u58 58),Z2415,Z3577⟩,⟨(R u7 Z725 7),Z1520,(R u56 Z2648 56),Z3941⟩,⟨Z905,(R Z1761 u97 97),(R (R u56 Z2880 56) u64 64),Z4028⟩⟩,⟨⟨Z187,(R u71 Z1158 71),(R u60 (R u44 Z2237 44) 60),Z3263⟩,⟨Z523,Z1389,Z2465,Z3710⟩,⟨Z772,Z1579,(R u60 Z2667 60),Z3962⟩,⟨(R (R Z943 u3 3) u17 17),(R Z1866 u108 108),(R u121 Z2942 121),(R u33 Z4051 33)⟩⟩,⟨⟨(R u71 Z330 71),(R u56 Z1195 56),Z2341,Z3353⟩,⟨Z580,(R Z1445 u124 124),(R u121 Z2532 121),Z3826⟩,⟨Z800,Z1598,Z2753,Z3983⟩,⟨(R Z992 u28 28),(R u101 Z1940 101),(R u121 Z3038 121),Z4077⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R u57 Z1239 57),Z2373,Z3505⟩,⟨(R Z650 u69 69),Z1504,(R Z2616 u49 49),Z3867⟩,⟨Z875,Z1652,Z2806,Z4005⟩,⟨(R (R (R Z1049 u5 5) u17 17) u53 53),(R u121 Z2102 121),(R u121 Z3144 121),Z4113⟩⟩⟩,⟨⟨⟨⟨Z141,Z4161,Z141,Z141⟩,Z1112,Z2222,(R Z3234 u64 64)⟩,⟨(R u74 Z484 74),Z1341,(R Z2430 u103 103),Z3602⟩,⟨(R u71 Z740 71),Z1555,(R u56 Z2653 56),Z3945⟩,⟨Z909,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R u56 Z2885 56) u64 64),Z4034⟩⟩,⟨⟨Z247,(R u71 Z1167 71),(R u60 (R u44 Z2242 44) 60),Z3306⟩,⟨Z535,Z1393,Z2477,Z3757⟩,⟨Z780,Z1583,Z2689,(R u33 Z3966 33)⟩,⟨Z948,(R Z1870 u108 108),Z2999,Z4058⟩⟩,⟨⟨(R u7 Z341 7),(R u56 Z1202 56),Z2358,Z3385⟩,⟨Z599,Z1470,(R (R Z2564 u34 34) u49 49),Z3830⟩,⟨Z804,Z1605,Z2771,Z3990⟩,⟨Z1000,(R u56 Z2028 56),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),(R u33 Z4087 33)⟩⟩,⟨⟨(R u65 Z427 65),(R u121 Z1268 121),Z2377,Z3515⟩,⟨(R Z678 u10 10),Z1508,Z2627,Z3875⟩,⟨(R (R Z887 u2 2) u17 17),(R Z1656 u94 94),Z2824,Z4011⟩,⟨Z1054,Z2117,(R (R Z3179 u58 58) u64 64),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1067,(R u74 Z2161 74),Z3198⟩,⟨(R u74 Z470 74),(R u121 Z1277 121),Z2382,Z3566⟩,⟨(R Z702 u94 94),Z1513,Z2641,Z3881⟩,⟨Z895,Z1751,(R (R Z2855 u103 103) u120 120),Z4018⟩⟩,⟨⟨Z180,(R Z1126 u94 94),(R u60 (R u44 Z2229 44) 60),Z3247⟩,⟨(R u74 Z490 74),(R Z1366 u28 28),(R u44 Z2442 44),Z3616⟩,⟨(R u71 Z749 71),Z1560,(R u56 Z2659 56),Z3953⟩,⟨Z917,Z1847,(R u121 Z2935 121),Z4042⟩⟩,⟨⟨Z293,(R u71 Z1175 71),(R u101 Z2311 101),Z3326⟩,⟨Z546,Z1426,(R Z2486 u108 108),Z3780⟩,⟨Z791,Z1589,(R u101 Z2729 101),Z3974⟩,⟨Z961,(R u101 Z1932 101),(R u57 Z3010 57),(R u33 Z4065 33)⟩⟩,⟨⟨(R u71 Z365 71),Z1220,Z2366,Z3456⟩,⟨Z632,(R Z1496 u94 94),(R Z2588 u122 122),Z3859⟩,⟨(R u65 Z847 65),(R (R Z1631 u28 28) u64 64),Z2796,Z3997⟩,⟨Z1017,Z2055,(R (R Z3129 u45 45) u53 53),(R u33 Z4101 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4148,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1075 u69 69),Z2207,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u74 Z477 74),Z1288,Z2411,Z3572⟩,⟨(R u7 Z713 7),Z1517,Z2645,Z3886⟩,⟨Z902,Z1755,(R u56 Z2863 56),Z4025⟩⟩,⟨⟨Z184,(R u7 Z1146 7),(R u44 Z2234 44),Z3260⟩,⟨(R (R Z514 u3 3) u9 9),Z1381,Z2450,Z3658⟩,⟨Z761,Z1566,(R u60 (R u56 Z2664 56) 60),Z3959⟩,⟨Z935,Z1856,(R u121 Z2939 121),Z4048⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1187,(R u101 Z2322 101),Z3337⟩,⟨(R u74 Z575 74),Z1434,(R u121 Z2523 121),Z3789⟩,⟨Z797,Z1594,(R u101 Z2740 101),Z3980⟩,⟨(R Z969 u67 67),(R u101 Z1937 101),(R u57 Z3015 57),Z4072⟩⟩,⟨⟨(R u71 Z369 71),(R Z1232 u120 120),Z2370,Z3495⟩,⟨Z644,Z1501,(R Z2593 u122 122),Z3863⟩,⟨(R u65 Z854 65),Z1639,(R Z2800 u120 120),Z4001⟩,⟨Z1021,(R u121 Z2093 121),(R u121 Z3138 121),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4156,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1103,(R Z2219 u108 108),Z3231⟩,⟨(R u74 Z481 74),(R (R Z1313 u10 10) u58 58),Z2418,Z3579⟩,⟨(R u71 Z733 71),Z1525,(R u60 Z2649 60),Z3942⟩,⟨Z906,(R Z1762 u97 97),(R (R u56 Z2881 56) u64 64),Z4029⟩⟩,⟨⟨(R Z188 u67 67),(R u71 Z1161 71),(R u44 Z2238 44),Z3293⟩,⟨Z525,Z1390,Z2469,Z3713⟩,⟨Z774,Z1580,Z2676,Z3963⟩,⟨Z944,Z1867,(R u121 Z2943 121),Z4053⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u56 Z1197 56),Z2345,Z3372⟩,⟨(R u74 Z584 74),(R Z1446 u124 124),Z2541,Z3827⟩,⟨Z801,Z1600,(R u56 Z2764 56),Z3984⟩,⟨(R Z995 u28 28),(R u101 Z1941 101),(R u121 Z3039 121),Z4078⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R u57 Z1242 57),Z2374,Z3508⟩,⟨(R Z651 u69 69),Z1505,(R (R Z2618 u35 35) u49 49),Z3868⟩,⟨Z877,(R Z1653 u94 94),(R u56 Z2811 56),Z4008⟩,⟨Z1050,(R u121 Z2106 121),(R u121 Z3149 121),Z4132⟩⟩⟩,⟨⟨⟨⟨Z158,Z4167,Z158,Z158⟩,Z1115,(R u44 Z2224 44),(R Z3235 u64 64)⟩,⟨(R u74 Z485 74),(R Z1362 u28 28),(R Z2432 u103 103),Z3610⟩,⟨(R u71 Z742 71),Z1556,(R u56 Z2654 56),(R u33 Z3946 33)⟩,⟨Z910,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2919 57),Z4035⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u38 38),(R u71 Z1169 71),(R u60 (R u44 Z2243 44) 60),(R (R Z3311 u120 120) u124 124)⟩,⟨Z538,Z1421,(R Z2482 u108 108),Z3763⟩,⟨Z783,Z1584,(R (R Z2694 u120 120) u124 124),Z3968⟩,⟨Z950,(R u101 Z1891 101),(R u60 (R u57 Z3000 57) 60),Z4059⟩⟩,⟨⟨(R u7 Z342 7),Z1209,Z2359,Z3386⟩,⟨Z626,Z1487,(R (R (R Z2565 u34 34) u49 49) u58 58),Z3833⟩,⟨Z808,Z1606,(R (R Z2778 u38 38) u53 53),Z3991⟩,⟨Z1001,(R (R Z2033 u38 38) u39 39),Z3105,(R u33 Z4089 33)⟩⟩,⟨⟨(R u65 Z430 65),(R u121 Z1270 121),Z2378,Z3519⟩,⟨(R u74 Z679 74),Z1509,Z2630,Z3876⟩,⟨(R (R Z889 u2 2) u17 17),Z1657,Z2843,Z4012⟩,⟨Z1056,(R (R (R (R Z2142 u10 10) u34 34) u41 41) u58 58),(R (R Z3180 u58 58) u64 64),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4145,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R Z1070 u69 69),(R (R Z2164 u108 108) u122 122),(R Z3205 u122 122)⟩,⟨(R u74 Z472 74),(R u121 Z1279 121),Z2388,Z3568⟩,⟨Z705,Z1514,Z2642,Z3882⟩,⟨Z897,Z1752,(R (R Z2856 u103 103) u120 120),Z4019⟩⟩,⟨⟨Z181,(R Z1127 u94 94),(R u44 Z2230 44),Z3253⟩,⟨(R u74 Z491 74),Z1373,Z2444,Z3617⟩,⟨(R u71 Z751 71),Z1562,(R u56 Z2660 56),Z3954⟩,⟨Z922,Z1850,(R u121 Z2936 121),Z4043⟩⟩,⟨⟨(R Z295 u69 69),Z1177,(R u101 Z2313 101),Z3331⟩,⟨Z551,Z1428,(R Z2487 u108 108),Z3783⟩,⟨Z794,Z1590,(R u101 Z2732 101),Z3975⟩,⟨(R Z964 u67 67),(R u101 Z1933 101),(R u57 Z3011 57),Z4067⟩⟩,⟨⟨(R u71 Z366 71),Z1222,Z2367,Z3469⟩,⟨Z635,(R Z1497 u94 94),(R Z2589 u122 122),Z3860⟩,⟨(R u65 Z849 65),(R (R Z1632 u28 28) u64 64),Z2797,Z3998⟩,⟨Z1018,(R (R Z2058 u103 103) u120 120),(R u121 Z3132 121),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4151,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1076,Z2214,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u74 Z478 74),(R (R Z1310 u28 28) u58 58),Z2412,Z3574⟩,⟨(R u7 Z714 7),Z1518,Z2646,Z3939⟩,⟨Z903,Z1758,(R u56 Z2866 56),Z4026⟩⟩,⟨⟨Z185,(R u7 Z1148 7),(R u60 (R u44 Z2235 44) 60),Z3261⟩,⟨(R (R Z515 u3 3) u9 9),Z1384,Z2463,Z3689⟩,⟨Z768,Z1568,(R u60 (R u56 Z2665 56) 60),Z3960⟩,⟨(R (R Z938 u3 3) u17 17),Z1863,(R u121 Z2940 121),Z4049⟩⟩,⟨⟨(R u71 Z320 71),(R u56 Z1191 56),Z2325,Z3339⟩,⟨Z577,Z1437,(R u121 Z2525 121),Z3811⟩,⟨Z798,Z1595,(R u101 Z2742 101),Z3981⟩,⟨Z970,(R u101 Z1938 101),(R u121 Z3036 121),Z4073⟩⟩,⟨⟨(R u71 Z370 71),(R Z1233 u120 120),Z2371,Z3500⟩,⟨(R Z646 u69 69),Z1502,Z2594,Z3864⟩,⟨Z859,Z1641,(R Z2802 u120 120),Z4002⟩,⟨Z1022,(R u121 Z2096 121),(R u121 Z3142 121),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4157,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1105,(R Z2220 u108 108),(R Z3232 u64 64)⟩,⟨(R u74 Z482 74),(R (R (R Z1314 u10 10) u28 28) u58 58),Z2420,Z3589⟩,⟨(R u71 Z736 71),Z1553,Z2651,Z3943⟩,⟨Z907,(R Z1763 u97 97),(R (R u56 Z2883 56) u64 64),Z4032⟩⟩,⟨⟨(R Z189 u67 67),(R u71 Z1163 71),(R u60 (R u44 Z2239 44) 60),Z3294⟩,⟨Z526,Z1391,Z2475,Z3716⟩,⟨Z777,Z1581,Z2677,Z3964⟩,⟨Z945,(R Z1868 u108 108),(R u121 Z2944 121),Z4056⟩⟩,⟨⟨Z334,Z1199,Z2348,Z3382⟩,⟨(R u74 Z586 74),Z1447,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3828⟩,⟨Z802,Z1603,(R u56 Z2766 56),(R u33 Z3985 33)⟩,⟨(R Z996 u28 28),Z1957,(R u121 Z3040 121),(R u33 Z4079 33)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R u57 Z1248 57),Z2375,Z3509⟩,⟨Z652,Z1506,(R Z2619 u35 35),Z3873⟩,⟨Z879,(R Z1654 u94 94),(R u56 Z2813 56),Z4009⟩,⟨Z1051,(R u121 Z2109 121),(R u121 Z3150 121),Z4133⟩⟩⟩,⟨⟨⟨Z161,Z1121,(R u60 (R u44 Z2226 44) 60),(R Z3236 u64 64)⟩,⟨(R u74 Z486 74),(R Z1363 u28 28),(R Z2434 u103 103),Z3613⟩,⟨(R u71 Z745 71),Z1557,(R u60 Z2655 60),Z3948⟩,⟨Z911,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2922 57),(R u33 Z4036 33)⟩⟩,⟨⟨Z285,(R u71 Z1171 71),(R u101 Z2304 101),(R (R Z3312 u120 120) u124 124)⟩,⟨(R Z540 u67 67),Z1422,(R Z2483 u108 108),Z3775⟩,⟨Z787,Z1585,(R (R Z2695 u120 120) u124 124),Z3971⟩,⟨Z952,(R u101 Z1892 101),(R u60 (R u57 Z3001 57) 60),Z4060⟩⟩,⟨⟨(R u7 Z343 7),Z1210,Z2361,Z3388⟩,⟨Z628,Z1489,(R (R Z2567 u34 34) u58 58),Z3837⟩,⟨(R u65 Z840 65),Z1608,Z2784,Z3992⟩,⟨Z1009,Z2048,(R u57 Z3106 57),(R u33 Z4091 33)⟩⟩,⟨⟨(R u65 Z431 65),(R u121 Z1271 121),Z2379,Z3534⟩,⟨(R u74 Z685 74),Z1510,Z2633,Z3877⟩,⟨Z891,(R Z1658 u94 94),Z2845,Z4015⟩,⟨Z1058,Z2148,(R (R Z3181 u58 58) u64 64),Z4139⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482640 ok2482640)
