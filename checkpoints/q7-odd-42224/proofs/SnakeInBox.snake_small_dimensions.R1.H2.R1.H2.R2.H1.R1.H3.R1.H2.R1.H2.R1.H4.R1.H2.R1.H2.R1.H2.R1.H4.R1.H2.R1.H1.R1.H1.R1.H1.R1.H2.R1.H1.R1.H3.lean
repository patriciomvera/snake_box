import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2262228 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362001460) (lf 155653) (lf 155653)) (lf 29140078338053) (lf 12101460469257547055112) (lf 3162371)) (node (node (lf 1433759) (lf 1695828) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 12544200349672429617172) (lf 3375413)) (node (lf 100615985488019) (lf 35737953542169) (lf 140202833862875) (lf 3490145)) (node (lf 4228112411) (lf 140200686117039) (lf 15906717900) (lf 1106004))) (node (node (node (lf 4630585349) (lf 12214829110) (lf 4630585349) (lf 4630585349)) (lf 819750800901554310) (lf 7315497029) (lf 3178761)) (node (node (lf 11879587985) (lf 1015892) (lf 11879587985) (lf 11879587985)) (lf 4362477613) (lf 48934106505241) (lf 3211583)) (node (lf 84626873552489231146975240) (lf 33539064504365) (lf 12986944727638820388896) (lf 3285391)) (node (lf 1318945) (lf 35738356260913) (lf 1657385143260282928) (lf 100065759117336))) (node (node (node (lf 319495) (lf 12885590080) (lf 319495) (lf 319495)) (lf 129205167038635) (lf 909391) (lf 3277077)) (node (node (lf 46732801122323) (lf 17046683772) (lf 46732801122323) (lf 46732801122323)) (lf 3691405331) (lf 68725987057755) (lf 3375433)) (node (lf 32437539397651) (lf 106115557187741) (lf 1603336999258325028) (lf 3187075)) (node (lf 87046200935750735069642768) (lf 106115624304816) (lf 8523800631) (lf 102265050841116))) (node (node (node (lf 1155085) (lf 1597540) (lf 1155085) (lf 1155085)) (lf 6936768500368374268044) (lf 114912791199888) (lf 3178785)) (node (lf 85772108734596) (lf 31339772698647) (lf 123160135155868) (lf 3490133)) (node (lf 121506840682651) (lf 34638576148511) (lf 15906726059) (lf 10200743943)) (node (lf 123708011454617) (lf 55530236715013) (lf 1711436586065559612) (lf 11543412780)))) (node (node (node (node (lf 1204357) (lf 1015860) (lf 1204357) (lf 1204357)) (lf 10773348923200854310916) (lf 12175328519692063703106) (lf 3252619)) (node (node (lf 3288473613) (lf 819279) (lf 3288473613) (lf 3288473613)) (lf 11745452199) (lf 103367511432038939215151126) (lf 3506485)) (node (lf 7895918115861830975622) (lf 94905178124558541550600218) (lf 140202699612375) (lf 3391845)) (node (lf 6375858207) (lf 140200551866551) (lf 8523735143) (lf 15033491552))) (node (node (node (lf 4630683653) (lf 13893058618) (lf 4630683653) (lf 4630683653)) (lf 1351817) (lf 14027432133) (lf 3195149)) (node (node (lf 1543675923) (lf 14362132566) (lf 1543675923) (lf 1543675923)) (lf 106114751783085) (lf 53332287234073) (lf 3375425)) (node (lf 84628054252200188107210760) (lf 68723570860061) (lf 123709957996704) (lf 3457393)) (node (lf 53328528793625) (lf 35738356162593) (lf 974947) (lf 13087473688))) (node (node (node (lf 1368199) (lf 12885737536) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 1958095) (lf 3375385)) (node (lf 46730922074117) (lf 29140480991253) (lf 68725987057749) (lf 3490121)) (node (lf 102815008792731) (lf 105565801250972) (lf 61029808365607) (lf 3416479)) (node (lf 123705863954589) (lf 106115489988768) (lf 8523849851) (lf 10469670940))) (node (node (node (lf 95118293082253) (lf 1597564) (lf 95118293082253) (lf 95118293082253)) (lf 8707709974640019669132) (lf 6107619411) (lf 3309861)) (node (lf 47832447000599) (lf 93696104730989123407855638) (lf 1826911) (lf 3424599)) (node (lf 6936696433977169445004) (lf 69823216672815) (lf 7315742821) (lf 11543830572)) (node (lf 2885984291) (lf 13691822274) (lf 2089087) (lf 11543560236)))) (node (node (node (node (lf 1335431) (lf 12214362166) (lf 1335431) (lf 1335431)) (lf 30239724199971) (lf 1794243) (lf 3326211)) (node (node (lf 3288604689) (lf 1015887) (lf 3288604689) (lf 3288604689)) (lf 16040452263) (lf 122060220711062) (lf 3424567)) (node (lf 31337759301653) (lf 104466222637210) (lf 53332690051153) (lf 3539301)) (node (lf 12819112095) (lf 140200551833759) (lf 140203773485231) (lf 1106022))) (node (node (node (lf 10000375941) (lf 12483067962) (lf 10000375941) (lf 10000375941)) (lf 32438747504683) (lf 14832738501) (lf 3211535)) (node (node (lf 10134659219) (lf 15033221216) (lf 10134659219) (lf 10134659219)) (lf 106114751766673) (lf 8255168603) (lf 3506497)) (node (lf 720660063086346376) (lf 68723839311917) (lf 6778806307) (lf 3359091)) (node (lf 35736342732817) (lf 35737953509409) (lf 1007699) (lf 117657945423896))) (node (node (node (lf 40133852274697) (lf 1597512) (lf 40133852274697) (lf 40133852274697)) (lf 97318390292645) (lf 5436448785) (lf 3490073)) (node (lf 46732801122309) (lf 33538661720085) (lf 68725718556749) (lf 3260747)) (node (lf 981886983952621714) (lf 35738356244511) (lf 13208400238163494748198) (lf 3539325)) (node (lf 88521223381137) (lf 811075) (lf 8523833451) (lf 10469818396))) (node (node (node (lf 253969) (lf 688200) (lf 253969) (lf 253969)) (lf 3288719399) (lf 46734814781461) (lf 3326247)) (node (lf 84022336846697872777953286) (lf 105015642742935) (lf 53332690001951) (lf 3277149)) (node (lf 8117414155484147122316) (lf 96114251522628260181950494) (lf 8389501029) (lf 12214919222)) (node (lf 6644129827) (lf 56630687899719) (lf 14093884496544365527102) (lf 12482723892)))) (node (node (node (node (lf 873787397950718084) (lf 117659958689846) (lf 873787397950718084) (lf 873787397950718084)) (lf 10847144907794593103878) (lf 1679437) (lf 3482023)) (node (node (lf 14026940557) (lf 14362001492) (lf 14026940557) (lf 14026940557)) (lf 35737416622125) (lf 48934106603593) (lf 3391803)) (node (lf 18143619751945) (lf 1548349) (lf 12986944728738600517712) (lf 3457383)) (node (lf 14966579355) (lf 9371810785588483047582) (lf 7449747505) (lf 17046757502))) (node (node (node (lf 7231862348606289805445) (lf 12885450816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994520702001000833058) (lf 8707854109071898083468) (lf 3326223)) (node (node (lf 1220629) (lf 1015908) (lf 1220629) (lf 1220629)) (lf 3557187619) (lf 14832853147) (lf 3227973)) (node (lf 87971199107208) (lf 68723570810909) (lf 55531981545509) (lf 3506547)) (node (lf 53328528744465) (lf 11806208975238511067168) (lf 679987) (lf 10201563160))) (node (node (node (lf 9731907717) (lf 14362894422) (lf 9731907717) (lf 9731907717)) (lf 103915460059301) (lf 6510223377) (lf 3277083)) (node (lf 86321931657349) (lf 11363464594523139899412) (lf 105181121531399715726917660) (lf 3375445)) (node (lf 85837127663780156267462668) (lf 69823350956087) (lf 7449960491) (lf 3441023)) (node (lf 123705863938193) (lf 46734412161093) (lf 68727732019293) (lf 102266124582956))) (node (node (node (lf 1302673) (lf 835656) (lf 1302673) (lf 1302673)) (lf 4228243499) (lf 12544200349672429731908) (lf 3391789)) (node (lf 118207768879251) (lf 12282282134) (lf 69825364418591) (lf 3342687)) (node (lf 2214846487) (lf 140200686117051) (lf 8389500973) (lf 1597447)) (node (lf 1351717) (lf 113263053914246) (lf 17114710206) (lf 589876))))) (node (node (node (node (node (lf 286725) (lf 15033172020) (lf 286725) (lf 286725)) (lf 55528894341157) (lf 12101460473106039095304) (lf 3187075)) (node (node (lf 927837191354318982) (lf 14362001487) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 1761367) (lf 3391797)) (node (lf 118209782145171) (lf 1531963) (lf 140202833862871) (lf 3514795)) (node (lf 6375596059) (lf 140200686117023) (lf 1957999) (lf 14362001415))) (node (node (node (lf 1409392645) (lf 139650191573046) (lf 1409392645) (lf 1409392645)) (lf 1368229) (lf 5167947789) (lf 3211529)) (node (node (lf 14027071633) (lf 17046683732) (lf 14027071633) (lf 14027071633)) (lf 4362477585) (lf 53332287332425) (lf 3277119)) (node (lf 84628054144109948558278664) (lf 33539064504349) (lf 123709958095056) (lf 3375473)) (node (lf 18144022470681) (lf 35738356260897) (lf 202317522141232) (lf 102264782405656))) (node (node (node (lf 581639) (lf 117660629778496) (lf 581639) (lf 581639)) (lf 1053937981860438178) (lf 1712335) (lf 3211543)) (node (lf 29139004497941) (lf 3959840803) (lf 68725718605909) (lf 3408201)) (node (lf 50031738724379) (lf 103916399599773) (lf 13134568224772871192612) (lf 3219847)) (node (lf 87046201075363972919820304) (lf 106115624304800) (lf 7986798679) (lf 105563585773596))) (node (node (node (lf 9887797112474236461060) (lf 835651) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8707709976289488486564) (lf 5839167571) (lf 3211553)) (node (lf 1237015) (lf 34638307581975) (lf 1008927827197264028) (lf 3539285)) (node (lf 86322065875085) (lf 69823216705591) (lf 16040943787) (lf 10201653272)) (node (lf 123708011454609) (lf 55531042086981) (lf 14020088513050138345532) (lf 117659287601196)))) (node (node (node (node (lf 1335429) (lf 17046683700) (lf 1335429) (lf 1335429)) (lf 11611185315) (lf 1679555) (lf 3260675)) (node (node (lf 2214731785) (lf 1695844) (lf 2214731785) (lf 2214731785)) (lf 12819226795) (lf 103367511405016791359471638) (lf 3522869)) (node (lf 7896026205551422750854) (lf 94905178115550791936065562) (lf 140202699579551) (lf 3424613)) (node (lf 86441664369572614550798358) (lf 140200551866543) (lf 7449927727) (lf 819207))) (node (node (node (lf 4630814725) (lf 12482936890) (lf 4630814725) (lf 4630814725)) (lf 1450121) (lf 14832771277) (lf 3244301)) (node (node (lf 1812111379) (lf 14362312790) (lf 1812111379) (lf 1812111379)) (lf 12953460911) (lf 6376104027) (lf 3408193)) (node (lf 84628054252200188107194376) (lf 35738221977645) (lf 123709823778976) (lf 3482023)) (node (lf 53330676293663) (lf 35738222010417) (lf 974931) (lf 10201137176))) (node (node (node (lf 1630343) (lf 12885917760) (lf 1630343) (lf 1630343)) (lf 90673421238059478307651620) (lf 1712209) (lf 3408153)) (node (lf 46732801155093) (lf 33538930286629) (lf 53332555767837) (lf 3162443)) (node (lf 102814874558611) (lf 1564735) (lf 61029808136231) (lf 3441021)) (node (lf 106113677910169) (lf 565315) (lf 8389615723) (lf 117658213859356))) (node (node (node (lf 112711552868493) (lf 17046683715) (lf 112711552868493) (lf 112711552868493)) (lf 8707709976289488437388) (lf 5839151123) (lf 3211559)) (node (lf 47830836371475) (lf 93696104703966975552176150) (lf 53332690034775) (lf 3473751)) (node (lf 8117288054694580748428) (lf 69823216672799) (lf 8389501035) (lf 425991)) (node (lf 6644080675) (lf 112163408068740) (lf 14093884496544902529118) (lf 11543740460)))) (node (node (node (node (lf 1335443) (lf 12214403126) (lf 1335443) (lf 1335443)) (lf 56628540137507) (lf 1925315) (lf 3350935)) (node (node (lf 5436088337) (lf 1695868) (lf 5436088337) (lf 5436088337)) (lf 16040583343) (lf 14899929238) (lf 3506487)) (node (lf 48929945346069) (lf 855787295844155546) (lf 53332690051105) (lf 3359079)) (node (lf 14966595743) (lf 9371810785588751548590) (lf 139654017663182) (lf 1015815))) (node (node (node (lf 11074183301) (lf 12483084346) (lf 11074183301) (lf 11074183301)) (lf 32438613270563) (lf 15906480325) (lf 3244303)) (node (node (lf 10403094675) (lf 15033401440) (lf 10403094675) (lf 10403094675)) (lf 12953460881) (lf 6376087579) (lf 3522881)) (node (lf 720660063086346376) (lf 68723839311901) (lf 7181492323) (lf 3391859)) (node (lf 53328528777233) (lf 11806208975238779568176) (lf 1007667) (lf 123155503644696))) (node (node (node (lf 9739988966106397196292) (lf 688195) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 103915728511147) (lf 6510223433) (lf 3522841)) (node (lf 83417800140907063963435012) (lf 11363464596172608782372) (lf 51132995575837) (lf 3342667)) (node (lf 1286173) (lf 69823350956091) (lf 13208400242012120989734) (lf 3359103)) (node (lf 106113677893785) (lf 1614019) (lf 8523833435) (lf 10469998620))) (node (node (node (lf 385055) (lf 14362001480) (lf 385055) (lf 385055)) (lf 4228259887) (lf 51133264076869) (lf 3195179)) (node (lf 84023517438318590189256710) (lf 104465886920854) (lf 69825498701855) (lf 3211615)) (node (lf 8117414157133615890572) (lf 106115691405495) (lf 7315693645) (lf 12483354682)) (node (lf 11208532131) (lf 98530627489893313900199942) (lf 14093884494345342271550) (lf 12885426228)))) (node (node (node (node (lf 1089541) (lf 123157516910646) (lf 1089541) (lf 1089541)) (lf 11745419427) (lf 5436448837) (lf 3514795)) (node (node (lf 10805715081) (lf 15033172052) (lf 10805715081) (lf 10805715081)) (lf 3288719405) (lf 48934106603545) (lf 3440955)) (node (lf 31338296188949) (lf 35738222026805) (lf 12986944728738600517664) (lf 3506535)) (node (lf 12819095703) (lf 9371806279240076607646) (lf 7315529777) (lf 85772107743256))) (node (node (node (lf 1105927) (lf 13087801408) (lf 1105927) (lf 1105927)) (lf 10994736874783114616866) (lf 663631) (lf 3358995)) (node (node (lf 29138736029715) (lf 17046683748) (lf 29138736029715) (lf 29138736029715)) (lf 3557187603) (lf 122060556427418) (lf 3211591)) (node (lf 87971199090824) (lf 68723570745373) (lf 59930162274341) (lf 3539315)) (node (lf 53330676293657) (lf 11806208974138999439392) (lf 13651140118577370775602) (lf 139648178307096))) (node (node (node (lf 10268778629) (lf 15033172035) (lf 10268778629) (lf 10268778629)) (lf 130303739125925) (lf 101553310987325458780586000) (lf 3326235)) (node (lf 85772108734610) (lf 11363464596172608667668) (lf 123709890977949) (lf 3391829)) (node (lf 85837127663781805736230924) (lf 69823350956079) (lf 7181459499) (lf 3473791)) (node (lf 123708011454621) (lf 55530505183301) (lf 68727732019261) (lf 105564659515436))) (node (node (node (lf 1433745) (lf 1015880) (lf 1433745) (lf 1433745)) (lf 7449468971) (lf 12544200349672429731860) (lf 3457325)) (node (lf 100615985504407) (lf 35737953558581) (lf 105784551419033653416149022) (lf 3375457)) (node (lf 4228128799) (lf 106115691372719) (lf 68726792429645) (lf 589831)) (node (lf 29140078338083) (lf 44535120453701) (lf 17114579134) (lf 647220))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 819252) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 12101460473106039078920) (lf 3195139)) (node (node (lf 1187857) (lf 14362992726) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 65427317907479) (lf 3424565)) (node (lf 118209782210711) (lf 94905178124558541550665770) (lf 123710025162911) (lf 3539297)) (node (lf 4228112407) (lf 105015911309487) (lf 7449960551) (lf 14362402902))) (node (node (node (lf 2483134469) (lf 105565599039546) (lf 2483134469) (lf 2483134469)) (lf 1450151) (lf 7315628109) (lf 3227913)) (node (node (lf 7674638256168252833928) (lf 123159664394326) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11215908654132681342992) (lf 53332287332377) (lf 3309887)) (node (lf 84628054252200188107210772) (lf 68723570860085) (lf 123709958095008) (lf 3408241)) (node (lf 35736342749213) (lf 35738356228145) (lf 202317387923504) (lf 105563317338136))) (node (node (node (lf 1122439) (lf 123158187999296) (lf 1122439) (lf 1122439)) (lf 1053944578930204834) (lf 1695943) (lf 3277079)) (node (lf 46731190542357) (lf 3959840787) (lf 68725718605853) (lf 3424585)) (node (lf 10404368998033204142098) (lf 106115557073053) (lf 1603340847750348836) (lf 3375485)) (node (lf 88521357631641) (lf 869299194305052832) (lf 7986798647) (lf 10469531676))) (node (node (node (lf 9887797121270329483268) (lf 1597542) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707655931444491223180) (lf 6107603027) (lf 3277089)) (node (lf 30238247673875) (lf 93694038668630720082395158) (lf 121510666272924) (lf 3359063)) (node (lf 121506572230797) (lf 69823216705583) (lf 130857723322538) (lf 10469212167)) (node (lf 1335331) (lf 55531042021381) (lf 14020088513050138345532) (lf 123156845821996)))) (node (node (node (node (lf 1597573) (lf 102266795671606) (lf 1597573) (lf 1597573)) (lf 11611185285) (lf 1794253) (lf 3285391)) (node (node (lf 3288473609) (lf 835663) (lf 3288473609) (lf 3288473609)) (lf 16040452267) (lf 103367511432038939215052822) (lf 3359031)) (node (lf 1253401) (lf 105015911211163) (lf 8265145767599913156766) (lf 3457381)) (node (lf 10805829787) (lf 140200551866527) (lf 8523735087) (lf 1106020))) (node (node (node (lf 10000343173) (lf 117660227125306) (lf 10000343173) (lf 10000343173)) (lf 96768164659336) (lf 15906513101) (lf 3326221)) (node (node (lf 1812127763) (lf 139652339056726) (lf 1812127763) (lf 1812127763)) (lf 12953460909) (lf 6241869907) (lf 3440961)) (node (lf 88520954929301) (lf 35738221977629) (lf 6913040483) (lf 3506545)) (node (lf 35736342732825) (lf 35738222010401) (lf 974899) (lf 13892780056))) (node (node (node (lf 1122313) (lf 139650862661696) (lf 1122313) (lf 1122313)) (lf 90673421238059478307651596) (lf 5436448841) (lf 3424537)) (node (lf 29139004465157) (lf 33538930286613) (lf 68725987057741) (lf 3195211)) (node (lf 120409073885339) (lf 35738356244535) (lf 13208400242012121219142) (lf 3473789)) (node (lf 123705863954585) (lf 581699) (lf 8389615707) (lf 123155772080156))) (node (node (node (lf 95118293049477) (lf 17047249022) (lf 95118293049477) (lf 95118293049477)) (lf 1433647) (lf 102157552558725185994768402) (lf 3227943)) (node (lf 47832446984211) (lf 93696104730989123407757334) (lf 69825498701915) (lf 3490135)) (node (lf 8117414157133615939732) (lf 96111964126363120197550110) (lf 68726792478821) (lf 1105972)) (node (lf 2886000675) (lf 13222035588) (lf 14093884496544902529086) (lf 139649520484396)))) (node (node (node (node (lf 1597587) (lf 12214460470) (lf 1597587) (lf 1597587)) (lf 56628540203047) (lf 1925339) (lf 3416479)) (node (node (lf 5436219409) (lf 17046683727) (lf 5436219409) (lf 5436219409)) (lf 8781505959783715651750) (lf 14430027926) (lf 3522871)) (node (lf 18143619768329) (lf 103366643761306) (lf 53332690018337) (lf 3408231)) (node (lf 10671579287) (lf 9371810785588751548574) (lf 131407344681134) (lf 1106044))) (node (node (node (lf 13221666949) (lf 12483264570) (lf 13221666949) (lf 13221666949)) (lf 58827831877675) (lf 15906611405) (lf 3260687)) (node (node (lf 10403111059) (lf 139653010145376) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 6107586587) (lf 3547567)) (node (lf 87971199107220) (lf 33538661785629) (lf 6913024035) (lf 3424627)) (node (lf 53330676293661) (lf 11806208975238779568160) (lf 811091) (lf 10201366552))) (node (node (node (lf 9740205138888510980100) (lf 1597524) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 97318390292621) (lf 53331750363153) (lf 3195163)) (node (lf 83418980732527781374738436) (lf 11363464596172608782356) (lf 68725718556701) (lf 3178833)) (node (lf 51129237069845) (lf 35738356211759) (lf 1925227) (lf 3383707)) (node (lf 123705863938201) (lf 1630403) (lf 8523833403) (lf 139648446742556))) (node (node (node (lf 9961593105864873607174) (lf 15033172040) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449485359) (lf 51133264076821) (lf 3244331)) (node (lf 84023517546408279781031942) (lf 12752183462) (lf 69825364451415) (lf 3277151)) (node (lf 1302559) (lf 106115691405487) (lf 7315693613) (lf 12885426183)) (node (lf 11476983971) (lf 98531217785703672605851654) (lf 115457101795695841518534718) (lf 548916)))) (node (node (node (node (lf 872488965) (lf 12214632502) (lf 872488965) (lf 872488965)) (lf 12282290339) (lf 6241787981) (lf 3547567)) (node (node (lf 11879456905) (lf 819284) (lf 11879456905) (lf 11879456905)) (lf 4362477615) (lf 53332287348809) (lf 3522875)) (node (lf 48930482233365) (lf 35738222026797) (lf 12986944728738600452128) (lf 3539303)) (node (lf 14966579351) (lf 1581121) (lf 202317522370640) (lf 94568200896536))) (node (node (node (lf 73735) (lf 12885491776) (lf 73735) (lf 73735)) (lf 102816082665643) (lf 647239) (lf 3178773)) (node (node (lf 46730922074131) (lf 1015910) (lf 46730922074131) (lf 46730922074131)) (lf 3959873587) (lf 1810525) (lf 3227975)) (node (lf 1269787) (lf 95509714830349899919622172) (lf 1603340847750594628) (lf 3252619)) (node (lf 53330676293649) (lf 106115691421873) (lf 8523800679) (lf 10469408796))) (node (node (node (lf 10268844169) (lf 15033983072) (lf 10268844169) (lf 10268844169)) (lf 130303739125901) (lf 123709085556881) (lf 3522845)) (node (lf 83572884127876) (lf 1499191) (lf 123709890863261) (lf 3424597)) (node (lf 88521223397525) (lf 69823350956063) (lf 109412288176133265261609002) (lf 3506559)) (node (lf 106113677861009) (lf 55531042054213) (lf 1711436586065690716) (lf 11543273516))) (node (node (node (lf 1302663) (lf 17046683720) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 12544182333624451366932) (lf 3522861)) (node (lf 118208171548823) (lf 31339772813337) (lf 105785658228184424664121374) (lf 3408225)) (node (lf 6375612447) (lf 106115691372703) (lf 68726792429613) (lf 1105992)) (node (lf 55528357404707) (lf 48933703852101) (lf 140203706269886) (lf 1695796))))) (node (node (node (node (node (lf 1106053) (lf 835636) (lf 1106053) (lf 1106053)) (lf 10773132750418740527108) (lf 745549) (lf 3227907)) (node (node (lf 2214731789) (lf 15033172047) (lf 2214731789) (lf 2214731789)) (lf 16040468655) (lf 103367511432038939215151174) (lf 3473717)) (node (lf 6715326495144419672198) (lf 94905178124558541550665754) (lf 140202833862815) (lf 3375461)) (node (lf 6375596055) (lf 105015911309471) (lf 8523735147) (lf 15033171975))) (node (node (node (lf 2483200005) (lf 12482838586) (lf 2483200005) (lf 2483200005)) (lf 1368201) (lf 7315496973) (lf 3178765)) (node (node (lf 1204243) (lf 14362116182) (lf 1204243) (lf 1204243)) (lf 11879702701) (lf 48933972287513) (lf 3350935)) (node (lf 84628054252196339615170568) (lf 68723570860077) (lf 1013431976714698912) (lf 3441009)) (node (lf 35736342749209) (lf 35738356228129) (lf 1007735) (lf 10201096216))) (node (node (node (lf 1237127) (lf 12885721152) (lf 1237127) (lf 1237127)) (lf 1053944579064422562) (lf 1827023) (lf 3326231)) (node (lf 29138736029701) (lf 31339638579221) (lf 53332555767885) (lf 3457353)) (node (lf 10404369013426501156891) (lf 103916332482716) (lf 61029808365639) (lf 3391869)) (node (lf 106113677910173) (lf 106115624206496) (lf 7986667575) (lf 10469572636))) (node (node (node (lf 95117487743109) (lf 1015875) (lf 95117487743109) (lf 95117487743109)) (lf 8707709976289488486540) (lf 5704933395) (lf 3178789)) (node (lf 30238650343447) (lf 93696104730989123407855654) (lf 123160135041180) (lf 3408215)) (node (lf 121508719730837) (lf 69823216705567) (lf 1941613) (lf 11543085063)) (node (lf 2617548835) (lf 97926681079912863791333380) (lf 1711436585126035516) (lf 11543543852)))) (node (node (node (node (lf 1204359) (lf 105565330604086) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 1925325) (lf 3293443)) (node (node (lf 5435957257) (lf 1695846) (lf 5435957257) (lf 5435957257)) (lf 12819226791) (lf 14899929286) (lf 3408183)) (node (lf 18143619768341) (lf 104466222637226) (lf 1843297) (lf 3506533)) (node (lf 10805829783) (lf 140200551833775) (lf 69826438324327) (lf 835591))) (node (node (node (lf 11074084997) (lf 123157785346106) (lf 11074084997) (lf 11074084997)) (lf 1400875) (lf 14027432077) (lf 3162383)) (node (node (lf 82814444134824463330082835) (lf 15033204832) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686289) (lf 6241869851) (lf 3473729)) (node (lf 88520954929289) (lf 68723839311925) (lf 7181475939) (lf 3539313)) (node (lf 53328528777241) (lf 35738221944865) (lf 1007715) (lf 10201235480))) (node (node (node (lf 40133852209157) (lf 589891) (lf 40133852209157) (lf 40133852209157)) (lf 90673421238059478307602444) (lf 6510223437) (lf 3473689)) (node (lf 46732801187861) (lf 31339638464533) (lf 68725987057693) (lf 3244363)) (node (lf 981871590655615122) (lf 35738356244527) (lf 13208400242012121219110) (lf 3506557)) (node (lf 123708011454623) (lf 680003) (lf 8389615675) (lf 10469802012))) (node (node (node (lf 112711552966797) (lf 1695816) (lf 112711552966797) (lf 112711552966797)) (lf 3288719403) (lf 51132995624981) (lf 3309863)) (node (lf 47832447049751) (lf 93696104730988573316399126) (lf 69825498701911) (lf 3539287)) (node (lf 8117414157133615939724) (lf 96114251527134608856825886) (lf 68726792478765) (lf 12214255623)) (node (lf 6644097059) (lf 1630279) (lf 14093884496544902398014) (lf 12214255668)))) (node (node (node (node (lf 1597603) (lf 12214501430) (lf 1597603) (lf 1597603)) (lf 10846928735012479320070) (lf 1053962173398220994) (lf 3449251)) (node (node (lf 10805715085) (lf 17047347326) (lf 10805715085) (lf 10805715085)) (lf 1450033) (lf 53332287348821) (lf 3359035)) (node (lf 31338296188951) (lf 104466155389082) (lf 53332689952801) (lf 3424615)) (node (lf 12819095707) (lf 9371810785588751483038) (lf 7449976913) (lf 17046683655))) (node (node (node (lf 13221798021) (lf 139650460008506) (lf 13221798021) (lf 13221798021)) (lf 32438747488291) (lf 14832738445) (lf 3293455)) (node (node (lf 84672462880915) (lf 835684) (lf 84672462880915) (lf 84672462880915)) (lf 3959857203) (lf 14967087323) (lf 3178821)) (node (lf 84122707067016) (lf 68723570810925) (lf 59930162520101) (lf 3473779)) (node (lf 35736342700049) (lf 11806208975238779502624) (lf 811059) (lf 10201382936))) (node (node (node (lf 84122371432581) (lf 14362001475) (lf 84122371432581) (lf 84122371432581)) (lf 130304007577771) (lf 5436416017) (lf 3244315)) (node (lf 86321931657363) (lf 11363446580124630417428) (lf 68725718491165) (lf 3277139)) (node (lf 85837127663781805736280084) (lf 35738356211743) (lf 7315742763) (lf 3408255)) (node (lf 106113677893777) (lf 1613893) (lf 8255266875) (lf 11543150636))) (node (node (node (lf 1187975) (lf 819272) (lf 1187975) (lf 1187975)) (lf 3154468903) (lf 51132995510293) (lf 3309867)) (node (lf 100615582834835) (lf 12752183446) (lf 52232909938719) (lf 3318163)) (node (lf 2214846491) (lf 106115691405471) (lf 8389501005) (lf 12886007872)) (node (lf 93469629776035) (lf 98531217821735768159698950) (lf 17114710238) (lf 1597492)))) (node (node (node (node (lf 2483101701) (lf 12214648886) (lf 2483101701) (lf 2483101701)) (lf 12282355879) (lf 6241755205) (lf 3383707)) (node (node (lf 14026940553) (lf 835668) (lf 14026940553) (lf 14026940553)) (lf 35737416605713) (lf 53332287348761) (lf 3326269)) (node (lf 31337759285257) (lf 68723839311931) (lf 12986944728738332016672) (lf 3359083)) (node (lf 14966841503) (lf 35738356260921) (lf 202317522370608) (lf 10200973336))) (node (node (node (lf 188423) (lf 12885549120) (lf 188423) (lf 188423)) (lf 102815948431523) (lf 778319) (lf 3195157)) (node (node (lf 29139004465171) (lf 17046683750) (lf 29139004465171) (lf 29139004465171)) (lf 3691405347) (lf 53332555817045) (lf 3342663)) (node (lf 32437673631771) (lf 106115557187757) (lf 1603340847750594596) (lf 3449251)) (node (lf 87045020344130017658339344) (lf 869299194305052832) (lf 8523800663) (lf 100066027552796))) (node (node (node (lf 684626317392527492) (lf 819267) (lf 684626317392527492) (lf 684626317392527492)) (lf 130303739076749) (lf 123159329751244) (lf 3522847)) (node (lf 85771907383428) (lf 34638441930791) (lf 123160135155916) (lf 3473749)) (node (lf 88521223397517) (lf 34638576148527) (lf 16040960235) (lf 3539327)) (node (lf 123705863905425) (lf 46734143692805) (lf 1711436586065690684) (lf 11543314476))) (node (node (node (lf 1433735) (lf 688207) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 12544200348022960848916) (lf 3178801)) (node (lf 118209782161559) (lf 35737953558553) (lf 105785658223678075989245982) (lf 3440993)) (node (lf 2080595991) (lf 140200686117047) (lf 68726792233005) (lf 688135)) (node (lf 55528894275619) (lf 12101460473106039095364) (lf 140203706269886) (lf 688180))))))
set_option maxRecDepth 524288 in
private def p2262228 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13a424942c78b720b1c23e4a7d8ac6090a53dc20b047e098253cc2b7064a0b6253bc5c90bdd29d603481d102e529ce3a0860100091ae639e86b894e309c41734a6f81d2049a312c73d0c4929b61f883ff090e1b9436049639046171445f474792c61d1a535c2ad078129a616a8a67921e11ea532c5cf14c7133c2f046d3865e2132204c6d30811298625280cb0256297e34182d494bb0adc18d82d494b70ad4175419185f20bdc147819094b3291452bc96f0bc12956192897094a70c7c4664a51809a07e41164a4f8b6616dc2f28a4d8e1a14fa525c46309320f7423e8a4992be14f2523c5330a6a234a522c4c908f5290e4738a2c948316c423d4a3f856a276a51ec0e701ca2382477c31f11dd28ee15a82d691eb0c9447a4a39841e0be2508c3dd142128de2dc847a946b1794519c96f08f528c62ef8a2f92461692516c0e90b8e0ba2515c571117528a61f88550944f0ac41548082944b15c429e48c9854a232403a4a238bbe2886386853c92d71774386c96b0e19287e2548a128ca3256c32846538ae2177a326c73f0c99187630e8652943b0c0442646318c6201d250dc3f1143314b42a64a1791ba0b6250ac34b078d284e22985208d9f1b3c2044913928e27f236dc9130db52846296853c941f03fc24a4a0d8a260492505c3dd0a89282625281bb0249281e06784cb13f9281629685750a7d280e2a085b508f927f625189fc94030f744a849ff87ba21f24fec3dd090127ee09280e305ed27e607f82f693ef032c23e49f5852e0efa097c12f04591b4610e82f48c1b102430686d093e701bc13549f1851207d412348e38e06194230cc8e30c99185e34286870c2e18643a5870d0bca16bc29f490b839a242a4f7c0ff05f127b6150857911dd27ae2e783630b8226242ef49e980f60ac41cd83c691df173c1a685df11de0eca4f3c03f00820baa4f2c53f13c716bc2ef49e1837624b42ef46cb889e116420480630d961d0431349df81960b6a372c7550dc927761b9831093b70cdc16949d983ba0acc1e346a380ea0dc431ec6350e421a8a050c1930142020a06ac00501aa18043a0863c93af03f424949d586b20eca488c9110d2d1d4e3a987550d01274e05082870105180e30186cb0811274615b831b05a5273e296853e939b1d0c30249cb854611642d249c98b92177a4e3c2b7064a0b644e2c8f90bbd270e39f874a9383023404583b8937f079c10b49bd88c612224ddc401011e0ffa2f9c0cb094e0b542dc847c8be317cc2d385f09373175418249b78b5a16cc2f749b580d2269a4d9c5af0b6615044d8c8dd05a526be0e981d5108925be3a586dd8e7e1b7230dc6850d12185c30d874b0dc225ba4cac2ad132926b62e0836305d126ae2b38266935316cc2f049a7933a020c1c3c149070e0c424cec23d1339269623284c308fd268e2c4859c934325542d246cd8d9a10224cfc2bd069a0c1a4cec385061d185630a86db08f9266e1c5838d0105266628185fa932f0d8c4264995841608b24c9c23f0629184e32384090c261b4a4b0c37512c1264627785ee931f0a9c041498d87120bda4b1c61512c5262e1be83be931317bc4c3c91d0e8926161c08383010524e626485208e2724e4389498386e60bda4c0c21f010525fe487847c92fb0cbc3dc497b86560cbc3f5497992860eea4bbc3bb12860b6a4bac5c90afa177a4b9c8eb0aa125c62e785e092df11fc4b6c5b10bc125ae395874c92d3087417c496783c204e24b2c37f0bf1258e37e852092c30ddc041495f8e1a1cac36f4959843e25624aec21d05e5256e381874e83230644041495986f60bca32ec61d0cb919ee395867a92af0aac04149558e4a1c263a4870892a70ce4267815a92a3118c23e494f8672253626a85e4929714b443c49498c8619563a186548cf31d2433c49478a42249649286da928b1a1c30c870d0a81250e46586aa8ce71d0c339485590aa00624a0c7811102020a385c73f0e1524fe42381e1115d24f62f5893b923a1bea49cc7550e4524de1b185ee8d1b049434687550c9124d62c58585126701d420486310e861b32498c41509c524be17a82f90336042230fc68d0c3e1aa41da492d91de0eea495c6b10e031c0c38049298a36249e3a389258e921bf2491c8ed0e49248648e8722922f245c3a947178e7e1c5a34ac61d0d29247e383891d8eaa1d4a48dc7590d231cfc34849198eb21ba639f86e8922f1d54354468b8c3a1a2a48ac1270d071a0c489c7490c951cc62dd85e10e6224463aa8744921f23dc344490d89aa1782485c1df0105242639885ba8c4301d402a862f0e821882483c06904d5241635f863980ea184c31c4903866e240610182d291ff07d411048fd839e078c04148d791ae11ea47dc2b70bca0b5447cc8cf0e9523de30d86e091eb0adc16a48f1837623c2479c8ef076923c61da85e111df1aac476c7490e8d23ae38388e98eaa1c4a473c6a911cb1d5434648e38e7e1ab2470c00500ea18143a186308c130014303c6090c0d237e29f88dd8d0e236e395870c91b30ad416a46b38c3a1aca46bc6ab11ab1d2436d48d3800a1024303873d0d9d234620a84e4919f185c34248cd8b9e177a465c7490d05232631787410cfd07661a1830d04cd07260ec81c90105231e413883110560f7423c441388260062462c2150b16153a461c2a107650bfe17d82ff0f3d) (q (ReplayFast.packedGroup 6 0xda61b583690c612cae3d486ce836706cc29044d9965611ec20f84d8966710ec22085a2966310ec21f851e8de31ad420fc47b083e11f226cc60d0de21362335c6050cd52cbe1e783cb08f92cb60d3835107692cae23284ab08f52ca60658a5c964f273407a4b2582f605f42f741c38cc2070a591c441087e17aa590c3cf07a22422586c5d509e62c3258fc5d506ca16342f64b1d8c6e1d62580c0cb06362c0258dc5730d9d2c661a98af0962f07b4185491388a6244a58ac4e9162716242de85ea962315a4297853e961f119425f847a8a2f168c28b85f0961b0d9c2f74b0b9242167a584c94305a52c1e1e483c306fa289a582c34b15e12c0652e8353160100f601f803d024d2c0e52e831b12f12c064a183b495ff0d6c1ae860e95fb1c243614adf8baa0d4c4c847fd8ffa2b7a2afc55f0b292bee17a82f903362be6058810895ef1b943244af592aa167a396c7010e592bce2ea899095e317545754aef8bd624642434aed897e131c20449178baa0d4c1d9891715d526462df899095d716f42c485ec941b03a423184a50d021a2437288e311ee2832574c52d0aa1283639b8a0d08f52b9e362875895cb13b4279893295c7119c07280ae95c3119c23d4adf802e0054006872895bb032c16a4adb8aea282a56cc6c70c9d2b5e227893295ab13a41f7849095931564554c0050cee08ea4a4c145129203ca539c91d0bd924165168737069613a42fd43f7887a24141fb49d38542169230cc6190255271e2e082e6934f065405a810a91ff0d0c034826090db0a742b5893290d30d0c48348658c721be2430c2af054e2aa242ec2ad077d2166551801490ab0ad439f82d510a3232c347483b87f212423fbc389062d097612e825b00711ea615c82bb0c111de61c4830e8eab01640524743867e0aa415887428e9314bc484474392c2020c0a483128e8312e418a473f856a0ba239ec2b505cd199e440823f0482003400a8720841329cc30486670d9e15ec104473b8686269a39cc5cf138d1cde2e389d280331e2400c47358f2a1cd2399c7630e651cae3bb872a8e531db439447218f02215238fc7850e411c0e3c8871e8def1e3438146cd8f321bda353c77d0d9900ee01d86a687ab012c1ea4417809223fa1fcc44507f10fde21e83f687eb10f41fa43f3887a0fca1fbc3cd07ed0fd61e683f487e70f341f94017802e105a006c00d082d005600a84168033217400c473590d20062399c7a900311cae41d80188e531fdc00c472190b2006238fc86500311c0e43080188def21b400c46cd90a20062353c77900311046208801887ab0f5400c440b881600621e9c3d30031184635386108d3f1a9c34f46718d4e19c232dc6a70cb5191e35386468c5b1a9c31640758dee01d2002c6f70009182e390860a8cdb1cf433646bd8e7a1af235ac7430d9918163a186048c7f1d0c31f46298e8618a2317c7410c5d062e35a818a8cfb1ad433e46378e7e18da362c73f0d8918ce3a486328d331d2434c46ed8e061bb2364c7030d911c6639587288daf1cac38c46c78e561b1a2aec7550ab902be3aa80ae8b771cdc2dd465f8e7216ea31dc73b0b7518de39a85ba8c671ccc2dd455d8e3e1572236c6d708d9062e32f818a815f18ec05740758c6e01d2317c62f00e9183e3198074800b183c002460b8c160012308c61100090fee24e83fa94db170c5364a3d807e28f2365c43b0d9527a603c89e8948f0f4452349b5868626d24f6c33113d9188601e862093a7126c56448c58b8a23124dfc03d137d26b615e89ac842f010410b40f1807e03c210cc041043111b61e7846c87cf0f2c1f344ff887e13fa27dc43f09f513f621f84fc80ab00f402a4053807a014a1fbc04307ed0fd602183f487e7010c1f9445b8876116a07ac03f01e903ce01f80f288c311244e940a1888e028202fc04500bd110e221846088bf110c22f4109808e0422085c0470215041e023810691ff0a2447f459588921652110c04904410fa61e983e887d70f4c1f543ed87a60fb22c9c4490b251436223850c87f30f541fc4a7d851a29f2569c58915a314b42a74acf94821782566c37f078d2b2e28185249593118c0748488958f191431ac63500e9273600289cd0c85270e26a89c28c0b18140024ac580b208b2561c22f0ace098a560c05d13292afe2c18294957b1d44183869d8d6a1a7234bc7550d2d2aee3a585e48c03001410486010e82199a484c7551211195e11f830e8c0f03441cac145000a181c32b4393872a02041c94ab9861a098255bc4e9091d041608282f6956b0bd410f88fc946f28dc16a4ab3886a10dc1334ab18bc22abe47c82da955b08341164a3394661782555c0ff09212aa60418aa7808e01241794aa586862a8e120830e95430ce419287c0953f053c1884a9d855a0f22330c66100e90fee28c83fb090d06fe03a81bf0cc318bc3a0866093870ce406789c2953717242f0463d8ac209821b7c36f0c7a01d231ac7210c692a660348168952f118c23d498185ee0bd407d89808d0b17243424a9583a607842704a938336020a548c37d06f6020a547c503091d2a36159895695170e3c1c8808292b7017405248d1881e2342370c6e112b6179a544c5e1150f16c423c4a8588c6122a541c41509bd139e22985a489c3139c20684e0950316b42d58a6893870b54342c6851386178253fc0e30927) (ReplayFast.packedGroup 6 0x20a63f888290ee60c645d88337154220943ec81d307860f2451380fd033e20ea614c5c90bba248c4d14c2787660eec5da8355037a24ca612c4f109d624ca611c6d70dbd2e662748b98980330043f84c218c62183c30287a901760b52600cc011055306e28684150b2930260c782f697f3075c0e38a9117f128be51785e6918f0f742b884c9118e1b7c36e88db0e9614f42d785dc94cf032c53387510e961a2c36e8a3694cf032c4d485e115ba16c45334c01981220d4418857110662ec43b9882707f22844385874b180227244178837177e2a3c4164c09906220d44128c1b105a302441b837f13320bdc17a882f01fe1e8c41984a5044a209c1e381a1180d302660d882d106220d4419857117ae1c1c6044bd7923a20cc2de88350b9216242f58bd7156d306e60d8499104d30761bf896505ea2cde2c18b369837306c60e882e983f02e409d4c1d906220d42b88bbe983720d42648825106220a43b9857118361b743a585e70632255c5504c1b906a132423188c689eb11a427a85bf0b120fc45774c1986b60d744994c158ad6305260bc29d10da24cc60ac5cb0bbd304e2c685871265296623184c914b1304623180cb148924a649485e08ac3114c4d14247841a01b413582610ac2091a5c0cb810809303e22984c90b9217743a5874d0e9e1b7438c87010b3a2df4290858d0b0e046c0d483d896f315c41ee8b83023e2de25bacb750df930362b88a30981720cc604ca11104d301e2b88453142224e4380870e81e302a40784c058e020fec23c49278bba249c28c4c03980620d250cc5bd0b12286250dc5bf0b12286a601c571106130064158bb117ff13242f34bfd86620eca5fdc63b12121a2c36c874505b211fc29d85e497f3289c1e04bf788a6147a346c68d0e7d2f3e5e78b3897eb2bac2d7854c97e7166456b85d10bd92f4e34986910dda1d645e94bf1827204ec058810a97df0ee435785a0924b249423c4be38ba22f8a5f6c463090d2fae1ff854d11d21b025f4c35b053a0ee258dc56916352f9e2c48aeb0be217445724be588a614b42b983db1346255429e4be38ba624ca5f0c7570eba1d6c38486c90e32150420285a303f22f7e0268bdd852e08b25edc5b50a992f662e985ea97af1dcc1fc4ad788b22b5a5eac5b50a852f4e24485b11321297e52f812497a313a42fb4bcf92860b525e6c5750b3d2dd646a847a8e271c4c2a640e18a9a1c6c38b86ed0eb2121c2d88b9481b7036c00480e092af2f2c5ba8a91038e255c1e04bcb83ae2f2615983c8978f118c23d8bc5890e2f0e46a86e69783032c42a4bbf9066209c296846309322efc1ee84bd0a7a257c23c4bbf89320fc42e184630a5a0f7429e87070e1e1b94364848707fe13a422585228db706b423d86db02492ef648486809777122457b812497731bb438d472d8a421cb42d24b99973217da2f1c5e3124616825dbc6370e952ed61ab8bb383560ed25d8c32f063e1fc25d7c90f05a929860dd830114c11abe38c86ae975b0c041da89431669186606389770776007c30c41f5851207d25d5c20505ad2ea65d386570e692e9e0a58310971328b45c487369747170417d80cf174d07d60fa8242928f1e5444888670f2603144a3887b117a0fe445c84a70a5a0f7431488ab17462a3c460848f09d2141424a80e310122ea44258bab11aa1c2423e8481140614f425681ff040a2cf25d5c0e30b7a043444888670f261c5432587570a9e083c5d58821020e231410980a705fa0494093808b0346013c4704bab85ea0d2c1b985f50baa20d25d4c4a7018a06b4180832d024a06043254ab5956a0f1a5d3c32d06b221525d2c2b506b20ba25d1c589151e2302314c3dd0a5a129c2e183f11496254436c86df11d21b1c2a6859707fd17ce57a853c8303232c46a85f280cb055c0ad818100ca18a431849479166132c0d780c5094a21ec45c8453128e27f443d4ba188d211ac46944f78916123423586090d9e13dc3074b9f857e0b04302492d925a179a490c5eb124216722c8c5910bf12e764e48b9b9246167a5ccc5830a992e5e46d874d0bbd2e562df84ef0bd52e4e2ef89230b390f662518481161e0f644994b91818a13545b78b62971f23e452a4b8d8a7a16d423c4b8b860e02b432dc305060e155c0a2865b08112dae23284c316d617825c4c6ed0d2524f649e8518970f1f941a287cc970b1ef41a287d692a3126c4a84b83894a13245b785dc97031b1c36f4b7f89362a5a5bec4a508b206e449c4b7b827e068c0ab49358b4a167c22c844f12692de626484530bba10145bbc6c50e952dd654883c296e7129452248f1899223c25b8c8ed0bc12dbe3a586dd09012db6145824696d71d2c36e847896a3221c5a849078562241a5b4c46708f92d9e0bc81870a352d861a88b6107692d9616284670c652d8e2e7832912192d860bb830696bf14bc29e4361857a039c1b04b5d8b6a15425adc6cf0a6218225acc31f064a1fca5abc3630bd92d5632a814496a7119423c4b518f0e216c4994b4f836e0eea5a6c17f060d2d2e26885770bb92d261e783cb08f11b564f3876e88b71b5422d4b47807a2cbc4994b45836e2c0a5a1c5850a992d06372848a967f06dc307436186c20ba259ec5730ad214ec204861108ce02f423e4b3b9126005c00680150e692ce60dd83b49473038c51c4b37841e153a59ac2b715b9))) (q (ReplayFast.packedGroup 6 0x1ee405a87d90f420bfc5b78c7897a30f7436e870b17a2316a5b7c7af0f6e1ed43d5857114221c2c3a583190bce177c26a85cf0f362c2e1a087728fb302d418c87b90f5e1ed43d585710fb20bdc1c487b70ee628442e78b968fb31ee43da80b50ae21eac18c87af0ec6038c3db83f90a5a2844383870b0dca23a43a587ad183a1e9466f87b316de2a3c58587b08f5b169c2ef40b58f5e1eb43b187d90f662dbc05a87a501420f0461e83c896df1eac3b1849918e61ec205ac2ff0f4233543cf87b9065e1f643d987b50ae21eac3d783dd0f5a1d8c5b7879b0392325425e8acb0f621edc29683f119ba292c65880b9041e05b405a82f8992b0cbc2b883dd0bce1d2c36e870b09022f461678a0a96df13546348b6f0bcd1f663dc87b50ae21eac3d783dd0f3e114c25187d90f4a0cbc66f47d989921ed42b887ad0ec602841e083c9130a068464a87d88e271c4c2ce43b188a61c3c38587010e4e16942ce83b10b062f445fb451d89d214723a3c4cf036a1d1a66fc4530946337a544c8d511da2a2266fc4c9145e179c1d8874f0e0224e266ec571125e083c658c5c30a5a33442a880e30e2a0bdc47683891962177a641c00f000e00446414cdb808e012417c4cd988a612a466b47d992721f6437e4cd7835e133c3a34cd5843e0e3c17a4cd3907a0c043fc4cd18b8615c429685510e2a1c6c47686ed0bbe16c42454ccf8ae22e5c6494ccd81620bda5aecb5d0915332e40183011089045e24f81169993331c40483210fd5331e19283270fad33162bc89c8998702d40844c9b99361ffa660c80706022122653c37306820bdc17a821f194e0acc041819513b932fe2de85890ae232dc2cf834b0e460bd44748cbd841e2b4265dc8050602211a491c5710992167c49185dc859b172426482cc9973132416582cf0bce25bc5224b75836a132c5ba4cb78b9215c43d14597892e132427785c90e961bfc3ac85dd0a32165c5ca4cb18b9e1dca08bc5bf09de045a651c571173914fe4aa853e8dc3031426a86e108f52c7606284d51465046e2ea8adf057a2c7208bc4631962046c08b8ca3148932d61d3892899670cc44ba4cb1893e132428d86fb0dfa1b9446a89bd02222dfa657c84305421f8a656c84905421fa2655c84705421f9a654c57119261c3c38588f70e96317a621c5711886324a653c341186a0efa652ca79064a31aa651cbc31379328640582fd1045327e40b82fd0ffd327640182fd1035326e1808840993315c43da4c9786fe0bd41e3821f1869325618c833917961e6a649c571139d0da62e083690c62324627985ee96eb2dd428d42cd948a0b342f04c8f85fe1e82642c5710b923212646c5bd15a5287650e880a99172024180884a9913210c1808800990f206417e8800990b1774640c5bd19010406548810098ef31dc63c880e98ef0c0463b4c838e520c0439541018202020a224c449088e17da640c58918ff1d144748ad098f731ec63e889b093e226263ec4a50936229263dc7af0f66125c3d84c798fe60bf43d2410182020bda63bc2ff0fdd31d61e783cb08fd31ce3d583f9151e1ebc25187b298e32b5c2cc855c84df06f41d4830503d209bc4704c6f8c6a196449981450bae0c1a084c195021131b6063804f0255140628085fa94e717242de858913922e743a283a514e531ae34488cf11ee1d2c5674bad86362eb2634c0cf01861eba633c4cf1251319619c832d1095298e2e48a6298c70c041da4c61924a1462070c3f10b7e127427780e10b5e16d457741f785160a3c0fb4c5f9482177262ec5cb0ada177a62dc47d18b316d429e4b3d8a762cf4232847c96b7083c116452f8a5e2d6a619ca4d12e913162628c3298af16cc2ef4c5581f604e20c7c13b031e04da629c2730a42146c04a81890c1d314613a82710a9d02fe0ff82050f52181405f82d4988f07fc3044c3583ae071c0414c09811a023c2d24c0383a60f22600c37f07860f0460484608fb323b446a84790b6217923b9cc01101a1dcc3ec82fd0fe11d1e3a385e68fb3300c41988351762209418c87f1066e2a843ec82ad188e0f2462281a1105e20c44138c07105521b61ab886d098230d2627c5cb0ade177a436c5e10bce17344364c4d83760eea625c3f9151d312637a84fe81430acc1558985078602842fd4c478ee6209c253882a988b076c1e44c03906220ac3b987f11802203415a8add0d0e236c6014c0b8ae22722601cc031815310e38689c892db23b446a84c912da2dca48ac49b01d20ad4065891515b931060ff82d2987f0a8c436c57710d930f61c088fc9877038c1f78494987306ec61bc4a50992146a5ebc5b9091524ee2f7893b0a352efe2e280e916170fc45424a9d8eae1c2429e45f38ae217ca463c0bd01921812414c4c312651e8e575858916151dce41387a30fe220d4414882f118e20b43b983f9151e20dc2e48c03153a2f5c2ef48c7905220bc4188c03177e20aa414c833106214b46018453105220b424e83f115fa0f744154829918e20a441a48c7906a231c4154afd8a7a2bf41ff48c78ae20f7426484a3118e179c2da8a20986b133460b4bd797ae1d1254ec31917620cdc55088250fb2074c54e4c338b9a1782618c5770bcd10962f085df084a13043674c2f8b921a3c34888ed0eb217842898a76985b16945178a310e5e130426685cb0d66309a615c8d508f1) (q (ReplayFast.packedGroup 6 0x12645df4b6b894a3042571c5cd16d50b061608ae282470abc0914c1d821a1da2483c345120d0fde02183f6981f0d0c0b9816d00da052c3664be587660eec1a781bd0c1d1a8644b800d0d412d0e23284670c221afc20483f316852f8651686950c751b6e26a86da97b714b423183f109320f742a88b91984611f25c2c1a102692e0624c83f108c614b41ee85410e0e1c3c37286c911ee122c200847d01c6013405c813696bf30ac3614af184820c5242ac31b069a2152562c3f1093a2ad622983fe8c3f187c39e4a5f84560f1a528c07900ba042c09c4a1787c208142a049838942297a350c897002e0054366467f8ff20384400466b90ee191e07088a68b37166c638462f894a13241978a6684b3019c0048037005e0964128825b0622029421c8161029d0ec62778b8886db024c04885a0859b1b944748bdb09150b2e1ee847c854b0dcc17a4123841a2b1208bc11716be19aa08bc117142e19ac1d882cb02462e044504123808203842c485bd0602114c25482dd01960a9459782cd0a5a2f941ee898313fa2ad423e8beb1346168c2d88467087a15a413885eb15da2b9427985130c8e014407a840515b2048a166c0cb05ba22245f085b108ce22e425480cb165e2c3c02085890b7a0c0422984c9059a303c2b58577090224f413e86b508120f7c27986a10c220db40f38ca4854b01042c4845309521b7c36e86c711b61c6437f89a30b460a5c1388a5111122bc40d481b90c5e19fc1528b3d8af222e2578c9391171294629683dd080a29442a049838e4a1c9c46a87090d8a2cf45e842cb8cd6045c50b83b117220c0416585890b7a011c3bb878d05e6260c568834b0ee60fe638b875915e10b2e07083f908a60b2c5c243f987f2229c2c485bd113a032c5f085b10b6a153c38b8759156e17aa5f0cb7311712e462c485bd022e0ec436c88e9123a153c2d785ed171b0d2c17a4117822e22e45c681170cd6083c5c28a16971b045c45e4b8588a612a42de858915a21c5438d88e911aa1c2436487231346228459ec52d01960f745978beb080a280c021843d009e28a60ff8b3c822f285c2e4866b00920fe422984a9170228a426488b70b7a162449e84e9091e045c4534b8188a6227c165889c96f30cfc3b94b5f913e22dc51488bc96831a2c3824b0b8aea248c4aa89a2859716242e4857113462e4c39282cb0e12324a497ccdb125d2aee54881050105285e3358805101228a43ff4385843e0e1417a4a0599860bda335c3b10ff219ac43d492384062812335c84f0ef60b744388877094a032c43c8589099217242b88c851952248c13881e7040a32e410b84670cd50ec650b83b0859b13242e48453095216f42c48aeb185224f43ab875d0eb615ac2bb88d511da1c0436b8719059a2df42d185b518a22b9250bc10d15760bf450b881c957704344028a17993e28a450b4ab58a5a1d6c5f086d7197928d61e083c3055630d2514c4a90b922de250bc65f101103862c480e09227261c578445588aa06f429048fd8a5a28a23c0c2f903360bd23b4cc77191e1e9232fc7b905fa2082209c3890bf10ec640982fd0ff10bfe24586ed0cbd0b1e1e483c1070230d208fc46309aa031451a411187ba114c5c089fc8213284454286ed0e1d02d62ba8203142e273a04dc0c50c51025e05a8449012e04244048795191621ec45082fd0196129c4108cd506fe17ec17b819d01060acc1e38ab5192e068445987d30996244a04bc449016a1e3465d880505fa207466a837f12ca17ec36882f705ea067404185950566103c20a83c7156a325c1f4850d012e026c06d81030826088c01c4109889202d42b881090efa1fe4669887105fa204c66a837f12ca17ec17b8c0109d2067418c808305660f1c55a8c97034221d43e384c9094a24a42d886e0821315c422480b502121e0464d8c9f19aa0dfc4b285fb05ee30040ce831912820acc55a8c97113633643e44109889202d425383dd058e1db408f810901420f041e4838106f230d43b98b910f79042608f82c70eda0f7405a84a70ae231dc3f982ff0f7a04245bc88031896129c40084631982284431485c307e21c1c0888b40821315c42d785cf0a7a1dcc1d8838906222e9c401899902120bda17fc3330ed1047e16383dd016a129c2b8831905fe31dc08f87bd0ed3135437085b113c5047e18c8571023e177c3a5870b0ed1047e18c82ff0fe615c466f880307ba129c2d785b10b9a173c29e87730e1e0e241a188f713321f5c23c847d1002134408f42ff8632129c2b882ff08a62de466b85cf16161ef217fc571094e0f7417f8319100623f43de81db06821dcc2e789e3097a13442618acb1002047c3148806823f1fec3b587f507ba129c08f80bd01922aec38786c908020fc44034abb87ba282c5af81fd11a5278e2f2874b0dba1c2c5c648fd894e0f7406284d509021b7c46d87699422201a17fc3190fae2e1419f80c509aa1dcc24085cf0dba2aea163c3dd016a129c2b88bd10e960b1c505853d0596278a112c22505e90b1e05a80cb05fa0c0422487110e1e1a2c47b8951058e120425e84c909aa307417f8c3d0ed20f041e4837f070232743b888fc8ed30ab43b480a0987b0cdc61e42ff86320bfc61ec20305b1307622480b5108a31dc6418c890f8633540e48aca85ff2e1c17f8b6f951e1f6602583f885ff1f2c1a287e2816b) (ReplayFast.packedGroup 6 0x356c317887f10a61dfc44e87ad113d356e18088a111221e4c6ad4d618dba1bfc5094d5f8ace21a26aec571115d1eb62b88ccf181a1eb410281ff05460a743a8874f0d661a2c3808c63184206245fb4d5b837612940658a490b5616b453082d514d2014434488cf097e238c38086ad1a522fdc626818709fe0a744324d59915a170c45f4d5799860c426aac5c510f1354e45885c5103531be1508c4c84ef31bc13b83049aa3227c2e188989a9f22f42e288209a9b205c2e2889e9a2f129c68b4d41916e171440e4d3f9a7e35026a5c8430b8621226a4c8791a8f170c4394d459162170c4524d43914e170c45b4d3f8b8a34fa6a0c81f0b8e22a25e5cbcb115534fe2e188189797170c45e4445888a2f2a678c44519e10a162228284951b111454642c7888a0b1a12fc44504bd28d62228a34994f11146534101888a040255dc4451575255e2228956992f111464b4bf9888a2fe2050c445014130d62228c34960f1114583400d888a003200ac445002921662228858944f11145134861888a21823a1c4450e85005e2228016952311145484a8b888a2a2a4cdc445133526162228984930311144c04191888a06424dac4451369242e222890a8e77111439d4961888a2582041c4450105072622281c891bf237c1694b598ee60c6c5ac884a9a7b22f419788489a7716ac2d384c91a05328e65188209a73203c2e288489a6f1fb419b88c09a6b05a40b984b902a134ce0378261156600cc0b947bf8f7e171c3e54d319042171c4554d2f92f6212c19b87da9a5b31943e9832f0f851b4e36988c09a4f129c6938adc9a5707fc1044d2981960c045044d27921e345a692c5c10b7a207a691c8db0a792dce19582a112f22b72524c5bd0b5616a444f88b7117a15c443c84a71491225e44b8b729a431a2c56e4d1f894a347625388749493345c1ee8a488d0b1a141694d1b89b612ea68cc90f15b92c2658483ba883b146c20e851e9a2b0d4c68a4d1787ba27da68ac31b07692f4e2778bd2918728444aa859c889311241dc48938ae62b92222c4451125223e3368afe911707fc61048858656230a440c1bd10df0a8c1dd41b388b206ca223c1d310b911162238445110a21bc4478881111615c450d88eb91d628424b5c57112d5344e2648a668cd303a45944207800a19a41034d11854215e45ce405f80be08b2687c3f1090d34362578c3e9a17079c4704d098aee135c2f34d078af2177a682c1d3077d033606682da9a070f742b88479112f25bc2ee44498d5e168a223c449112d11162228447091d0be607b82f8988331043044d01837a18e2641c20d190532e615e8cb892e714b41f88973142125ae264896b142133fe19789c8938f0bec15a8359138d268622989a0995f162465788030fca33f61508af4995f162433f8caf15ea33ee67d87e2995f0e741508caf19f703843ef466b916e19ac4574cf986560ad417d89b19246080c4d84af58aea2bd267bc8b919ee33e44254cf7917a2024449825f0fd6248c388868b04060e741958cf31042087417a838910960a8467a88c10b1233da57acaf5124533e6449801117970d045e58961146933de2cf87250e12248c45c4cf58aea22e2679c2b505f60b4a678c781070a020a677ca0b0e161c9c229859c99db06140924ceb913a032c3da42ed92862362172c2ed0b5a0b92674c687119e236c3a589e499cf0cbc1fa4ce58eae17b2341c6830249263e47280e31749097e1a1823f04be263c0a4831499c723a448e8a1916260fbc55b4ce191ca24745d28a7f94fe17ba28bc6ad0e4e145c1dc49cd81a20304078c9cd01e1116e301845a99470cbc407425f8686097c32b49938b12328a4c7c01114f60abc4c745658b922642149c29307710e6615a8a2c852706ec1d9897d0f3d097e11f801113260d0c0378069002e25844cd8315032e1cec1cc81f70526097c2b24cdd908a20f442680e11091335e2b888a699a72bac4034cbd8ae2151265cc363138d2a0e2078a829353232c47689a905a924c62078930819b03343d44993868605344c94a2981962eac51482d69963032c23d4ca9817a2b82652c379061d32561ba8312991f08043d44c89856e30f2641c06d04d531e62f782810bd531de2be83dd13c5317e46a88ed18bd31d62e78a7911f21792639c23d04c12a4e0a68310850b01141e483c3050a02745494c718c6a314e32280f4989722ec1ac881c985713342f34c298b9231744e485e10af613044994c2589aa118c24c8a328cc319840e04c23869617ea60bc34306212e962e08ba48977053425d4bf380ba04c25e0c43b17e5136659784d88db7031436d411189460442594c2fd17810fee1808b28858302f416043f5899217242f08745123a2e5424b86e508c616fc27784870e961b7423c874f0e020fec4c88281137a0614220803f0a361464049860f0d7a16241fa4b338546305a2cdc43b0b3521b61d0886c87b331d41ec4935966624d226cc43f09b12cc65988c52979f0c045e74b818b862e0208dc5bf02352fe61a28bf8982711046094ad788762b5a346c2fd0d19304621f8c248c330c0430c4aef8b7e2bba572c43f15c9215617d8854859b170c166474786661d1a080c00f0201296624b8a58848f002c12344f58ba613d25d4c34317512e861e78ba096030c04580419199b60642532c32914c9245617e8914977f)))) (q (q (ReplayFast.packedGroup 6 0x366c06787cc832306446b5867e832306446b58d72832306446b58d39072e1f2c44c88730cd706d46c3439789de34ec44f8b750fa106466b58397009a016c02e8d731ad6336c0c880e301f6020c1c2877306a619ac57988a9113221cc1ee845316322b9c202419192d22ab40c88134955b035c6ce43979ad635cc66d8d6b1b3e03ec0718d91155a020c0e8813b01b236846578703113e1b446738cf7072d32be27780b91b06364c10e86d11b161bbc374834b19f61a2c3ac866b0656080c6cb4aad843e0e143b98353155a2bce2778adf15e61d7444f86ed1b252ab64548caf1b160a9c556871e9b2726f46c94da181f622a460d821d1b1632ba6cfcd91026e25a406c8d9d9836360c3814d9b8f12063c09d81a103a234540418385105d36664768a549b2f26dc16c4cfd8b1233f26cac045026d364e24683f110e1364607b80d7026d19fe33f880699f733ec3f448df8b6616bc46f4cdd8fb2337450788429b1f06142444a4d949a020a6bac1491ae9363626789a88a2b14541da4ab591760f7455a4d8b841608b415382af01052e4623183dd1722286a30ac4631b1222bc38a83dd0c29362650d88ae9b07036406b8d829a7736240708d3a9b1303844384d87899635845034d39900a34e444e4d8590020cb43e54d8381c21a9a657ccaf114d36061da83b301220a643304d7f81b235fa6a1c1331a85035601380d49aff035c00c4d7d80b6036409981311a870714041413380ba04ca672c1c51a8530065538c0105e5163e299858f0c6633925a6c4d5169935ee45e8d3d07e928de46588d5146d31e663c851b0a322c9404981be9aeb07140b44a99801e052c54c80829a6b34d40cb816898cf06d41998c669acf17b42f885c909de22aa54bc4cb019e2a5a6aac0d90e51354e05480d4828f083439040af828e02ba6a8c4ef17d9353e01f8043150a1e0a066c0cd05a525ee4bd880906621f5a6a6c26f076535060d5851a9a7f2ec45ac8808924b24945094af389de2bcc48c89bc9a6322ac4508d310fa534ee4398d310f8d34e645387cf1a6313bc5ba4c0588c61d5c3ae88d50dda3012693c0d701b21cd260dc0d701b21c7a5c5c0d701b21c825bac46316e92d3606785c9138616e451949bb969a2e2a05bc14b016d014e20089bb00a52dd60678b7497971fac1a287d294af0a043514a4d81b2015c099c1d1026525962bc8a2e92c729342ef47ad8b060a5c2f144318862137a2dfc1dd0396020a112ca570f5a16fc4b18965044a2dbc69f422583c20dfc1128acc92cb295c4b187ad0b7e25946a08d4d1aa6353c69d8d3092cb0dfc17b896505ea17ec07f80fb0522306a4b1c7ad0b7e35446ba837f13321eb43d987ad0f5e1ee43da8d3b0f5516fe69385bf1ad6258a25dc5090975295e5e58d671a7234fc6a08d4d1a9e1f646988a8f14ae354a6a8c7a10b8a1eda6a5c135027603f402e80829a930d5414e83b29a8707440414d319aaa204a692c3431a612f2e6b38bcb1ad62f2c3d687a50f6a1ebc3ec87ab151e1ecc52b87b8820b020c5458104979716a42d38d4b1a862f2c6a88d490ae20cbc1ee8a2294af169c19784c914ae34926bcccdb151626026bbc34b0b0613a42fe4d758f62170c3db4d3b894634ea495c92b077535ce6b98497094621ca6b9c899093a21c2137c1ab04dd35be5cd85de9acf359c4b14d258b560f74251847892c734944b14d678b7e359c6b5c0ff0fb212526b3c7ad1a4d356606b872a9a8b2f443a5497d92fa1e92698ca750e7516fe6ac85bd0b7e22a2693c7bb0b7a1eda690c45d1675346645083251055222e44582d2994f003c00380110f2a18bc3954ca590820cbc4504ad581c62b5264bcca700920a9263dc8dd0a85300610f808295030c8c3e94017801a005400b871e94d7005400680170031292600a801712d7003438147bf99d20b4a201c44b08051eb6524810d0b561eb404b896a8f5b1eb42d585ad18021f643df8a8f1a9234fc6a88d431796345c66a86e3194a34823dfca810f7e1f643d68495091e35c40ce8a8d14d52a063d68c01116634646a98cd5194929ae3d68c010b5616b453580cb094a2a042648a69063232941c083c09503353c4a38c970fa529ae3d68c010b4e3534450887106fe29ac6b583c08f7f1eb4600810d1a8a31ec3df8a80980329242d5896b918222ec43e85711acd1eb6524810d1a621f642d585ad180235cc3d68a8f1a9635246a88d43065e349a3d6cd730b4e35bc24187ad108a25ac41e47ad865e3464317887109521eb26b7cd4b1ade35426b9cc010fb216ac45c8bcb1096228443d8a8f092a345c45980e30dc6187469448978992225a6b8c047009612526b7c62f1a89329618c83250ee60de465283c10bf2158c15680a10022090a535c319064a0cdc3b987e106f229aa698c0971439300652485ad118222ec45186d31801346668c887498032b7447c85a70ca51efe1ce83191a62300418c832506721dcc3df8379062217ec0a681490a1935b644c85c7102d35ae44e889f114215c466c8ccf0f92080c1a287e0950335445e580cb09922a026b4c6050de613fa4b5c847109621044b5884897f32fe45834d67917e22ec4518d659422257c68b4c0192ca336c6004d318f2a212c6988c0112c9358e4878d169a3316ac2d6889b1a32226c68b88ae9ab722bc50888b08f5b06ec18085a708a6) (q (ReplayFast.packedGroup 6 0xd641f480f1021a21ec3e988b907ba0a7c1a18226831f03c4410881307ea128c40c8bd50fdd00a601487f300520e4c01480f1101e0ad442584c90b9204341b4884307ea3194421846309de1dd441f883d180a2e540c78c7886d300a4425884706d23194531874b0dba281c41e4369805220f401487c301e2203c42382b5109613242e48839107e0f741b483ad07b220945ac836314aa2a2457187450e961d5c34b86dd0e1617b458689b9060e2b8423c89fd0ab205142da8cdd059e19642a1857b0c190f664df825f0e550eb6425805b01b2083421881a1180e21221b4c84b0fb634bc101857d12ea2b7c3a5418f8df61b944848d510a8e2122014cabf0052128c3fc80d389460d6417d887b09920cbc54d87450ea22474359851514ed00a655f8359031e20242e484c9005206d41998a630e8a1d443a7891d0d661c042f683b70b321482014c18f10122afc1ac8029100219fc3fc4029831e1ef406988050ff6120c40484c90b922afc1ac810d0c821fe43b98bb107ba0af454d802915122b8c3a2874b075a1bf43ab86970dba13cc2f689b9060e09ec2ac876b0ff211541ec836901562d52320c809137e097c3fc88050e52016c06c820d08620684603880681a71f5c40484c9021a25ec54d874b09921b745a4876b0ff220141ee89fd0afa11e456f8467004e07f4320402989922a6c3a7870117821d2c36e8b4906b217243a2891d0bda34043a886b311ca2ad44ea864304ea034c31885b9173e29140148478831f2afc1ac810d05f60fa40c785c90992279c1978a9b17a61d121f4c1b505d9063e448879310ce2afc17d8359021a1f4c0c7811b11561dcc5af80e307d21fac4bd88e111ca1b9448e89c71aa2359c2a58b7087d31e5412f8d27026e04d402d8d430e6a08f40a58314831f2afc45c84830fa61e54448879310ce0bec15a810d10f60f7414f818f0ee62d644a486810d521b64679863f05aa2ed468a8b6703fe02e40d081bd0c0a352c1368630831f1e544df825f1a4e1cd402d806d041a10c40c7803903a2020c1f482a7086627ca14fc8910f26219c17d83590fd625ec470820311ca33cc14f8ba4957f03c43f78abf0946204a55fc0f1157e20846518bd581e2132454d87450e961d3c38086dd15c21d44345891d103a2054408876f10260f744fe845508f203442dc8b6909d229dc1d68c4115fd2da63ec848e95bf1c2c36e8bd508f1279e2648359056a0bec673832f13ce0844441885715361d143a8874f11ca2474359868b0e022e944e38643176a2364038c0d100e124663f588ab11221e4c433835905f634bc48c4abf9042206467387ee93a7097c3944393894620f2113c2fb056a120c1ac810d07261dcc2ea8226934315d422989d292332684470411b86b20bec15a89e702350bb617d82ec844f252434086a914ba34541d980b903420a5c09d8135008a089c0718d4b0e7e1a3c34886990eb20c142f6822f157d046e69184ef08c62d7c56f8919023603b43af83d10d661a2c34e8a5d01a22da2691c31b0baa0d6417d82b513ce220c42b89490d021aa437d8a5d13a234545da83b301a203040de826f0d361a643488757174a01c44e349a186b213bc47286e5123a271c6a885f10a9621e44d088b6853f1a2446788f70d5a2d9c14f4cf183ce0862069c2e701a60ba24a4c31b0baa0ad41ac88e50d2e24745d28307161a17bc05684b31291238634086a911b22ed406088e092ff03441f2897f0c7d33762d88a7e978313cc6a04b698baa0c6c68a8d4d13a12b1e1dc852104ea2f02543c0d107ca18fc4878480853f0ecc5da829f05322b1c079421181823372038c07101e608445634643837a0ee404a85208c7f03445d540d39a02034c23d85b119e217b4322827f0c69034e68080a901e6190c322863f0c6a034c13f8029150d2d9e0608b6880e3184430586050c8a03cc039807116ce0da42e88aec9a03110421f85f091c30cac17d86810d52236467983b301a207ec14f829911c133ee2c48af49343080c2ba82a113422b6a67bc2a718e529fe472891d14fe1cfa06ac1e701da0352670c8670b922c820a7c30f029e0c525e9c35919c12b9e0da84cf15cd2d7e5e9873e87ff0f745af83fe97c7304c5f185ec99e3118c23380f295c303045704cb58946284a0a7c197029d31862d88c6096e335ec4544919887a11044418d51123217c24f3c9e70f0500560a58af100290eb62e483ad073e32d21d6c5c914ee24ec3ab83ad16e133762338a6885db0cb406782ed076932be2ea8772937f035c4df4ae786662b9a5bac0cf11b12bce0d58d0095cf23cc54d4a87950e17b255ac03f00820b924f3c03f17a6279a556c0d91ab126fe07c80b68c83182c32080d28e2f024c330467f89de132460285648ce31b7c2d78d22886301b40b98169007212e421841918fce0f743ef40f18322202c0c8887d0322228c6b588ad08c622d424b88bf117614b444a886b0f2e0b7407883f117020f7455a84530d821b0c57e8beb11d223542b4858b11fa11e45768671137d18565c088ba872f080c16d419199ba336c0c888b11ad622941cb805d10ea089c6c487170eb22c64678882e81e30fc4086846309320f745c0840103fe081436086c30dca2354542848708fa061c05480f0872f0644401889b10ea35ac45288af116212645c08d890c2a1c7405c82cf0d66) (ReplayFast.packedGroup 6 0xa26059831683eb207c4c9881c825b18ec1a583a501e204b417b82f501ee07cc0fa80330c2107d632086f6825b0d2c07885170c220d4c3b9834b05ee03ec07b82f5154e0e942f4853f025a0364018830f0512020c32181f5055e09ac4ad845d0b01190e20a8a9e8a2f0d2c078861106960bd410782f701f603dc07f8aa70b920e7c1d2839d017204b4321834901be00c44c0886112b6112c28b867f104b303445b467f8b9219fc65f88768cff30945ed87ce8a2f335c28b464f8b122e72321c34b05ee03dc1d285e901b214fe368853f0c8332fc381463b874a1edc65f87b48aa712641f88a851772154a308caa7130201740ef813a8a2f29cc45440f18bd20e7407885171005166621980388b1f06dc3184517873a17a407885171011159638085108a930af43b945178bd20e7407884c90b9200a43cf81bb094a159449d84ed09e61fe41ce85e9005215243cf81bb0a2e284a2b2c5e9073a03c41ac87ef06960bd4403820f099232144024549822e1e7a2a3c03f18e114fe1a58c4b199a1bda28bc8090b921fec3fa876b0e0a1bf435988ed052630fc2ee4511996a1fe222ac86509f503c607880290f4a2114420884b0b92032c423857117060f7441e43b184fa153a1c9c279047103c607880290f5e226c64d8ca511420e4c1ac881706960bd444e820f0ae2115444f439396721aa448e85c90ac903c601483930ee62d642ea83530a8e2c041fd80f1036e069c34088cf110e216c3c388b3123a1d2c52a8b1f1696130c5f1439387260d2c1ac83b11166206c45782f5116215c410784558b1231fc67f4449919626a416a84c316550fa619785c901960c044ef8977119e06dc3a58a9b1696305441443b187260d2c1ac83b1060218bc41088b905ee0bd445e80e3041e16246948ad10dae193a1d8c0290f661ee43d084c90f6a0bd43db820f19090e4e0148547076203c41c98d2c876322cc2e488af116215c4575898719fd0e4e014854701960c0431784a5037603c443388910a22328c15a868d07621d7c359868b0c3a1a541c98a3a87630c0431782b50762032c0dd84a50d1a039c07288910f26219c1f48a3b11722eac0ff86050c12184435d88bd15d611242e885d307e61b3c57680d3089e1bec290444988a6162457584490b6217442e9829d054624cc2638d61083d0fa606581bb094a1a3407382b506021a2446788f70e021ab458783e9098e1152288c0290a8e34bc1808ca70c5e032c45c8d3d0b1214b4288875f0eb6187436b8a091472153a288c3010c5e22e4448879310ce06ec25280cb15d616c42a4873b055e145c0fc88ff10d209042b3858108322f9c28888d717d1145e57585b30b120b5c467853f053a145a2a3c7b30f7225f42e484c91536151c3a2453f8b122bac5f3844f0ba216bc2f888930a7e16722b2caeb113d156656e8c8f13bd03c60dd84a501960c046318bcf0d521aac35685b30b720ad415c82bb123a232c46a864d132217bc4fb89df06d203c450484f300562c9a2a4c08519b61cea1c9cbe9077204ac173808d072514462c48be70be20a742888bee8a8f247457587b68a2b16cc16c43e981962c3c0dd830119622f042d883e888ab0d643408689119e239448e88e30d5a0b9c09583b904e227045f14211857608421f4cac70bd90f662d885d109b10eb60958bdf07710e4e00f81e714790da61e783cb10a627dc3d340f1807e1dfc6948760805300a44058029114622d407884a310f903c601486d31182228c45a84c9109a03c4411836907261aac46588ed151233cc29d85e687270bec15a84c9150e084444a886b0f2e2ed41c987450ea21d3c472868b0e0233cc46c81ff012218241aa860f037a2cc41dd439385f60ad42648a8704222254435879718ba17842f385cd0af6102430881ff13fe26ca1b4c02911750246013873f0152024214fc0c1175e2d9a113c94519e5024617d83b3076a1cf404882711a1500a60148803005203c440d88451166226c3c3885b110e0434113832f05f60ad42e483590f0e216c443846308ca119c4528a7f115e1a043a28cb318ba18fc6798d2b19fd089e458818f85f6172415a89c3065e0d642c782270d021aa43a28cf311b2063c67f8a9b004e030426184d10412291c0f3863b0d2a271a113c2b506b2239448e8909138e15242f6418f86b20ed46c08179164a246c5d2411b85f60cb41d983b51a92024406ac1a500e1034e2c488e9123a2fd205fc5d506362c6448b875f05460a74359868b0d3a0ed416a8b61017d03362968908817f033c33040718c62183c05f80cc805300a43ff8029108203c440b83591142214c3bf810d065e0ad417d8ae700e222642b2875f0d161a5446c82d305ce03545d2407181e200a440b884105f60ad4450832f06b221fc429877f113a01c4354874507660ed45da81bd185e29c4614407190820bec45085c917a500a601480710fe6043418c884b07ea210c42384c915361d3c380874b0dba1d1448e85c90eea20fc41e84a3140e31e42748b6880e300a418c818f06b201c440485c909922a6c3a2891d19a501c60148319031e0d6408683e900e235cc08d89e71a621dcc1a1891880e30c640c782fb056a0d64078810d0906034c11385c909922a6c10887450ea21d3c472891d19c233743598701138e2e9436a8b2314d22ed43218070844f0c640c780d30906))) (q (q (ReplayFast.packedGroup 6 0x18be0088d8a8be3171c33445d3844a21522c6c5c317b5154e1928c748a7f089459443df86860f7a26cc5c30c75134e2e188fc802b0d0c00a4473860218ba22dc1dd17e51146112873e87b3089439e43b980ba08b21d6c0c106bb0aec16a4359854606c60d883ba831f06dc15183b8825b2bac2968a9c82430e7469f40f18192015409440d389a215ec2ee40bf893223644878a00800304b4078850f01a622e43c5885f1112201405f88b7065e04841ac800082430cbc2e4812115d61d4c59a40bf900a22dc3da832f0b92222442f878b025a03c428785e9017e1dcc1ae881d1896063a1aec589065e336c6b58385114e242c43b84990a7e2d343f387cf04be1cec02e8d910276036437b40d381a622f40698451025a17242b8835d065e33fc3a28751123a1acc3458b23112616321aec0d3100d0d6e25383dd18b614f405e80c90a5d034e228812d0b120eb440480d310420d6415a88e107b217c45c4875f0eb622ac34a86d70e7e30ec50c40d381e2114440480cb19fa1fac3ca889110ce14b42c4810d025a143c1ce835b063234b469f899d070e1cec0e482af08e60d2c1ae8aeb0be216cc2d885d10ba613a406986810db21c1c39182d71a2e07e46af845a81a723a40698ad307de083c2478afb153224ba239c7950e760abc4ce81c9136a2ea45528a931a421d521adc0f11122219c3c9812d0a1e0d6c269835d0196162457585f10b6616c42e884e915ba1a0434480d311ee0fbc26c848f093622aa1aec89110ce1e4c437435b825a0d2c1ad835d05ea083c569871d0d661a2c23944518aa622f42a9812d01e2143c414888f0b9215c467f8745123a2c8c3a8832f0f1e218c40f835901aa1142447c5c90ae233fc3a2891d16461d2c38586dd065e15c43db878f10c635ac454846310f20f743d1849915c611e429e8b67040a13442974829900e154e09680f10a1e0e742c488290f26219c44887b9101202fc67e87730fd6223c69687d309a60d2c1ac88211ad6154a414c0f109f220a45d8412181960cbc2e4858915d61d7c3ab86b311da26a41d981210769124646588d514510f662d8812d01e2143c27483d9092222aa22dc53d0b3e16741f182a308b5124643d87d91a2e12444c786d887b30ad4065849b01d228b45d1868f11aa0f62470c89110ce1e4c575886f90f60f7425380cb0ebe1d5c34588d50e12345c62d85b91451163e0d3858e809f129c1ee8a0b080a14f462d804f0a6202f4103458d8bda0ed42c681a710dd235e15a8adc91270d6c1ae886f8f1e218c403847393be2b7410281ff0f523084331886e875b15c42e4812d0a5a13e41978893196e334c1d7875f0eae1d6c359861d0e1223b436b8c930a7a177456981f908ee11cc10783ac91270cbc1ac83a1197e1fba447c25f1a4e07541a1813b00b60fa439a44d3819e0354371875f15d616cc2d885d10ba60b5446786ad07660ed4151829d034a24cc1f184d308fd0356359868b07660ed4151829d01a9154e17b82f5115621ec071820f0aa520fe24c8a00905313e418c832f066625ec3cf87bd04be0754414813b080e016c1ef872889f316242b885c91392310c4c98b930e8a0a8c14e843b11d2247456985ed0082079c1ac84f88cff19b410b4673861a05a22d1c1ad018a168c3214663834e2cfa2f1c68b07f61dca10cc1ed043113ee1e583d10a7911560e4816e88a317243a28751123a1acc2f68a7707660ed42c6817d05461982203c25f02e605b4036814b0e510fa60a583df02d90d4e5498b3a82432d2c261829d034e0fa2000c5890b920d4c1ad835d00020a8c57f86390df2048461f83e919fe13443a28a67123a126c27d8b1287d330fc15186310ce60a8459986b50e8a1d44299855d0d1608e415c8adc8243032c2618663156100061ae835b019616242e48001080e13442bb8a671352178c24d875708a21154589400186ba0d6c1f480cb0cfe06dc1dd86ab0d5a23b422489a90c9a30540008619003e130c306849b18a6048233fc35d06b60fa42c485c915fe198c60c856b1739198e06584c30bc21d443a5868b0dba2b744d2865180561ea20c7c18f15d61d7c3ab868b11da236423785e087bf136c26e80148303129c53384d1019606041ef84488b471944092444991da3054224453f8662344205fc2b706a602fa27cc88f042d04b6096839d09f2322a28bc571100913e61ce812d19820c0460e853f100913d62b883dd0bbe1d2c36e870b18b50ede31488b8873f316423f412d873e04b440382fb103d04b6096839f09ea19fc1db44f5900a0bec40e43b790120bec41043ab80ba04ea1d2c2a117990e7e096839f10ee21ec33f8878873f1f6428b8a0f074a202445c88bd073e22aa1d2c3a5100e22dc45485710932351467f43a58b9203c4096850f0cfe20143c5885f1112229c197846309320fc42c483ab09ea0e940698aef0aee198c35487230e8a13e43218b33076e168c04981c09053035c6aa47a387ba15c45cb8cbc8cff15c41d54643866624321d5c5c914e60eac3d14641879a0f442a6463b88c61264687453f997e15c41d58a728a2f1e7c3dc832f0f6e326453943a58b922bac53987570aee15ac47686b503eb130c2f0412d86b204b40fa8820873f12645c082cf172107d6096834b0f720bdc17a80e301fe083c45588bd0b12154c43d412d873e0e941ac812d03e9) (ReplayFast.packedGroup 6 0x2a4c0e487fd0e52137422e8407006a00b421c825701490e860fa88d282b71fd43b587fb011e0b741a5800102b606b40d381b70752108c2e585cd0b9e1dcc351826d074216a42bc89910495108e0ad834b0bf2160c21143a18bf21f5c48d83a088470ea440285711add056e1a589991002126c04785fb09d217e40ad85a70b9e1dcc00e83bb0d521b944de824d81c6263200ec7fb069609cc150801d083d056e1a58999011e17e42c1842302b609cc126442386962664400846309362c7404785fb09d217e41a881850ee6107c1dd86a90dca26f42e18806883f0a843eb891b133a0e86551859482b7056c126c3bb0d5623b4329880482b7200415189b5100a1d1447482f5100e083c2e18ad0811f023c1a78351069a1fbc1fd88cf0e96032c3b78811102a0c7c1ce810d0ed229540fa84d1182a2ccc5a28932811f023c0ad835506ae107c1d083a3065e1dac3fa8803094a132412685cb0b9a176c56b872c849b0cbc40184c90846132412644238a2e177220fc08f02b60d5c1aa839d021a1da4211856508e6235c443885b0f0e233c356874b083d15962e685cb0ff61dac3fa8803037612942648ad70a421c1437e86b311da107e4c8841e8847023c0ad835706aa0e740868769084611cc46b888710b61e1c46786ad0e9630544c881f516662d3c5a84423811e200c0dd84c90bc209362b2874e82b71fbc239881a811f0d2c047815b07420cbc2ed87ef133220042fd85f909d2160c39b824d0dd5056e2e685b10b4e16cc1ce810d0ed20d2c0ad87ef102a20443b780cb15ba26642fd86810d121a1c467881909d21b9447188f70e321d2c24d8b7f132227fc2ec8627166615fa0adc5cd0b96169c2d9850f073a04343b4834b00020d541ab815b11ae1a0434488cf11ca1b9447188f70d5a1d2c36a89910c4e126c211841f1332220a20fc5cd0b96107a313c5a70c4e10fc4cc86788c4f04341b480cb0b9a172c4f38b4682b71fec3b587f5133220042fd849b01d213a44de892d0dde264459986b30d6a25e2047c773073a04343b4834b0c4e0c641d083a306660cbc4bd876d0ff61dac3fa87bd0fde195c4cc8ba706aa0d5c39488010bf617e400d806d08c6126c07485c709d2141c2c189bd17761bbc37386eb0c3a1a5438c812902b618c4042808f0106168414682871355056e4638b9f02b618ca313c39d021a1da41a580010c4e1fbc40a88110ede089406589990bf617e440c84e90b06118c24d8a67121a13444f389ff0d4609e450086cf141e194c40e4a0f81961d443a5868b0dba2b743288950940330542b587450ea2157434585b715b9275653384d1019627524ffc17b030a2eea4f3ca6709a2032c0db82a313ab18641dd84490d55189e1a5835506ae189a4d9cc150196299c48684d1083d189e28789990bf613a44968c15132207d42ef86270e6e1bbc359868b11ae1fec3b587f50d6a30fc4bcc58f0775189e00089b3084620044418627187e235c0db89788c4f220c31349c78196235c24d89b781d21a0a4dac7fb0ed61fd44db8804925b1d4434587450dca1cdc46b88008cf310f45f688828c8730544c8841f92662ccc5a742358b9e08d411988c7083d189e42b8783126507be26881ee849709e412545a9850215e45cd424d8e32167a125c6030c4e018c33c87250afd018e126824b004a018a2bfc2810b3d109e2bc892c8847216c4da886a83df15fc2f3415b8b5207bc17540658fca26643f1401d89aa031400e83bb0d5623544768a410c8500762d1803f09aa031421387510e96187432e86dd0256056c240808d003a108c03244278b4600fc26a80c50c86179c52086e30c3a1974095815b011a007421380648b47168c2d886da938325b437e8c36936f07d462e893309a215ec2f349b59332215a20fc90d083e24ca20ec4ff083926ce3cb878713321e0a4d2c8ed03ea23542f085e715122d242e584210c1926462688c3083eb17340fa46518ca2277a4c7c52f0a8125ce1998972930f0adc5de88f492fb097c38149778f5225d6068820105b51ea630487a903f6276a4b9c32d1011256e2618b529293003c003873289f3080c27c45438b6e150a4a1ca330e620b0c463493b8fd2097c00a8702925f298c0618aae92371ef41a187d69233118c6b183fa922f13042b7c57f0ade1022486c4c308ca28ca485c20310dd115603784548ce701a433988fe88030f6c2bd840116ee177a47ecab902d114ce299854c895703a447286e5095523861078c8c89572f5c5164487895611a4243486f8afa30ca27cc32b09f100de01b83d289f322144a18cf2800321bc1128001113a0894000839d194a228427c889e90df21bc3ff44f98b7a13e22a8c04300821542449c8ab01fe1ee2447c14b061a037401988fe90df21bc112800090df00042de880690ab2e9c381435b8ae2129c68184d106b502de08180b690531c5c2d2475b819e0cb446c417f923a23940c1817f136e0ba21cfc3e30ae60e7a048c2d101210ebe23183ae81ab0cb406a4259881a096230fc2fb0c3d1d4e2e189728b57125c54b4091859e02421d7c5ab168509be1d7826e84b301e412c473f844a2fea39ec5c717c11c7624c8b908c3f089430f471788761c5a203c343080d14be1e8852e8daf0d0c54c468d84be303a334c2250d190fa62518c0685770d0c1f4429f85760a7a31dc0071af9)) (q (ReplayFast.packedGroup 6 0xc04410835506ae18c40ad808c800701540658003003a01ce45e83b710f5000e1a5801d01e206ec0018821047201540658301049620d4039817504861f4c32584cb146d01ce00e88670f26032c180807304e618641dd86ab0d5a232c32683ad15ba049415c8b268497032c180834b07f61a2447189fa82eb06ec00e882111221e543c983010696000418182430c96193446588d50d5a2b741dd8c6f110216e414b87eb0d4627dc1a18ba915461cec0ba83d700b2320c187831106a609740ae80f48487007441080cb06020d2c4fd4239894a126c078408d9042032c09280e90119056e00d882110ce1e4c06586490c960b04465815b0c0902360428ba90036208443388910196049451e808d0e0a1a2c0adca3b03fe22e2046c0f1048208f42ca85ff09d22fdc43d400380aa0c0400e834b011a03c425280550602000c046c8d70d021b9447282b51209000e02a830111ae233c35686890e0223dc4718681056a0d5c1aa834d00020074448879301960d2c07881bb14c20eec0468b73000500860dd86890e0223dc471868101960c0400080208253116429041038ac60a342ca40f1915626644594055803a2022001c0750cee18d437a860f0c4a04ac587802109fe08e45fb800300a9008631a86f5161e04ac59784ff0a3e2fdc310802108fa16c42da859a811f132c0ab401d80020e7400e8797112a202c43586d306d2000400e834b10160e7450e883708e622d406586d3044a21ac3cc88950f2e0434047848308c6126c31380f11046279c533845d097a130c26884d504da1f540e481030fda1cec346807915f20bda081c273049503c6000801d101608941ce8a1d0196118c24d862708e61b4c44a879706aa0ad446b80e914d21a0434484c30dca238c39b812509fa06dc432408f803a0004456808f094e21f2047c001003a202c1ce8a1d0da621ac44a8797011e279c53384d105ba032c112886b112a1e5c1a586d105ee0bd445d88bf0206083c29686cd0036112438a864b0a9e108c52b408f80020074405839d0da621ac50e88950f2e208c1aa835701e2235a032c10d012d00760ad801d08c6126c0328225060211cc065832f110e216c3c38627011e173c1a783fb119e1ab43a589b2811f056c0478065044a0c0400e84630936032c31384730f0e216c443832f09060b741a5882f08ba299c13684d50f9a043409486d1131a17fc661819d0fee0c442868343082a090a094c10d0da226340718cc30db61fdc18887cd068629f2032c01d0936118c0ad810d0ff61dac3fa880303761324032831f0b9e0d3c1a88a591252178405e80c90ea21d2c3a7861d0dba1c0423c8521083632d45be86210c1e18c404b81290d72182424283e70a62250a032c15b1006007424d8483011e0d2c08687f100ca0c64502831080cb13240dd810d012e0bdc0718cc30b460c4448d82a1084d00760ad801d08e60cbc443885b0f0e01941b4c34f06a20fec078c8cf00f71d2c28b406582b600742398d1d02b600743b98473114a0cbc1808a67097a13543e6806500f612ec535407b82b600742398301065e299c26a87cd09a21e1c42d888713ce023c3b988a50f12032c16e834b000201ec2ff850b01e21f9439d825f06862e9c00c801b0892192c21186a304e627540d080f580d62184641842d0ea903c6180832f02b611cc3c3885b110e279c04782dd00020a844ea81a70d460a044588af5115d01960ad801d08e60c041978a6709aa1f3426884c30f0e216c44389e70ee60d2c2aa8aa50d9e102435a80650ab218b415085790d0e275433d858f04f2018a03dc15b08e60c041978a6709aa1f3404787730f12103c07887e50e7601ec2ca40f186020cbc0ad84730f0e216c44389e7011e0b7400082a113aa069c351826d0b290076086809702b6200c26484a503761dac3fd808f05ba007418f85cf069e0d442f087510e961d3c359861d0dba1c04626888119522cc465a85470c4a03c4504401d82b6200c26481bb011e1dcc00e851106661ef43b9834b06320c440a4876d12f62674041814d15461ff420c814b0cae1ca425281bb0fea1fec16e87050dfa18741b480f5017202de0348059016d03d625284c911aa32a45048b0f18be03d42b5861286d325ec3b9834b06320c440a4876d133a020c034814b0cae1ca40a68aa30ffa061421181290172013405bc861041a16644f9401d82b6200440184c9094a06ec3fd808f0696000405b84e9031217fc00e83bb0d5623b44d281f5189102de26481bb1872270438286fd0172031435988ed0f7a313463785e7016e0a5c3eb891b0ace320c4e9415b82b6023c16e834b021a17642418463093617ec2fc84e906d20dc4136834f0ee604342ca85630fee330c4c64369844a0f345e2836886e3089418080cb0b52118c24d862709060cbc000845d0cf21bbc373868b11aa0eb44ef8add07f6254415c83710056001435245a98936120c6a78af700791176197830114ce130c4f3845c849715e42d48c150495189e0c489fe8bb7060437384d888bb0004351845d119e0fea2ecc34b1332056c19785a79152032c45388730ae215962538d650b6213d228bc1f508bb0cbc18086ad0e96190a21cc74b1665108e0bd8cec84af20fc5e184d882b7023c1a5810d04ae025c0ad42578eda0c641998bb112f61de43de899d0e762a8c12f8069174e) (ReplayFast.packedGroup 6 0x1acc34583bb05a60a8c3188c210caa07ac0f48909061611a40a242c58d06236211dc23b018e0adc2e7832f044a1a6c34b88cf0d521d144e883b30bbe0a7461f8c2108d207ac31b423b856e173c19788f5046a1a0446786970d5a1d2c18383b31a1a177a0f8c34f06a20adc2e7832f044a23d411a8b030d02233c15186970e9601d460a85df0cee30fc23484af057e0c2c0f8823a85870cbc47a82351606233c26684c10871082615b85cf065e0ed435486ab0d2e232c4768305060e23d44e88a550bbe07a42ab80ab095e031c1044293896a12cc244428d93521bf211cc57119b108d652a88f911e9081e250887083db2dbc44d41c9831e000c3f0418f831e15e467a418f80062284001889d0662227c3ff820311be333a0bac1e70c01056e626888110d9041e10189ce81eb080c66740f185420e9459e859e816f22644db88d880cb0ed4473845080ab081462340038002000c02a839d0da6202a001c0650005013e26384bf08ee263a010c08303920abc3394003809e202402a89730fa622e44bd81210632000c05b8821056a00844558463145a1a3c46a8d1710f50086241804f1012015418c812112f625cc3e980b710420ad4065879311721e5443388910006043443d84a707ba03c44cd8085055e03d445981bb0cd2041c355868f0c960a4c1ec8c6d053a00840f68a3c820f032c46a87090922316a07ac25f0f2a140c68d811500e61cd2078c4a7009e015418c812112f625cc3e980b710422024065879311721e544338891000600040868ba9061e03c4188801b045e08f40dd81490cd2020c07380e5010a00840ba8292809f01544bd8121065e1db418c89730f7a041c4cd82af00d20e2c02788010936118c40287f907ba03d440181bb0992249207ac25f0eda072408a8729029603d2083c25f0eda2e9c1878a9306221ca411e82410ffa05240368083055e320c21684330eaa057402c404f80aa25ec0908973065e1ef412f876d0632056c02a832f12e61ef43b6897b02420c6408687f9009e200c4cc85031a3620ec1c68073020d02de3ca83890e760e1c5498aa517520c4405b8b3a82eb1aa435586b111ca232c46a870107b228ec5878bf703ce35a2010c1bb094a032c001866901ca039c15a829d0042183c51d863f188d056e1c4873b070e2a945d38a9306221ff405b8728822b08340368cf70392098413582410b0210b426e87550a4e141c041407382960f7c5d3801507161152027c4c90376015419787f50ed625ec1248453196a1bf437f88d50e121b144028571009d016602c820d00710156000839d00aa2874000805510d622543cb8073118101ee2b8835a80e708e443e8a2b1176284445f405580ca01ec02a88ab02b6032c039407b82b6032c02a847300f631f445283d1030221d203dc15b00f6045402a85a708c6032c112817507121dcc48c894b057d05d666a849b044a04342fd85f905ee13a42ca80e31986158c4de87f70bc61bba08ac0550b4e22dc24d8a67097a08940ba83890ee60b941fd8877119604520bac88910be089406585a90bf613a42ed887680f7056c0658055000605d403d849b0be2204c0c0c571149616bc27a407b800620643c1888310ae235c29f88cf01ce01ea0bac8a70be220720adc809051a201c02a850f10021dac3fd87f5100a05d43f7849b08c615c437082390006170c29689cf0a7a0f940ad8773071217e42c1841f0b3e1abc1d94175800603a42e383b7076a063c0d3817482b71b842e7815b12120b141618235040d01560c0800310122dbc20186ab0d5a232c32688d707f620843b980551165100e1b888b283032dbc0c043e78ae2356c43a407b80f61ab46a443d1915e11cc402435b894e0f74571853d0b5e16d4329896f06b508e600187110e161acc3a58238876f1aa435588e511da0ba41d1c5b30ca50dc60dd8c6286d31f9443a88af06a7080c5054309856a0adc40642e580062eb43b942c18b8e12aa0c0c28d08e6216c443878705821aac0c08874858311cc3c3888710b6000c1da83b3034e0a7403d8663119e1b7456e85b90ca2347c4fb42bf8b9e261a146c0030ff61fd440181bb094a132447883b50b96173435586b111da25b454487010bce032421085210c061adc2b8845307cd04561f8846303421b9c36184d9091613a408a84030a4d09c627484d882eb000c0008d49076618e400e86f9125a13f42e681748487171c121425d87120bd2121c5cf0936118c24180e9057a0ba45c4873d0d1e1a4c21f83d10d3223543768305060e353c121424d8af2179a11ac5cf0006177c3a287510e961a5c35986dd076a0ecc59681b70532163c32a8235060a0c242d685b7028a130c4a1424b91e6177a121c4b30306156c0f884fd0de6231c3784239876a0ecc0d3801c82eb08e4001875102ea1acc0c74239800606ec47883b50b66290a0bac0e90936000c00087450ea223943598a2d05ca0ed41d982bf034e09c42c78639118e1be448684fc82b7000c354874507662cb400e40f587be05ba00ec99103ea2cca001c001003a000c460408d894e21ca02ac24d1a51000e00e879500aa0d2c1ce8003063234b45ac8d2f15260c3c1888ba9048208f40a48b3b0106023405bc0f502ba02da046c01d0f2a01541ce80031a5a2d641a5831906220524697830f047a020c0428ba9027a0e8c11c88910f26))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa4059835500d201b44b08ba701b902ce06d815d016605240b180dd144e00cc55c83c482bb057408e42b187920f0c158896088fb11f423988bc88fb227c43c84a308a61f6405c847d115222dc24788bd07ba13a42648c6108ed11f643c889f017222f42518181116d11ce4038325066e0ce441984730fd111de26488790946114c0dd86fd0a3213a43ec8a59091e22a2239c7d108bb035c06c897c88ab1734486444989020f7445b443f8f6e045c04b88be88731a2c213cc3d116d109615b832505a5108619c892e883f0d041b98d04883b01a4036896110a9106e61a811d047a057c13344198fd20d0c3c8806d00d201bc49d899b1525102660a899103ea309a201c1b5196910062e684c10bb90fee01780a487bf175449b43d18b9e1fa41dbc3271a0d068e07381a30249043e0878ada8747173c2e4883306f222fa1d0c3c907860df454643878ae222da1b8c21d077235e21b2c0f7026635e21aec3071222177a1adc001117d0d561a1811d02dd0c5e0008021117d0c4e04b802085ff097c1a18389154a2e9c549896a85cb178448b85de817702ec1ae42cd875a0e82161cb591a5e097c556834304be05cc0b6806d02961caa0f7cc4f03de07d4367407581d2032c15a82250db21b8c47286e50d1618741cc82eb150a0b5c0938125084609f400f808b0c4201d41f8866f19e1072611282b70baa242207cc0f90929061626781c881e70f241e081dd12c102a617582e7030a03ca013c115004e0d8c4d68cb9137217b405481e7159106c660a84c51a1224cc59981b085830b045508a808583202419487bc85331efc46f85b712c50a4e2ea8b5684f703fc4c6427789aa17743a780c511ee1202129c5cf121108ee1888253062d082607486e505820b346bb848c83e3251416c41ed944217720e4c5790676179a0ddc8d511da2b3a0dbc30f020617e20d6c367060e060c2f741a785460a74330416b8b0a14ca0adc4c507660ed40d28b32828f0adc101832105a504761a18c35047a325208cc4a51a2504561b2830504f617b2089c571199e33a428a410f92be20fa082c8e9123a3234575820f1719031e15a89c2816f08743174073808e3652032c38906e62304000884a80b30d5414c8bfc8097133c509402180060e7445080b700421ffc6528003017204340e487ff18d2031c05d806507220e3c4a0808506961f24025877300b2226415b85cf044a214c3bf887f049208240d3810f0232047444f8871113a14b41f882ff080211a411d827719a10196086800303921ffc3e4804b0ee6016444c88530efe21fc1248065041206840dd889b00e6227c4388105113a01a417b82f51986083c0b584d3097a366438a406580061dcc2e7834f06a2044c0dd80651135044e3b98351069e000c02c88990b9e214c3bf887f113a0b94329410599aa2502032c06500e7141c2fd406599aa01944a04059856e173c00188530efe21fc0e4824916de226c0dd8209069e0d4402c406590a61dfc43f80850c62181444f889d03fe333a02cc00316de226c429877f10fe22742b8865313c21d44151868b1115012e1c4838503da097c1a18cdb152604145d380730e41008605b80b900062284429877f10fe0724124839d021a205c02588991ada03a41ad8ca518d2031c05d82b50f9200843b985cf069a0e64347869311961a643768cf3060a0c1c0f48059034e0474149839480b30d3410440218006097c1a18059034206ec44d811305760e2c1c68721000e083401040598686097c001889906b60e7465280e900ca0d2c5d38721041a01b467b80591282052418981690482064c2ca85fe80b301b410682af10d223fc02c824108661602089c5fb04be0d0c5d38721041a01b467b85010a0e01cc4a0404b8006205c05b88a110a61dfc43f81c904920e741ad8225194a0ad40258773069a08240d081bb021e226c1748acb0d1e12f46cc404b8006043405c835b18d21f2402581130376226a089c0030226205a039c06d041a01ca089c003021a02e41ad8c690f92012c44d80bb018e120c429877f10fe17a408a837100ca187c35586b101ce044c46588ed0e0233cc60a81e70c0a182437984250b9a107446941158686097c1a58c23174e14242858721041a01b467b894100e70abc434805911fe10cc333404b8686097c54785031332012c68d838b071a00840398146816f000c450839d06b6329405b8003022a22640e4835b044a214c3bf887f021a227c438889d07e214b40ad81ad034e06dc3e481ed0ee6173c15b88f5057e1a04343846b08d21a5c47488db09a6153450b827f0c6219543028145162d07b61c4898d0686355a0adc003022a226443881c906b6214c3bf887f0492056c3b981f10411056e2508225071226342fd80e309d2260c2dc8bba822b0724001835b10a61dfc43f824916de226c0dd811504120d44161411596de226c3b9898d01c621c444e84a9024a192c46588ed07460b5205bc003073a22841ad8ca5102e056c44c81150376127c05b41158392000c450835b102e0e74652815b113203a42e9877311b21a0447283990696226c6118507022a081c05b4115800606b43e4834304be2e9c3908007041a01b467b8941055e04520adc00306b6205c46c88cf0e961ab4429877f10fe07b40dd815b18c50d6e00187fe861715c444e42e5856e08943a287510d2e) (q (ReplayFast.packedGroup 6 0x22fc17f84db001a35d43c8810b1336015c09d410b933216440858a4c8237046c0b1881f07120d6a0b1c80705f60e743e888bd1a7a21e444f88b709aa033c5ba83dd0c35046e1ce811b0692012c00e88b1100e058c17d8001103e0e1445f85f90c2235e4081855f0512037c0198031055e09920b1c163103e22f41ce88071a7a012c00e88b113f222a445b8611113e21e40c6c0b9093206020b1c7d1073a201c69e88bd003a22c400088bf133222a443c889f0932135424f41378712207c40382fb0696124208dc7d1113e201c45e84d5073a34f408d8751070e179a08dc001117e201c44688630f1e1acc34581b7116e0d2c1c4811b103d03761a0834507a220ca059c5cf076d012e02587b7100e22f418b884910f202cc09b87d1113e135406e86e30dba1a2c3a58add0b660e1c2f241378f6e012c18b88490f221114419889f117a1edc0258317109202cc43c8807166a1a2434388f711b622dc1ee8d17020316d451240dd894e201c06584488167201c3c88339064a03743e8404b8f6e201c66082fd103e025c43c889f116e22fc45e83dd094e201c06587910ae2172413b84f50fa20c644ab401d809610fc403804b0166207c17d8849003a21e444f88bd152a22dc25184530096007425e88070ae22f443a587270bce17742d28319074627d2059c8b710f2114c45e85710096007425e850f100e227c27084a317a21d2c3938a550bce16944198d3d052e107a025c8bd100e007425e80b3106629543a588b70ea21a2c02582b70ae2109438582350b9e21e40808539113e128c4f14101900e007425e82250e622894238889e816721e4059801d097a012c3f485790bce1d2c3858807051a227a059c137100e089405987b70a1e040401488490096007425e888d10c61e443c7848500b6017440f899b10f2114c45b85710bce28bc3a8816305460a74359868b0fa22ed403841638686097c42a41378202058c403822501661edc28780290096007425e88b70ae2179c3a287510e9a1d3c472868b0e321c0443c8453145e167414b8583045a083c0c682d50172096c24e81371152038c07f82eb103d096e25a8520831b201c15a8413103d058e403804b03190406403804b01661edc0808163031b07e445b85710531058e156833f003a143c3c8826b02c6098c21b84e3047a12e42df89dd10ba105c1dc896082030cfc05987b7003a143c21a810102c624c42c04163855a0cfc0e9844708ba024447e4101803a10d4287825b041a082c2c087410e060054498404b81661edc00e88070f220c6445e8d3d06720c9419b84730fa220cc3f481d304be02440b48d750972052c5138703020210d45248241009504063c88a2701220074287826704d6137c11e802f0856029404140b3816622f206ec445106502ce00e88070f22037418c8d3d06720c9419b87d110661fa415881610239007645e801d087e02cc3db80dd900e046444f40b3917a02cc4038791063234f419c8325066e1f4441987e901220d540b9818d03ae289c4b083c08123097c3c8841c80970834130401d913e22f4025881f01660074048879101ba22a41fa88bf06fe27644c0404b8166007404884c908b6201c3c8804b0fa2033c0dd86fd02021fa443c847708a6173c49c883303420cfc15841018992201c22d82b501660074048804b0fa2033c6358426809702cc00e80910096116c0808341068a20cc3f4848d0af21d2c403887917a222da080c01d03a602cc3c8816d0202065c5468c02820300740e980b30f22058c09a4091900e1e4418c8339064a0cdc3e888330fd2074c53a816d12c2052451383be8097201c15a84c9003a116c059849f09761f4406881d30096024434781d3026a038c4038791135a1144419834b0682058a048c791117e02443f485790bce1d443458807120622da048c1d3068a29d44c283c28097132405988cb11da040454d848d0bce05cc45f88330af2106200ec80708b6143c112888d10c61e3c42480290906012c40f88bd1a7a1324108849f0fa212ec068801d119e1a4467983a901221aac4768a890bce14ec45b40918166201c112888d10c61e3c4408bb51a9202441dd860f069a06843d4847d10650ea6403878f10c6223400e88cf19e61a4406884c9044a21e41ec87510e9e1acc3808bb501220ea465a43d9854600744678cf30d2230544c8886d059a079c1ec401d8d5a1d2c5da801d081112ee63588d8893f033c6358b74892313e445b404b809622f2146c353116d012e43c880710920cbc264848308b612443e880cf051a012a248c49f195a114c4038849065e120c22d84c9042202cc44688630f221e3c2488d250e8a1d443a788330d2e1a2c38082b70b9e08d44e8893901a209ba24fc80710920cbc264849f0906116c05984ab096b068409d4491900e212419784c901661e4424685e7106615e424844ab9256284a24fc807044a143c2428028892334943f4448d899225c2242c05d1af1120e45e88791092201c197838719bd116e22d887888fb1fa420c834302e5116e251889e832b083467b40db8c1e036c499404b836a012a0b1c16d077e06545464101900e2234431878f06320d141d688bd0fd21ea40f740dd8f2203fc22d896912b216fc080813100b61c0a06dc055162102ce45e889f08fa1edc0018849087e036c403879102320c9419b83191066) (ReplayFast.packedGroup 6 0x641ecc05b00da10c467b823287a703dc4c641778b9e23bc1ae824b02ee069a1d5c8b3105e173c090889b115e0eac3a5870b07cd0f464f882648757194c45942c7858e200a1d4c149008d094e15e8252861b07741d542c7915e22cc3f2857907520c3440d8337040621d467483d1116a226c16387a30e1616cc2e7874b187a20bc2f3898d04f611d445880e3021222921e8c7e5040622cc19b83b6875322cc3f28337115e080c1d488af1166025c45a83b7988600121d4c203116615e419b829886ef074c1e3430d8fca0c3417d88af040622cc2bc8845056a0cdc11280050a5a324c388870b11b61a2c3a58c3d1136033c3e681ed105e173c2dd846f0bc90c363f282b5061a1a1c46d88b3115e15f410189cf00090c364598337120222ba16bc7cd0092075c1bb83750682097c03482d702d21b5c1868019041a23fa16bc3a90f9a097c1bc88b500920dcc40d834b1afe200c3d98a8305ae241c21a858085af0bf415a80b9116617040fc803305ae006434080b111ca24745168a77092622921d4c7cd009201a412f81d7068205cc12c8d7f111d095606e813704aa052412c43a3867213542f343a1864a23321cbc61705b10e4e02d813a870f1b7c1b4c8db14490d6e26a8c7686ab0434000831311690c5e10c81388603012418842ff81060f1a179c335072d0bae07d82f2858f22bc3f2857506d10aee07d8046839307243838922856314b4002428d86460b62069c68711b6248c00240218602008203dc28d1a3e17242b883dd04ee1f343c3888710b601ec38387110e1e1c2c48e868b11ee1d2c4ad80d3100608940658337064a345c5b387730b7216d464b881b193a18fc51d81ff00aa234c33a85870aba0e4c2f6428d8ae22844002407b80f61c34605410987e2170c08441cb8672298a0a7c6e511d22d72079c28901e6072c09b4013802608fc12f814e800f001c1d0415d800e0572144c0070561099e0038bf884b7001c20d4259800e0d5208ec007023908ce0038ce4806f001c01b40f3800e03ca117c0071a49086600385be8413001c6a541ed800e11120f4c0071519076600382c6833b001c51a419b800e2aea050c0070141058e0038c3482c3001c5834137800e289a08dc00707a5042e003841081bb001c3a14091800e102a041c007152101fe0038a8a80fb001c4cd4077800e2612039c0071301012e00384608093001c4b04047800e020a022c007068610ac21a806d029205845138d3304d6076411e825901050046061833911b1003e52085e4801b13241ee8571009216c42da81ec800f003c00380110096006400286a7008a1ccc39a800d1ae21c7a022c011000e003c35386f7000a012c00c807f00fa01dc02280470272068439a83e91281003622984a9021a0044003800f01c20fc43668097001901261ee84a30992340c3388478801b1e342b88005001a171c024804504121c1c3918c9303f22f742d2404b9ae21e14008800f000e1c84022804700961ddc4b389490efa00143c6862901961db2025c011001e001c3908045008e000c3b1813900e6075406f403186f217e200ec32316e9006e2178442801b336c3b84005913e22f4048811b089604dc41985cf001a001414b8824801b042c006884916c603743e84005801a212400e88b1009607841e3834b026e20cc2e78807056e112c085809110c61e3c3a2875111ca1a5c3458307060a08bc00287e9068a1f44067814114f207e40f4816312ce04ec05880df003600c41328567172628c413a8ac882c7201c085800d109204dc419874511ca1d4434585cf01220adc1a58697060a00143f483450fa2033c48e82250f22027c3ec8a91130a21e440f88bf184a0f7c55b88a8800b0d2c40382b700960034424801d1162078411288630f221e3c118823302c602e406880c1026a04ec00280e3013e19bc548881f04320bba0b1c807191222da09bc10b00960074458800d1092201c04881e106820cfc3e887e909aa033c09b83c707460dcc2f0881f0ea20ad421c41378896024414b8964823722f4025801d1162003442481e10a5614a425e84e9026e046c52f880701220034424822506960e8c1bc85e1131222fa08dc137003a22c4025800d109207842958529096e13a425e88bd0216201c1128791106629543a28751123a1a2c0b18135033a046c1e3834b14ee22fc02e898482c720cc025800d109222f400e88b103c2201c05c802d02ce29e406f88d109ca0d1c0fc8013086a10dc15683c716da099209bc01d1162012c006884903c214ac29484b702161e444b3813b033a02c40b380df09ca00cc0188435026e0d1c51383c7014a09941458082826f0074458804b001a21240f0852912ce06743c8811b078e02944b0411b801a21243c88a8c8217012c0068849003a22c40f0879107922a340f083c30792066c115896681230034424804b003a22c44038791063222f4239833706720c943f487d1106602446ba8a271889003645b839d100e34f444f8001117e22f400688330b9e0adc00e88b1044a22343c787d910f20f7454786530f4622a43a2874b040a118c24c86dd1212340c5b3895b00af1344297400d801a1fa400088bf00ae17e42c188bd0af2201c43c889f116e03c44aa835280af000445f800d026e1fa2006c11b003a22c402581d50686117412f82bb0e0601b40b984dd0002))) (q (q (ReplayFast.packedGroup 6 0x77c0e6804682bb23b424181ee824f0d0c06b8ba700fa0e2c1c681d10dad047623580ed09110376155821881172e1428d407b894619aa037c46307e20ffa02bc2e304fa030c46c868911c6068c09382c501160dba022c325067234dc41b87d504be0114207841504820054366806d041a0372022c33f008a095402b815d00de1a840a6825900d20c02037c25f00de05bc0a581490d9a00cc699802d04d608f421680a5008d015e022825f0d1a04740af814b00f608343664045808a10d420686a0808b0cfc022890700920ab424f4045808a047445184bd04be0cfc0fc805700920dcc034882302d202e4019880b0d9a035c3dd8ca114761a2447b84b50d42096c15344b5897a0d9412dc87d13fa22ea022c14d008a1a8202bc33f00ae096c1df404584be052c02286cc893f097c135806d174e1b32249c22514b51246006887c89070eb44bb447f81b2035c366447d858e123a23dc413166e0a921b8c4e908960dc2230c461185511de0f483c6828305040a1845e88eb0e0c0f4435186a22eca206c40d082a16020e7c1cf03c6011a133c34504cd11ce2e788fa84770b1c2fd4199833a0e342ff819904750eae19f82890782078c02441c3844a0adc16a868111ca0d845068a2d075624541af808b03850a2e231849908f50656145819482ef0a2c0bb42e585160b9206dc28b01b50b3614582cc80eb0a2c03a41a78516069a0f7c28b03dd11c61458b1a83630a2c0d8415b8516056a027c28b009d1186145856e88bf0a2c46940d585160352038c28b00e11176145852e88b70a2c57941bf851606fa224c28b0cc10ebe14583ae888f0a2c514444585162322220c28b17c909be145826e887f0a2c576443d851630b221dc28b17cd10e61458c26886f0a2c4dd443185162e82217c28b09ed10a6145865a86df0a2c1b741c38516070a213c28b1265108e145860c883f0a2c35a441d851618e220dc28b0c691066145863088230a2c307440b851630fa204c4ef16250a2e14587fa81470dec051837087eb0ffc2da8afc87d30b1c2fb415b8666056a03ac2fd00e90f9e139857e86bb173c1ae41158baa04520d6c5d503590b1617e82c4857f089415f43df866e242a0bfc5c102fd0f6617d875a876f170c68743538aea0d4a1d5c2fd138d0c4e086831285271704149439985fa0e621cbc2fd11ad0b0618182c0870f143c26f437d8a1e143200cc52900310dee292801886e3148c00c43698a5600620efc1df0031078e0f18018839b073400c41cf839e00621b2c4db003107860f0801886ab141400c42d78a0e0062163c50300310a9e26e801883ab075400c41db83b60062145c005044a2244220843d087622242b8852d0e2509fe19b89c484a3053460b41b7866e080c1db40d381a6051a099c4231921037619f80dd04c101ee19f81c702c604dc639405784a20372013ca4f072d006600c87b3004e22cc04b8ccb10ea22d4457807b113500a6147822080330b1c02b87cd100609fc013801910360bec4d78249108a2e1c1e4401984fe015c3e682c710060894145813300521b4400c8d7f041a016c0368039045a087c11980470eaa10a422f402980ae1f341638803044a06dc014828b02660e3c03f805d016e006431d82f1024506de02b87cd058e200c112828b026609fc1248b8703a6107c1df81b70106006410e8ac0826703dc06b813306ca011c600837b00510a2e13f80570f9a0b1c4018225049202040e280fb0c760a2c00c8d7f06ca00a45c3898a851703ec105895d06e20df4014427f858e200c1128027055e0ab4422802905f635e440d419d855e0a9c023412f8432087c0978958832f1b7c2d7836880af200c02b889a832b14b40b58ae90a9a1b3c13f867e80af033c45984d5115e015c2d785b110ea0f741c3847e82030f74080847e80af22cc0028875115e0f742968571144a1c344a740279166009c3e68057105e200c4578875000a226c29680cf07ba289446e88f480af200c0ca8057108a0b1c19f82ad06e60f020cac8b3004e1f3402b8845058e0cfc156881b07820de445a85c9018e226a079c33f01e5009e1638057108a0ab40a98345004e20bc0ca82d7077d0656163825f068a058c08e814b02be065400c4027858e015c4228345033a015c42282c7068a0ab44598803064a009c0fc8425115e233c3a581d9181622d2013c19700ae21141638345004e0ab4130806d00d20f240b1828f00bd065e02b8845058e0d14156828b02c60f22013c2c700ae21141a28153055a22cc4d7844710060d2c16b882f0b9e0c9415b8027017235fc47a820b0d02233c34b874b060a2b0c1d04027856e22cc19285cf06960b1c1a2824910b61e1c1aa806900ee020c45a881b004e12f40b6813d032e0d7418380470ace1a6c14588cf04c607e42124027856e0c942e7822514aa08d4342874511ca1a5c48e802686ab0adc19285cf02e605a425e813d157a29520dbc00901b201b469a4181871206da02bc8031166226c1f480570f9a0e8c3a5870b07ce22ba02bc3550f660eac163825f068635fc43a8057114a26fc00c820d07b1015e457889b0932118c1f48803044a0e741aa87b3005222cc19783ab110e1e1c0c083dd01a2030414c8ae303f20f7c3a586dd0e1611e402b8a2487d3357445943df91360b1c45985e7074612f43e6825f068635fc53a807d174e) (ReplayFast.packedGroup 6 0x2c4514009873a02041758191068a0ab4119802d03f200242b885cf101600ec39185610ff100ee40585bd0b1208cc474891d1432323401d8b1f172a2c3412c820f00e6017a016c5710b9e333c64983250e0e1c2c3fa880b11d22474393800b8ac20b32004c2ff0012002c01680048077202c14987ee805b0e74050803b005a02040c882ad00da083431e8c82810314b42b885cf064e02042c483df016621bc4c9818d17261dac13e836306ce07f404a8257042d020619385cf01e900b61ce80a10076173c1818593005a06446638245010203d607a880a810302cc4c9818d06960a5c10783bf052a058a016c2ad00da0834641824704c210342c0808113e210d40a8822d005a05c201dc57100761ca411282b7064a1b3460587450e961d3434b891d0e161c6408a81ad000a248c2c4822e814302840ec43018166001217fc7cf0fa60bae3de8005064a173c2b882b7044a1f143b2852d0742333c3a2874b03fe081447489090e1614f43e482e38a5a0f741f183ae83e71d143a68697123a1c640d68b1f03e608ba167c3c308ea0f22166c5bd0a5a154458685d50b122c7c50c82b3172a08bc1f986bd08e10b163728469121212c41db42b389da2f620dec1ab037a1062146c4bf08f1099e23c825d88ce119422f425b85020ec212cc08503ae0acc1fb8b05077d06a62298b0b000905fe0d4836b02fd062e1ab82e8825306f4094417f81ce05fc279818a80e31a2c359832d01aa0d646a4835700e1095e336841084a3264460a82cc845f167c117859c8467076c1e4422f812a1112111c00511c20bd210ec20f15a200120f9c589000907be25281ee832306443ef41ef80ea2daa0c8c7eb032207bc3f341918fd61f7c3f38571000a1f640c887d70fc2032c6b28a110c5216c438387e308fa338c3f641e780ea345a0c8c79d0322079c3f64191800a1f9c29680010b121f6c0f981e10fc206443f585710b9217cc0968297142907ce3ef87eb03df00343f041e7800a1f9c3f087df0fb21fac0f387e3001a11f20f3c7d70fd61f9c3ef87e103221f743b381dd89320fc4112852d0ae22894525875315fa1c1c388870b170203440f3844d11d21a2c3a582d1059e05ac16641c9839e0f1a0c6cc811815060624784e9124d02ce48980b282630f1c1e081db068d048e253835a82371a2434388f711b6316a07fcb8b0f9103765c0858d03f22d6a03dc01700f620143ff80ff00ba077c08d80370276037405c820f000a16343fc411b802e01ec40287ff01fe077c02e813b101225ec0c687f881ff00046bc880a81ef15d44e789550749037607d80f700ba048c05b872880f72014035c7ff0ff2003440440179ad6005a01ac035002e03fc4f7821f006e011c0cf87d9155500de02e81df027100d64fc801780e6210c01a80170656200200bc13100e6210c01a806b105a263407d803707a61c7c6bc838906321f8c551886100ce08346c2826b183609441178435002d01ae18d8800806f00d409880731086087412e8181105a0c743f14035826201ec01a821d04ba20b400283d70392229a01ac005026201ac17c848500f6046c01a803700e6335406e406b80f601ac08d803502621214002821f006e01cc06ec24901ba07ba035c07b00120fb201bc07b02621f8c01b83d305f235e415781dd044601aa0eec00907d501ae207843300d60f4201bc7e300f604c42428037023607741168123033a01fc17541ef8f9608cc09d41dd914e04c4002852d041e01ec1eb81dd100222ac11285710a7a1c1c4748ad10b06104a0eec00500f60f5c453882d039322ac0d1c52d0ae2173c511418182620be42428d790f02048c05b871e80f704c403d8d78820f26844aa892280f70014453813100e6017403d87e30aea03743e581d1020e1c44385868b0e9604ec40088ab0172315c61e4107820e200206ec153069222640c080dc80f7017403c8873000a229c0988073108602dc15781c90246083403380391836200444c87cb00f6068c0ef82f10eaa17e4455844b0b0615c446141c980ba21cc453871f01ee22640d1c8ab027200340ef413180e6210c00088ac81bb200441687cb114e1f8c06780b5856e02d2039c07304b221c406e80ff03450376039887700e621cc23187f901ba0014296813103ba1a9c0f9820b0da20a943ef837f10fa072441341dd81ee068e4ac8316826300140398d4701ba00cc106813101f607a403987f90fbe21ec19b80050a5a03740fc892318861c1c43e88e906fe0ddc1e0847b068d04c64ac8219026104be15b828c80e701cc07f81a280e7096409781dd00e504be12b80dd027602e40d180fb03d207e40028acd04460a943b98267025e082c66481ef115a185445141ef84b607ba133c0dd0066068c07b80de84b7038462188aa84af04ec12d837f06e6037401980b9034603dc0fc8005021a001c06f831904ce059c1bd84e9058a22b4451825711750b160f78c431126095c45041a392b208640d1412f88fe038460d40dd81ba04bc0d1c259027104be0d1821f025d068e06e8007034607a41de82ea825f03ec17889d9008d037606e812e84b70f1c62a81e884b30174039c08300e5095644e87c9114215c426785e6837713540dd40b5864202d20f7c805117220c43f385790e71043e067810e839b201445c88310fce15e41d041a3845a04bc02e82fe82bf)) (q (ReplayFast.packedGroup 6 0xd415a886b0f2e232c47688d905a60eb44c881f5182a034422f81ff1175095e018880b008a1eec01a86ab0d1e095c1b9835702f2114212bc1d5073a00d41dd83b505420d2c12b883704be097423f82f302760a9c1b2805b05ca1b321b9c80b008a00d43558d490e4a1e5c0d38717145616921b8c3d911f206c215dc87d0576230208dc8c11016032c01a8045072e22ec43e8571094e0f7408d436f83723024095403980da00e21b5cbb508210b2624888ba806b00d443e88c111460aee00688ba806b202c460804510460dac3dd8073006a213445d800506de02e40af8385106e173c667880b008a08943cb820503fe0b240b5887c82bf057c09d813500ba0aea0b5c3f10a5a15c452985cf03461d141ed88e9121205ac218436f904622ec2b88035000a21f42968a4b11450dae460880b008a22ec451887d000a15c40658564832f0adc2e78196804f0ce426a80cf004d076e0ed803086530ca44b843678b92102217fc41d0df10a1e2eb87488147015420840318f9e00c43e487c7001a1f4a018c0310f8600043ea83130f361f3c3e287650f8e1f2400f83dd0fa61f6400281dd08fa1f2a018c0050f9e0bfc3e08367010200c429687d307be007a040c2ad067d00c63e783670f8e0bfc3e087d506f20204002823b00620a1c3e587c9067e15d405143678fa61f1c3e7800d0f910d6e06584d5067212044878396867715f41ee80cb04060cec68b85b90b6a31ec61e433b840615f437186df0d16236c2a18c3c8387032c17e81c282470cec09143598f7222ac41080c5107e1b643728bbf0009062e077818a82a3116c0a84349864a007a1a3c31b056e08942e784c90e610d160618d8c86871ee400188a085c71eac001887083cf128423181e6825f033c0974267855a0f22124c00d1025058e0b1889c83930f94171404f9622151450185410ae6013c298826682c7058c4234191839206420d6c1ad032104c61248130833306640c841cd84920732093c12703210cfe1d5819081e703cc0c84013802606420cec19d03210a2614481908663305c0c840b7816e0642190caf103210c76124897a862f18bc0c84015802a0642181c2491a5d097e12f819085e71a340c842eb849232aa0b0c16103210b9642c8190859f21740c84137826e0642166cab303210b0e53d8190858329d40c842bd93d20642157c995032101a6034819080cf019c0c842a985520642120c241032101b60368190847f08fc0c842ad855a0642134c26903210996132819084c7098c0c8426b84d60642155c249068d083610681908417082c0c84295855e064213fc345032109761a18190825f173c26a84810dc61b74345874b04ba04ba13ec0c10c0d09de00c837b0856110a12ec25d0a6e253a12ec6dd0e961b640ff8205044a173c15b894f121215b42bd825c84eb0fe4646423d847a0642130c2610321096600b880e808b01143694257869a265a058c139016204ea123c441053a1042041c0830781091600280a38a5a028a0a3c35311ba051a119c8dd05e5028e50880a30e0d085e26781b518ce146c2d886fb0dca0eda0fec5a504ea16720f6c8bb03b3000442341c983aa2d64161825f06ca0a9c00a872a835b0d2c1b18b790781065e2bc827f13b506361bc85fa82e32e3c212416380061ed20a8c331189e0b942e68461087104863d88003113104763da810b801a1eaa048c09102160e1a040c1c9010217ea08ac4f11b1d032621384311b1d02f615e8363137100ae26485dc803f1fe4015880b00021fcc3ff801f0f3e129c40283dd101217242b882770f7a07b43f880b380120012015c02b003e1e7a051c5c307e21b944748b9909b100ae3fc802b017a20043fc80b3058e1ffc25385fb00ee078c0518019097a112c404847d100a0fbc1ee857107e902f63ff800501921fbc3fc84a10ed62efc3738805017a2022064c7f901660dfc40482f5100a15c41078753000902f61ee846311aa1c2441f847912b6289406480bd09a2117207ac57109cd02ce18987f2814318a4002407b867e0642035c5c90e961c9c3ac85dd0b3a17ac25e8370803f007c035807b0fe501ae039801f900a1fe43f788090ffe007c3f9802b00d6001204ac7590e9617041b18a770bba13a425e837a80d720142b881e10fb22844383870b0e9601ac2e485cf10161dcc1bc85fb078e020616b81e880d71714296857100d61fc415e890908c6200423e800880d703cc0f681910f7a0cec4a6401f8ff21ffc1ee8809003e1fc409081a30009007e03587f90ffe202404088010076007c25e84d509d20dec0ea87bc8103000440587d908f9007e01d84d50f7a075401d84d50f7a134426184bd093215c41ee876b06d2112c00f883f0172101c0c8897b0542169451887250b5e1c24512401f8b8e15c436c86df0dca1b1c46d811d080a28942a2801f08b900ee24c846307ba11e40cb8d02805b0e2c187402b90121ffc006880480170b3c10c838105560f02004c5710b9e0e74296808100120b0432987450e9a23a448e8719001616242de85ed163e15441b3822e8017173c00482c1199e15c429686530e961c2c29e802b09f61d1447487971016089415b81ff12120b8c451400981020644156852d0ae2173c1ce8153068a00241198225056e0e8401687450e961d340ff820511d2247459089090e161c642a8853d05c6) (ReplayFast.packedGroup 6 0x14b444c83f10e26153422684570e2a1c6c474870911da1bb43918c93142e14f42f38c5d0b3e07fc1fe848708be0a7421780eb084d00a600f8001006a06943d7889d0052228418585f90bee0fa40cf807f03be017401b80b114a20bc4038407f873a3294000803510a61dfc03e807f0ee6205c053c2fb01a901c60ce839d003e3294116831703f2083414c872105f60be440b40299142114c1ce801f194a08940008035034a1ebc44e877f024e00a42098005002e1dcc0d185cf056e0f8466781ff02d500a61ce889d003e0c2c0648ca5034a1ebc429877f102e0ad417d8299087a07e410281ff053a01c401487730b9e294c1ae824b0ea206f4345860501562362014c01f102e0bec1ce8ca5000200d412f80290bf101c617d889d10a61dfc018825500e21d42014c001006a214c3bf802900b60174390807d014e1dcc30285cf037a092a014c0290459049e2298297181a173c0cc8772819306943d7839d113a007c450830b069632941128001006a214c3bf88710bf217ec2c184e9007208ec44c800507e214b4389854d089a115c38a871b11d21c2447686ed0e46279429e8a170bce31742cf81ff07fa121c14e80c880732274450830b08a616745c987250b5e173c38488ed0ee6279429e8255024e097c0fc83d70e422e2c02d8038834b00041898034831b08942e782b7164106065db85de82fb0b1c01a41538b9e1aa43a283b5076617841d081a70982102a045c1530aee15ac40280cf099e022c2f4885f001601ec41888770b9e29942518453184a1d3c22a8701084624e428c86f502fa13fa0a9c805099e179c3a8874b0d161b742d588a7002e20741ec8847001601ec43b88310fb2128c22985cf030101de0058073103a201415a810d0f160e742bc808b113a21dc26484a308a6179c3a2874f0d2e1c0449c851902fa13a40c688310556173c0a9820b069601dc1828085046206fa005c1a5001600d2105c5190a4213a40d085fd0f5a0f1a0b9c1730061006600c836909d212f45e34209806209fc0b640d5856a0d341d0817701aa1d42062c0c501861ffa0e0c35513ad05ee29683dd15f9024e0008035012e1ee4181809280c7104413c828100c6113c2d0409381261d4434589750f4e1d841d687a9054205743558bfd077605ec392857903820f9c20841c181261d443d387610cfa0a840ae86ab077615e4043824f0406058a049c2a10ec21e9c0ae86ab17fa0eec0bd87250af230542f3899103ea0e8c21184c90cca070404985a482bb232c0ae41e5800200d41ea847d0dee1c7c2b882450d4d07560ce820d04c106962f480088323068450f414f86c60c0206fc3f1029d02ce1ee82d903e21a242da88f70595027e139859e8013022c00480350002007c112809f016617242b8802b0e8a1d2c3a688e9123a1c2c38c80050a5a1624491855116262bac4d1859f09e6096c22c8444816700d404f8009011602cc002801f040615d42c48cef10f502ce01a80011096219c3c9809f0012022c00f8225000a14b42c487d910f60384251845307ba230c07c85670ad215cc059804d00b6101439a86c10d86079448e88d50e120acc5b380bd942e117a059c2ad00e60894059820d045a083c20b8ad104c61c545e588d5140d02ce15680730e6a082c15784170436098c10c820904fe037a04fc0350012022c00f80010166212c04f80f30ee60adc2ea81e110ce1e4c1128073055a001441082bd07920f1c0d6887b0a5a162413b831917960f74274819f019e17d402381f10ebe1d5c136820503fe1a743848b65017a28442ab8aa88167027c045819101e602cc3b94191806a027c00f80010322069401a41919a5a07540c880d90725027e0458035013e06dc00f41ed83aa00c204fc005006a000442581e10116002400f8203044a162449187070e2223a448e868b14320fbc43d8b8100e622ac410848f056a13a41aa81e907920f1c18c834b05b217d405c85d504120dd43b9408b800a00d445c808b0b92002400087d90b12211c49f81b10002211c039893f10ee229c231849907e22bbc274809e83bb01740588a508363172424784e906aa2c4c0f48757079223b418c85df153615e426a8256813f09dc00c8079013e2fc2045c005001222e401a87d9011621dc2c485bd099217242518453156e24f2045c6471ae616f426488730b2e118c27783670dba1ba4522875d137a02e438080e30115038643d80e11155002600488a0834b07b42e4857118161d143a5874d11d22474385871900021fcc1128775000a16242968b1315d6248c12d811b831208ba004c0350002210408d80090ee5046e00088410ffe03cc2bc833713921d2c38587ff000a248c44e4009800a002444e4045800a1d3438c856110ed00d645188c10592202c022803502360bf43dd82fb109a0ad4112886b0f2e078445d80050fb228ac43e83dd056228440ee8707115a239424a80f901c603f40f483c706960bbc10781a503f208a460f81f0834b202c01a811b05f621340f482fd0f7608b402e805b008e07dc366411b8236228a0adc6ad0e96352468481b106ae056a08dc8c110fa046c3dd82bb034a21340f088bb07ba21344058045006a0ad41588005144a26c438882ad0d160f245ba825784fe00c20d2c80b008a0aec08d803510d61e5c15386ab04ae35241b881a506ae0bb2153c80b008a)))) (q (q (ReplayFast.packedGroup 6 0x843da802903a207140238039037d00a6402808300f222e43c58029005e20c4033c07f10ed00be402808300421ed4009802f01b2035c37b402f802601e4041880500421ed40338095013a052c37b809d029a0e1c21a8165029200e40488099008e0a0c134802f0275027601c8310813300e40a68149070e011c11e82cc812300e4018809d0275019e01c807903aa077c0238295006301a40b98031029a052c1c382cd00ce08fc0484083917201e4041889d108e201404c8831064a02c43da8117023102c612b800a8133211c12b809903ae071c02481370781026604c88468107211c45c8079113a132412b8805016220c41928a550ea21a2c07387b5072e020c40e40e784ae074c1e483c3038604da058c079113a095c0d1825f0162071c02583c0816303cc3da81a3006a22e4402878b02c20f1440e813703de069c4534095807205b40b9814b04b501e60588831012a211c000880500421ed445c885f0f1600a40738079103a0bdc17a820d01f60a4405b4079869a01e2073c80500421ed445c885f0f160d2c03c881d035606f405bc04702be017406c80d7016e079203cc021064a173c15b82fb01d605dc03c857701a229742e982350d02130c34b8436812b20c412b8259113a095c0ed8161103a22e440283250b9e0adc42f834b0206002c3da8ceb05fa0e5c29f82350d02233c07280e70986134434b84290129040e12b81db038604dc1e440b184de00041378039005202c4081820c8163201401087b503da00e445c81d503be011c034819d00ba0b0c09d80b101b20792137c081108d09b602d83c684c307ac23b425f8346083203ac0cb00ea2dfa12ec11700e61ed212dc06d0ded020e0b081c703ae04dc041425987820f0c15481ce84ab078c5e4424b8af2336443b424583320bda120c1bd05e908ee0ea8236837f077c0df423780720524188406780ce10d421583fb04d508c60cf83c6837f08f4187412f87ba04ba02dc1c3037e011a019c05b045a00cc09d422f833e00d2114c1d30791088e0be837a842b160c2c48199041903be0cc80ef0207040c187411b8b121d143a688e9123a1c644628b1302362baa035c06b0251004e01c823f0026053418a412d894229ba077c199041502862c1820c80d720f442382290fe6211c41e83dd014200143ec852d044a086c42585890ae22894385806a8143028441e88470fe620e43ba884303ce1e944258571000a028e24c8b8107e204243a9817b01da03bc10a84570145028641e8847101e02843d28259109615c4002810914721d4a050c847107a1fcc065812d0142210a096c83d108e08bc111834b07ba212c2b885c9025a0012111c22f107a211c4258571000a23ac111422f907a211c1138229801a212a113c17d16d1086e0be848e82d306ac01a403182d200c20b7c16f006105b60b68030838b071401841c7838e00c2034c069006101b6036803081b30364018416782ce00c20ebc1d7006107460e8803083a7074c0184219868200c206bc0d7006105360a6803082cb05940184149829200c20a5c14b0061085e2f4839a806b17ec01a420d8bf200d2105c5fd006907ae16b803483bf0e2c01a41d5871a00d20e1c383006906fe1c08034837b0e3c01a41ab872200d20d3c50b0069068e1bc8034833f0dfc01a4199871200d204ac5cf0129063e2da83ae82bb0cdc0ae418b8006070a0bcc49d042d05d62e182c4807f00fc4e6417186720d1206fc5c301bd05ae192847280df1264037411f8936047a03ac49b00e9056e00a822680230bf400841538b8e062a0a8c4650519051618f81a282131264084409980f60a22004c27b0011006e04c801a825300a4420412789ce20a2056c2b50042005411281fb110a1aa435588e5119605741748d5311b101e615a8021002a08941a685cf00f21aa40a983b516c205e434d869105d101e62e7834d056a005411288e50d2e01e417480ad133d021e00a8cf3119e1ab46a4874b0d0e19ec15a8021054222141278b0906ae021c0a8844881d7005467988cf0e961a0434b88e5056a08941a685cf02e2267c52982e9095e15dc21b407980f227b40ba40d589aa033c00a83d9119e186c1e5815a80ff0054246874f0e021d2c36e8745031a1a5c26485cf056e114c2518cb50a3204a457081ab00fe0e9c18383050966051432c865508361bcc11b84ff04fa296203fc4c9002a12343a78701196a06ac3a586dd09462b8422985190ea21acc3a2818d0d2e173c15b823502e203441378601076607ac1a7807f068d032644080a59a920daa03ec01509962dd45a08402805b127450940218002008401a4015865a00c4197832b06320e745ac80d5002a0294004807d005a0ea419840a584be349c034805d0582074414a8169014a05342158b3a802b0e745ac832d00620cbc195825f0632103c20a8241064200540a480c881ab0cbc1a140c98e6a01b40ea40ab807e0104249876e812f0c6c1a8407f88ca118c23784ff02520bfa03cc34d05cd01c603c819d00ce0834135403984ba00c2014c7ff113a00140148039020e21c2011c0230d9500e60008029000a227467c881704060e746528035007222840898cd50172057a01cc029000200d43d78097031d00b611e802c805321c445080290b060e7400f8ca5044a000401a81a50f5e2274429877f061600e43ec800508fa) (q (ReplayFast.packedGroup 6 0x9406e887a804b003c00d8047006e01740ce815f0172007c00a8225000a15c408981f9016e0e8c3a2822d05e223a4050821c803707ac0b44013803e00540028013019e006c455882110f60bec05f401b802a13542b885e70ea21d2c345870b07b228444094013803e005400180130f26219c455882108c60bec15a887b000a0f7424c83f1170214b4051829f12fe07fc2b485730c0a117c31181750d82014a009c1ed003e005411280030ae2004c23180050a5a009425e837b06d207ac00d802d0ee60c242e78180805b07b401c81bf02de011c4d38036804b118c2b88015044a179c01d87450ef6204c427825305f6002a009c571003e005440c88570f060bec05382990ee607e401c8013047606fc0ce82210772011a010c203021d006608482e10ea5003e10f824080170ad400a8463001607fc102800f0d02233c472874b02a607d44c88c150846117c32c80c101da02ba007c20503fe15c415a8015075a015412887450ea21d3447286b30e32054c6a4841105460eec1d9836d06960282005c571002a0a62003c8051172001c19c800f001600640108117005a1ed2010c00711722014007800b03961d4432e868b0672217c3c580210f6a10840d780c30176254c16a80250572092c30040218032001c45c880500161724039881d018e227200cc1d9001722e4003800f099e201419c8021001600fc3da81af05fa21dc40e8cd9143e067c2bc86fd055a23b41e08329003100fe010800f117220140038339005b01dc045889c8017008445c8007001e133c402800b103a01cc3da81af02e21bf450f88768017008400788b9100a001c19c800b00ce1ed2005c00f11722014003833900ee002a010c805108e00843da8007001e06d445c84cf10ee00fc17d881d002e127401686fb0dfa00144768063065220c201fc00f10ee114c402884700421ed400381b51172133c19c885f0f1600fc40e8017093a1d1c25580050aee15ac151829d182205e201fc877100a003c003807d1139006603d8830801f001c402800f007e211c03987b5018621dc45c80190b920ce4002889d0fb2309425388a70376123c3ab8b14807f000400c400f903a21dc00c81d9000e201445c803f0f6a0bf4007889c807f22e400c839d0b9220140038339127e22740678c25000a1f640d888a68053067c0e7821f05e9006601f8007100a22e4112889d10ee001426a80cf003201cc01487b5114e129c1f88bc709d208ba00cc007100a227406788b909aa0ce40b180170516126461280190db100fe40e8007100a22e4112878b007e227426a80cf10ee089c4538075051612643da86d9127e1b9400284d907e213a4542827701c600da01fc007117220143c582fb01aa2272014c17d045d003e19c84d5094e299a005c00711722014079889d1062173c06340078016001c0078029000209744234029801e002c01488b9100a00fc039819f0f6a21dc2bc889d19d612a422984c918be020c37e8190807f00a400382eb117215e40058cbb0f6a005c0078805066e21dc229849d000a139c51887230033173c0318830801f201445c8029066e003c2e48001108e076c002857900b21d14327891d052e2854575400f800e002c16e8805117200a419b822510be01fc4238cbb0f6a005c0f6889d0af20bac2318877000a12641f8800f1062073415b85cf0e8a28c40c086e5089614d424583b70032061c01f400f842a018c39180f0800f001c00788b9005215e40228058800f003c0058805117200a419b8001108e01640ed80730ea21ed4003868b113a086459a8830801f003c44e40838016201445c8029066e001c1e38219052e20c42e78a3080c7066412282f501c6083c06f400f801e002c40288b900520cdc112885f0f1613240ae81190d561b9c39287b500e6005c4238463092e15e417585e7110a22041088751022a1a2c33e89750f5218ac031400f8016003c03fc1db033e01e61e381e903d600d2007c89d108e058c0058017100a008445c8029066e089442f878b0af20a8443b800502ba12641f886ab0dce1c940788bed110a0eec2c58189024d002e402800b0f6a00a4007881d05fa0ad445c8337113a2b74467874b00b3201445c83371989002e007881d100a22e4014805905f6211c0058219029e20c202cc00f03b2002c00781d9043220c444e881d001e0d8c40282b5117200a419b885f0f1615e40cb89c913d60d7410081fb0ea212cc0c1868b075a0e52007c81d100a22e40148337001e0bec17e88470f6a074c00580770fb2086c02c80d702ce29441bd805b04c1016609d830d045609b2007c81d100a22e4014833700b21ed4007806782322272007c7b5100a22e40148337056a227456e88cf0e961a2447b8ceb0042211c0ed878b0af221dc253800f097a019c418818b0446229a033c1db034608641e1405980ce227440e810d100a22e4014833710be1e2c2bc82a1010e057410086ab0e4a02b41dd805910ee0d5c0934067913a201440e88b900520cdc03380b911b2233c3a580790992093203cc805117200a419b80b911b21a04372884703a6002c00287d902ce21dc10d837b04e2229a033c847100a22e4014833700ee211c0e98029027604d41428219061a08ac02d8130805f00e40cc80ef046e0df2014c0830002227445c80291062201404180790f16019a014c8050106) (ReplayFast.packedGroup 6 0x6e00580090006001c00b88a100362284010c9470f71006e40480f30ee60c8c15b84cb019e219c3c982ad00e621ec50384a3022202cc37186df009a07e410281ff0cba236c1168005082e28442b385730ad209940a0806102b1005e004800b04ae0ab400b401980e6205a005c00b0009005e1e083c903ae016a005c007003e080c112800b0012000c00b833512461c1c388870b11d21a2c3a581850f72030c05a82db0ee6197c15282150439005e00f857512461c2c3a580170ee60e8405a87b90196228200bc1a30432097c01a83c30782064c025400b803e000c00389230e1e1c2c47b874b0016061443d8a071141002e0038009000601cc00580159026208400688168017074c491870b0e4e1d2c2ba800b10e2228407a83a1052e1dcc0d183c680170ad40e982250a5a248c38388e90aa21c2c3a5870f0d9215d4101800b10f6219c22983dd0946028c20288ab009a04ec09c80b901fa07c40f483190451003e071801480170cdc5ff400980d6007c00580090006001c2ba80051246041c43d870b0e96003a00ac20f05dd002e03580090006001c18e801f04060a842ba8005020e248c07b887b109e1c443858585199e044c33e87270b9a093c01185a4801301ac0d2812900121ee400f806b00160bec410801710ce000c003800510f608941ee845307e22e040378ac503fe12fc26386c111d20652005c06b0012001c00181290032002441080090f72005c094806b003e005443387930006001c002887b08c6125c1ee845307e22e0414f8a6d02f601540054019803e1ee44338793000a21ec29682b5002a128c1ee8453053e056c10281ff00aa182c322801b00321acc064401b856a0894508817b0146230c383854b11ca02a200cc3dd09461b8c388815108e2015405980d1009d003e26783330bcd002603580070006007c00a8571025200345ff87510e961a2c36e80090b560f64171801710250026094800d003e00243b9800f05f60b8c124801708c60ac41a3400f8ae200545ff874d0e32272c3a5870b09f61d4434586b3001a0a641d6877b012e005402a8246801304a4006801f001e0bec17180390012204a007c571003e00540948bff0e9a1c644e5874b0e1613ec3a8868b0d661d14472800d05320eb41718039003200260078009005d006600a80ab00aa0294409401384d6098c034806d082e017a007c199029a0c42005c4eb08e1000e003800300162284113887b1156003c03f8073000a026c3dc400f801e089c455887b1142004c01081db00f1004e43d82ad004a0f1c0f08358801f089c455887b11421e4c0cf805b104200fc3dc81e7003d002e0018007001608bc01a81a300b61dcc12a85cf0692003c00982270ae2321c64f8053023e095a009c227007e15c400c400f83461dcc2e78227001e004c014801b008e2262014c00f00b6089c01680370075004e007805b04aa089c12b801b003e226419d8872801f068c3b9834900b609540f18227001e007c0ee8c690f621ebc3d580bf0f41003e12b80d3003d002e00181eb03d2002c01482308017003c00181eb03d205f4003800b00260f1c0ed8571000a007c2968c87193e031417e8a4b1025004e005800f0006001c0f581e902fa0e7423b83c103b60c64002801f0a5a03140098773010208cc49140138ae20afc47a816b079e12b434086890d0e135426b88e311b6226440b877f002621c2005c00f000e002c0228053993e007c17e833b1025011e0918872808b000c0d187730016001c00780450037068c3b9834b008e205c3ff801b0406214451f4047864e090c3f78147102501160be8899008a21ca005c00303461dcc2e7805b001e05f4003800b04aa0c6412b801f190e0bf440b8571023d002e001805b001e05f4003800b007600b60d187730b9e016c0f1834b069215c412a801f04ae0c24016811f0d1e28b440b403b9032226412a8873003e0f741ad82568017003c0be800b006f023444c400f82fa07ac00180070076003c023803708ee07840ed87af0f560086010801e808f001c00181eb0076003c2be817d00b6011c01f80198f621e843d787ab00320012023c00302fa07ac01d805b03461dcc0078007007e1ebc3d58045828e007a01fc1e303b900ee0cf802908ed003e00380030ae2007c0f581e902fa003c012803708ee078400287af18d21eac2968a4a801f007c0f581e9067e0c243b9857102fa016c0f18255001e095c01d81dd0f4e1d843d7812f0f5500ee0f181dd0f5e12643d540378f62078423b402d864a173c465869911da23d418385e5017204f40aa84bd0411003e00f87b110ae1e0c073800f113100960ed82570789006e1a581a30a9228b2009c8e501d2124c1cc80c30942015c11288e506c20ad41cc812d06be014421380db08d60a1a007c0cf09aa089407987730b9e154c4a781ff040a1d143a588e90dba1c2c080839f000a063c066400b8936081a001c06b0252000c005800f0126007a007c1290016089c03580070026005c00f831d000a003c101815f170202e4089887a802701ac003801f0406001467c88191702204a005c06b000e089c09480130242002c00187b90ae20b8c00283dd093228440a2870700c61dca005c1210252000c3d087610f4e1ee42b8801f0ed2005405380d50015004e0948013002e0014007815f0172006c0ce804700ba))) (q (q (ReplayFast.packedGroup 5 0x1c001858908a6230c2b4857307ba14b425285c10902044436c86e300a223a448e817f118a00461598426801b001400880070ae2000c000806b00160ab42e4801f0a5a00343bf80190236072c4e4825703a63464167804900d200c416180fe801b001c296857100d601cc00580030b921324006802b190a010408d881280230014450887b0fb2001c2968003000201ac0398011003e08941ee84530b12230c5f585730ad2010c1e6801501c203e400d84cb140e1b6436e88e90dfe23140d98ae50a31006e0018589000e114c461856700160ab400f825703a60efc1a580170ee60124034807105861cd200bc0070a5a0f7411280030b12114c5f583cd0086230c2b485730baa09d414982130eae23543848b6502a202f2008c87b09462282005c00b003e001c0db80028017000c000806b003e001c10185750016005c450887b10420d4c03980050e0e1ee46b288e90196129c2dc8011066a02ca00bc01f003621ea005c007003e080c15a800b10f622841a987070e2223a4345800500220cd406782d88023000c000806b03b6001c10182250fb2286c455848f09d20d540f4847707920d2c10c8caf002d002e00f800b066a006c3bd80108017007c005801b800e06a4001400b80160012008c84f0022001200bc0070aea000c2c489cf123e17d2008c003056a001c5858cfb124626c422c844f05361c1c474891d191a0b7c21d400f800616242ea85c1000e2394474891d135a286456a85f48017001c00f8203044a000c000806b0aea2c2c2c4852d139e33ec22c844f0e0e0a5c14d88e9123a28642a886410566003c1f98b950baa1dcc10c800a801f1aec35f841f083a17442798b1280170f241e081d70091000e001801e801304ac092805101d2039420d846c8007003c00d800b0012000c003801701860ce40d784cf0ae208e42f387510d1619740088157027a204c0cf877b004a1dcc03d8310804b133c19c85710bce1d4406181af0cba254c0ab8745044a06345bd8143099e15c42f3874d0e321d14474839d000a14b449a8c5101121112007c017003e003c3d7800f00160024012801b06720adc00d85cf0012002c1568003099e001c2b885e70e9e1c043a687190e8a1a5c3bf887108a630340fe859d0b0600a41e3820b03421472014c39d0696016c1838085027e1112007c01b0006001c085800b0012003c012c0f30ee5003e00d8003000e002c00780088047072429e400f855a033c2b8873903f201cc006881306722ffc3a5870b0dba1d4432e8745031a23a447281ff040a0adc11284cf001e0684047839f0ef600140a0818f050d003e1e3834b00b60174116800f0271) (ReplayFast.packedGroup 4 0x1cc1568005016220840d6887b019e007438e8681001e22aa00ac00b001a007c001800100d603cc3b982b70baa270c05840138a5a008a006c00b00060004035800d0023076c12b8266801b0034001800100d6002c040400d8ee6001c01084d5003e033c2b8816a801300440068003000201ac00f80130012205c00a800508a6001c1128571000617242c4856117261c8c68c88e9043a0a92004c003001a0004008801f00261ebc08b877f002e00142548453000e0ad4112857100061724005852d0b12158408d892117261c8c39787250bba100427988e9121218743848513118a324c1688008802f0034008801f002b21c4009c225000e15c400185c9023a00ac252811701961d143a8874b0e9a2e0c44b891d0c3a1c2c38c83cb07c61194233803d02660dbc60980db013e17b2008c0050006000400688a10f72251c005801f0f72032c0018117094a219c3c98589000e01ac156825710f60f7422988c301c215cc2b4801310420054008877300ca0e1416781d70335004625282250006001c15b8019161a2c7c008401580a206e400d401388a6001c00185891186159c06584a500160b7415a8015002e004c0fc8007001602cc677833d0ad21a7c21f401b82562b64202401981961d7c3ab868b11aa1c242238c5a802f000c1b18016802b)) (q (ReplayFast.packedGroup 3 0xc000806b0efe0c2c040882b1a320adc0f983a0800b000c000806b0016003c00287b9128e0042002c00f0016007c001800100d6003400385c90ae2004406784d5129e1d143a586dd0e1604043d582fd10260414002400f8016007c001800100d6001c0f080f30ee60adc0078073055a099c05887d9000a0f1c43d8319019e14b41ee871d03e222ac0fc81c101f2085c14781f700661cd2007c00b003e000c000806b01e61dcc15b85d5044a001c192857118161d143a588e9031a1c2c00780cf09aa009c0ff80050a5a1544009873e801f000c0058001016201aa006c003000201ac0058007001a007c0798773002a) (ReplayFast.packedGroup 0 0x4800511420014005801f044a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2262228 : (runProg 6 (evenMask 217) (s2262228,get4 s2262228 0) p2262228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  intro h56 h58 h64 h84 h92 h116 h122 h124
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2693 84) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u128 := (R u124 (R u122 (R u116 Z3089 116) 122) 124)
  have u108 := (R u124 (R u122 (R u116 Z3092 116) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2262228 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4026 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,Z881,(R Z1842 u52 52),Z3317⟩,⟨⟨(R u71 Z330 71),(R Z4115 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1149 7),(R Z2143 u58 58),Z3563⟩,⟨Z531,Z1406,Z2411,Z3762⟩,⟨(R u7 Z719 7),Z1588,(R (R (R Z2800 u114 114) u120 120) u126 126),(R Z3922 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4048 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z969 u115 115),(R u37 Z1911 37),Z3351⟩,⟨⟨(R u71 Z368 71),(R (R Z4138 u106 106) u126 126),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u56 Z1197 56),Z2232,Z3608⟩,⟨Z567,Z1505,(R Z2461 u64 64),Z3823⟩,⟨Z758,Z1608,(R (R u56 Z2883 56) u64 64),Z3943⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4070 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1058,(R u37 (R u7 Z1974 7) 37),Z3417⟩,⟨⟨Z450,(R Z4167 u126 126),Z450,Z450⟩,(R u57 Z1251 57),Z2332,Z3652⟩,⟨Z605,Z1529,(R (R Z2565 u52 52) u58 58),Z3866⟩,⟨Z780,(R (R Z1654 u92 92) u128 128),(R u57 Z3012 57),Z3964⟩⟩,⟨⟨⟨Z247,(R Z4092 u114 114),Z247,Z247⟩,Z1123,(R (R Z2060 u100 100) u120 120),Z3469⟩,⟨(R (R Z492 u90 90) u106 106),Z1349,(R (R Z2378 u106 106) u126 126),Z3713⟩,⟨Z682,Z1565,(R u101 Z2736 101),Z3895⟩,⟨Z803,Z1728,(R (R Z3181 u58 58) u64 64),(R Z4008 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4032 u90 90) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z887 u20 20),(R u37 (R Z1888 u5 5) 37),Z3322⟩,⟨⟨(R u7 Z337 7),(R Z4120 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1167 71),Z2193,Z3569⟩,⟨Z541,Z1471,Z2420,Z3776⟩,⟨(R u7 Z725 7),Z1592,(R u56 Z2811 56),Z3926⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4055,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u116 (R u84 Z1012 84) 116),(R u101 Z1932 101),Z3373⟩,⟨⟨(R u1 Z389 1),(R Z4142 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1210,Z2241,Z3614⟩,⟨Z571,Z1510,(R (R Z2486 u108 108) u128 128),Z3829⟩,⟨Z765,Z1614,(R u57 Z2920 57),Z3947⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4074 u115 115),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1076,(R u101 (R u71 Z2000 71) 101),Z3432⟩,⟨Z455,Z1296,Z2341,Z3658⟩,⟨Z628,(R (R Z1552 u90 90) u126 126),Z2607,Z3875⟩,⟨Z788,(R (R Z1658 u92 92) u128 128),(R u57 Z3106 57),(R Z3971 u106 106)⟩⟩,⟨⟨⟨Z287,(R Z4100 u126 126),Z287,Z287⟩,Z1127,(R u57 Z2076 57),Z3495⟩,⟨Z503,Z1364,Z2382,Z3719⟩,⟨Z699,Z1571,(R u56 Z2754 56),Z3902⟩,⟨(R u1 Z817 1),(R (R (R Z1759 u100 100) u106 106) u114 114),Z3211,(R Z4012 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,Z928,(R u101 Z1898 101),Z3327⟩,⟨⟨(R u7 Z342 7),(R Z4128 u126 126),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1174 71),(R (R Z2218 u105 105) u108 108),Z3575⟩,⟨Z549,(R (R Z1496 u89 89) u125 125),Z2437,Z3783⟩,⟨(R u71 Z739 71),Z1598,Z2847,(R Z3930 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4059 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1025,(R u101 Z1936 101),Z3384⟩,⟨⟨(R u65 Z415 65),(R Z4148 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1222,(R u37 Z2290 37),Z3618⟩,⟨(R Z593 u92 92),Z1515,(R u57 Z2497 57),Z3833⟩,⟨Z772,Z1623,(R u57 Z2924 57),Z3952⟩⟩,⟨⟨⟨Z159,(R Z4080 u100 100),Z159,Z159⟩,Z1103,(R u56 Z2027 56),Z3437⟩,⟨Z460,Z1305,Z2346,Z3666⟩,⟨(R Z651 u69 69),Z1556,(R Z2618 u52 52),Z3879⟩,⟨Z795,(R u37 (R u1 Z1678 1) 37),(R u57 Z3116 57),(R Z3975 u115 115)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4105 u100 100) u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1135 7),Z2126,Z3506⟩,⟨Z514,Z1384,Z2389,Z3746⟩,⟨Z703,Z1579,(R u56 Z2764 56),Z3906⟩,⟨(R u1 Z830 1),Z1773,(R Z3235 u64 64),(R Z4018 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4042,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z940 u20 20),Z1905,Z3335⟩,⟨⟨(R u71 Z364 71),(R Z4132 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1184,Z2225,Z3591⟩,⟨Z557,Z1500,(R Z2456 u64 64),Z3789⟩,⟨(R u71 Z746 71),Z1604,(R u56 Z2869 56),Z3938⟩⟩,⟨⟨⟨Z87,Z4065,Z87,Z87⟩,(R Z1044 u5 5),Z1957,Z3390⟩,⟨⟨Z440,(R (R Z4156 u114 114) u126 126),Z440,Z440⟩,(R u57 Z1244 57),(R u101 Z2311 101),Z3635⟩,⟨(R (R Z597 u92 92) u108 108),Z1519,Z2551,Z3840⟩,⟨Z776,(R Z1631 u64 64),(R u57 Z2928 57),(R Z3958 u126 126)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4088,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1107,(R u56 Z2031 56),Z3446⟩,⟨Z477,(R Z1313 u58 58),Z2353,Z3707⟩,⟨Z677,Z1560,(R u37 Z2716 37),Z3883⟩,⟨Z799,Z1723,Z3166,Z4001⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4109 u100 100) u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1143 7),(R Z2138 u58 58),Z3528⟩,⟨Z523,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2401,Z3757⟩,⟨(R u7 Z710 7),Z1583,(R u56 Z2768 56),Z3912⟩,⟨Z864,(R (R Z1814 u100 100) u115 115),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z4022 u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4027 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,Z882,(R Z1843 u52 52),Z3318⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4116,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1158 71),Z2170,Z3564⟩,⟨Z535,Z1447,Z2414,Z3763⟩,⟨(R u7 Z720 7),Z1589,Z2806,Z3923⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4049,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u116 (R u84 Z1000 84) 116),(R u37 Z1912 37),Z3352⟩,⟨⟨(R u71 Z369 71),(R Z4139 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u56 Z1202 56),Z2234,Z3610⟩,⟨Z568,Z1506,(R (R Z2482 u108 108) u128 128),Z3826⟩,⟨Z759,Z1609,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3944⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4071,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1988 71) 101),Z3424⟩,⟨Z452,(R u57 Z1253 57),Z2335,Z3653⟩,⟨Z609,Z1534,(R Z2566 u58 58),Z3868⟩,⟨Z782,(R (R Z1655 u92 92) u128 128),(R u57 Z3013 57),Z3965⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4093 u115 115),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1124,(R u57 Z2067 57),Z3470⟩,⟨Z493,Z1358,(R Z2379 u126 126),Z3715⟩,⟨Z683,Z1566,(R u101 Z2742 101),Z3896⟩,⟨Z804,Z1729,(R Z3182 u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4033 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z891 84),(R u101 Z1890 101),Z3323⟩,⟨⟨(R u7 Z339 7),(R Z4121 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1169 71),Z2194,Z3570⟩,⟨Z545,Z1472,Z2427,Z3778⟩,⟨Z728,Z1594,(R u56 Z2813 56),(R Z3927 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4056 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u116 (R u84 Z1015 84) 116),(R u101 Z1933 101),Z3375⟩,⟨⟨(R u1 Z392 1),(R Z4145 u126 126),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1213 84),(R u37 Z2278 37),Z3615⟩,⟨Z572,Z1511,(R (R Z2487 u108 108) u128 128),Z3830⟩,⟨Z768,Z1617,(R u57 Z2921 57),(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4077 u126 126),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1098,Z2011,Z3433⟩,⟨Z456,Z1299,Z2342,Z3661⟩,⟨Z631,Z1553,Z2613,Z3876⟩,⟨Z790,(R u37 (R u1 Z1666 1) 37),(R u57 Z3110 57),Z3972⟩⟩,⟨⟨⟨Z289,Z4101,Z289,Z289⟩,Z1128,(R u57 Z2080 57),Z3500⟩,⟨Z506,Z1365,Z2383,Z3721⟩,⟨Z700,Z1572,(R u56 Z2755 56),(R Z3903 u90 90)⟩,⟨(R u1 Z821 1),(R (R Z1761 u100 100) u114 114),(R Z3232 u64 64),(R Z4015 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4038 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,Z932,(R u101 Z1899 101),Z3328⟩,⟨⟨(R u7 Z343 7),(R Z4129 u126 126),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1175 71),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3578⟩,⟨Z550,(R Z1497 u125 125),Z2439,Z3784⟩,⟨(R u71 Z740 71),Z1601,(R (R Z2853 u115 115) u120 120),(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4060 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1028,(R u101 Z1937 101),Z3385⟩,⟨⟨(R u65 Z418 65),(R Z4151 u126 126),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1225 84),(R u37 Z2291 37),Z3619⟩,⟨(R Z594 u108 108),Z1516,(R u57 Z2499 57),Z3835⟩,⟨Z773,(R Z1628 u64 64),(R u57 Z2925 57),Z3953⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4085 u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,Z1104,(R u56 Z2028 56),Z3439⟩,⟨Z461,(R Z1310 u58 58),Z2347,Z3670⟩,⟨Z652,Z1557,(R Z2619 u52 52),Z3880⟩,⟨Z796,(R u101 (R u65 Z1692 65) 101),(R u57 Z3117 57),(R Z3978 u126 126)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4106 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u7 Z1137 7),Z2128,Z3519⟩,⟨Z515,(R (R Z1388 u89 89) u92 92),Z2392,Z3752⟩,⟨Z704,Z1580,(R u56 Z2765 56),Z3908⟩,⟨(R u65 Z840 65),Z1787,(R Z3236 u64 64),(R Z4019 u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4043,Z35,Z35⟩,(R u84 Z944 84),(R u37 Z1906 37),Z3337⟩,⟨⟨(R u71 Z365 71),(R Z4133 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u56 Z1186 56),Z2227,Z3593⟩,⟨Z558,Z1501,(R Z2458 u64 64),Z3791⟩,⟨(R u71 Z748 71),Z1605,(R u56 Z2875 56),Z3939⟩⟩,⟨⟨⟨Z88,Z4066,Z88,Z88⟩,(R Z1046 u5 5),(R u37 (R u7 Z1962 7) 37),Z3401⟩,⟨⟨Z443,(R Z4157 u114 114),Z443,Z443⟩,(R u57 Z1245 57),(R (R Z2325 u105 105) u125 125),Z3644⟩,⟨(R (R Z598 u92 92) u108 108),Z1520,Z2560,Z3841⟩,⟨Z777,(R Z1632 u64 64),(R (R u57 Z2929 57) u58 58),Z3959⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4089,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1109,Z2033,Z3449⟩,⟨(R (R Z489 u90 90) u106 106),(R Z1314 u58 58),Z2359,Z3708⟩,⟨Z678,Z1562,(R u37 Z2719 37),Z3884⟩,⟨Z800,Z1724,Z3167,Z4002⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4112 u100 100) u126 126),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1145 7),(R Z2140 u58 58),Z3531⟩,⟨Z525,Z1395,Z2404,Z3758⟩,⟨(R u7 Z713 7),Z1584,Z2770,(R Z3915 u100 100)⟩,⟨Z869,Z1819,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4023 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4028 u90 90) u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z884,(R Z1844 u52 52),Z3319⟩,⟨⟨Z334,Z4117,Z334,Z334⟩,(R u71 Z1163 71),Z2189,Z3566⟩,⟨Z538,Z1469,Z2415,Z3764⟩,⟨(R u7 Z722 7),Z1590,(R u56 Z2807 56),Z3924⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4050,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u116 (R u84 Z1003 84) 116),(R u37 Z1913 37),Z3353⟩,⟨⟨Z386,Z4140,Z386,Z386⟩,(R Z1203 u20 20),Z2236,Z3611⟩,⟨Z569,Z1507,(R (R Z2484 u108 108) u128 128),Z3827⟩,⟨Z761,Z1611,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4072,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1074 u69 69),(R u101 (R u71 Z1997 71) 101),Z3427⟩,⟨Z453,(R u57 Z1254 57),Z2339,Z3654⟩,⟨(R Z621 u5 5),Z1540,(R (R Z2567 u52 52) u58 58),Z3873⟩,⟨Z785,(R Z1656 u128 128),(R u57 Z3014 57),Z3966⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4094 u115 115),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1125,(R u57 Z2070 57),Z3472⟩,⟨Z496,Z1362,(R (R Z2380 u106 106) u126 126),Z3716⟩,⟨Z687,Z1568,(R (R Z2748 u113 113) u125 125),Z3897⟩,⟨Z811,Z1732,(R Z3183 u58 58),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4034,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z902 84),(R u101 Z1891 101),Z3324⟩,⟨⟨(R u7 Z340 7),(R Z4122 u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1171 71),Z2195,Z3572⟩,⟨Z546,Z1487,Z2430,Z3780⟩,⟨(R u71 Z733 71),Z1595,(R u56 Z2815 56),(R Z3928 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4057,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1934 101),Z3380⟩,⟨⟨(R u1 Z398 1),Z4146,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u84 Z1219 84),(R u37 Z2281 37),Z3616⟩,⟨Z573,Z1512,(R u57 Z2490 57),Z3831⟩,⟨Z770,Z1618,(R u57 Z2922 57),Z3950⟩⟩,⟨⟨⟨Z141,Z4078,Z141,Z141⟩,Z1100,(R u56 Z2023 56),Z3434⟩,⟨Z457,Z1300,Z2343,Z3663⟩,⟨Z635,Z1554,(R Z2615 u52 52),Z3877⟩,⟨Z791,(R u37 (R u1 Z1672 1) 37),(R u57 Z3111 57),Z3973⟩⟩,⟨⟨⟨Z290,Z4102,Z290,Z290⟩,Z1129,Z2086,Z3501⟩,⟨Z509,Z1366,Z2385,Z3722⟩,⟨Z701,Z1574,Z2758,(R Z3904 u90 90)⟩,⟨(R u1 Z823 1),(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z3233 u64 64),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,Z935,(R u101 Z1901 101),Z3331⟩,⟨⟨(R u7 Z344 7),Z4130,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1177,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3579⟩,⟨Z551,(R (R Z1498 u89 89) u125 125),Z2442,Z3786⟩,⟨(R u71 Z742 71),Z1602,(R (R Z2855 u115 115) u120 120),(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4063 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1032,(R u101 Z1939 101),Z3386⟩,⟨⟨(R u65 Z424 65),Z4152,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1239 57),(R u37 Z2294 37),Z3620⟩,⟨(R (R Z595 u92 92) u108 108),Z1517,(R u57 Z2503 57),Z3837⟩,⟨Z774,(R Z1629 u64 64),(R u57 Z2926 57),(R Z3954 u114 114)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4086 u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1105,Z2029,Z3443⟩,⟨Z462,(R Z1311 u58 58),Z2348,Z3689⟩,⟨Z659,Z1558,Z2700,Z3881⟩,⟨Z797,(R u101 (R u65 Z1698 65) 101),(R u57 Z3118 57),Z3979⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4107 u100 100),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1139 7),Z2130,Z3521⟩,⟨Z519,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2394,Z3754⟩,⟨Z705,Z1581,(R u56 Z2766 56),Z3909⟩,⟨(R u65 Z849 65),Z1788,Z3237,(R Z4020 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4044 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z945 84),(R u37 Z1907 37),Z3339⟩,⟨⟨(R u71 Z366 71),(R (R Z4134 u106 106) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u56 Z1191 56),Z2228,Z3596⟩,⟨Z559,Z1502,(R Z2459 u64 64),Z3792⟩,⟨(R u71 Z749 71),Z1606,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3941⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4067 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1051,(R u37 (R u7 Z1971 7) 37),Z3412⟩,⟨⟨Z444,(R (R Z4160 u115 115) u126 126),Z444,Z444⟩,(R u57 Z1248 57),Z2329,Z3645⟩,⟨Z599,Z1524,(R (R Z2562 u52 52) u58 58),Z3854⟩,⟨Z778,Z1634,(R u57 Z3010 57),(R Z3962 u90 90)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4090,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1112,Z2052,Z3458⟩,⟨(R (R Z490 u90 90) u106 106),Z1341,Z2370,Z3710⟩,⟨Z679,Z1563,Z2722,Z3885⟩,⟨Z801,Z1726,(R (R Z3179 u58 58) u64 64),Z4003⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4113 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1146 7),(R Z2141 u58 58),Z3534⟩,⟨Z526,Z1397,Z2406,Z3759⟩,⟨(R u7 Z714 7),Z1585,Z2771,(R Z3916 u100 100)⟩,⟨Z871,Z1829,(R (R Z3262 u123 123) u128 128),(R Z4024 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4029 u90 90) u115 115),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z885 u20 20),(R u37 Z1875 37),Z3321⟩,⟨⟨(R u7 Z336 7),Z4118,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1165 71),Z2191,Z3568⟩,⟨Z540,Z1470,Z2418,Z3775⟩,⟨(R u7 Z723 7),Z1591,(R u56 Z2808 56),Z3925⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4053 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u116 (R u84 Z1006 84) 116),(R u37 Z1915 37),Z3372⟩,⟨⟨Z387,(R Z4141 u114 114),Z387,Z387⟩,(R u84 Z1209 84),Z2238,Z3613⟩,⟨Z570,Z1509,(R Z2485 u128 128),Z3828⟩,⟨Z764,Z1612,(R u57 Z2919 57),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4073 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1999 71) 101),Z3430⟩,⟨Z454,Z1291,Z2340,Z3656⟩,⟨(R Z623 u5 5),(R (R Z1551 u90 90) u126 126),Z2606,Z3874⟩,⟨Z787,(R (R Z1657 u92 92) u128 128),(R u57 Z3015 57),(R Z3968 u100 100)⟩⟩,⟨⟨⟨Z285,(R Z4099 u126 126),Z285,Z285⟩,Z1126,(R u57 Z2074 57),Z3488⟩,⟨Z499,Z1363,(R (R Z2381 u106 106) u126 126),Z3718⟩,⟨Z697,Z1569,Z2753,Z3901⟩,⟨(R u1 Z814 1),Z1735,(R (R Z3184 u58 58) u64 64),(R Z4011 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R u101 Z1892 101),Z3325⟩,⟨⟨(R u7 Z341 7),(R Z4123 u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1172 71),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3574⟩,⟨Z547,(R (R Z1495 u89 89) u125 125),Z2435,Z3782⟩,⟨(R u71 Z736 71),Z1597,Z2817,(R Z3929 u115 115)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4058,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1023,(R u101 Z1935 101),Z3382⟩,⟨⟨Z410,(R Z4147 u114 114),Z410,Z410⟩,(R u84 Z1220 84),(R u37 Z2285 37),Z3617⟩,⟨Z577,Z1513,(R u57 Z2493 57),Z3832⟩,⟨Z771,Z1620,(R u57 Z2923 57),(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z156,(R Z4079 u100 100),Z156,Z156⟩,Z1102,(R u56 Z2025 56),Z3436⟩,⟨Z459,Z1302,Z2345,Z3665⟩,⟨(R Z647 u69 69),Z1555,(R Z2616 u52 52),Z3878⟩,⟨Z794,(R u37 (R u1 Z1677 1) 37),(R u57 Z3112 57),(R Z3974 u114 114)⟩⟩,⟨⟨⟨Z293,(R Z4104 u100 100),Z293,Z293⟩,(R u7 Z1132 7),Z2124,Z3505⟩,⟨Z512,Z1367,Z2388,Z3724⟩,⟨Z702,Z1577,Z2762,Z3905⟩,⟨(R u1 Z827 1),Z1765,(R Z3234 u64 64),(R Z4017 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4041 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z938 u20 20),(R u101 (R Z1904 u69 69) 101),Z3333⟩,⟨⟨(R u71 Z362 71),Z4131,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1182,Z2224,Z3589⟩,⟨Z552,(R (R Z1499 u89 89) u125 125),Z2444,Z3787⟩,⟨(R u71 Z745 71),Z1603,(R u56 Z2862 56),Z3937⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4064,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1034,(R u101 Z1940 101),Z3388⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z4153 u114 114) u115 115),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u57 Z1242 57),(R u101 Z2304 101),Z3632⟩,⟨(R (R Z596 u92 92) u108 108),Z1518,Z2548,Z3839⟩,⟨Z775,(R Z1630 u64 64),(R u57 Z2927 57),(R Z3955 u115 115)⟩⟩,⟨⟨⟨Z178,Z4087,Z178,Z178⟩,Z1106,(R u56 Z2030 56),Z3445⟩,⟨Z467,(R Z1312 u58 58),Z2349,Z3703⟩,⟨Z675,Z1559,(R u37 Z2710 37),Z3882⟩,⟨Z798,Z1712,(R u57 Z3123 57),(R Z3999 u90 90)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z4108 u100 100) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1141 7),Z2135,Z3524⟩,⟨Z522,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2395,Z3756⟩,⟨(R u7 Z707 7),Z1582,(R u56 Z2767 56),Z3910⟩,⟨(R (R Z859 u89 89) u113 113),Z1791,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4021 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4045 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z948 84),(R u37 Z1910 37),Z3341⟩,⟨⟨(R u71 Z367 71),(R (R Z4135 u106 106) u115 115),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1196,Z2230,Z3604⟩,⟨Z560,Z1504,(R Z2460 u64 64),Z3801⟩,⟨(R u71 Z751 71),Z1607,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3942 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4068,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1054,(R u37 (R u7 Z1973 7) 37),Z3413⟩,⟨⟨Z446,(R Z4161 u115 115),Z446,Z446⟩,(R u57 Z1250 57),Z2330,Z3651⟩,⟨Z602,Z1528,(R (R Z2563 u52 52) u58 58),Z3861⟩,⟨Z779,(R Z1653 u92 92),(R u57 Z3011 57),Z3963⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4091 u114 114),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1121,(R (R Z2058 u100 100) u120 120),Z3467⟩,⟨(R (R Z491 u90 90) u106 106),Z1346,(R (R Z2376 u106 106) u126 126),Z3712⟩,⟨Z680,Z1564,(R u101 Z2729 101),Z3886⟩,⟨Z802,Z1727,(R (R Z3180 u58 58) u64 64),(R Z4005 u100 100)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4114 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1148 7),(R Z2142 u58 58),Z3545⟩,⟨Z529,Z1400,Z2408,Z3760⟩,⟨(R u7 Z716 7),Z1586,Z2773,(R Z3921 u106 106)⟩,⟨Z873,(R Z1839 u52 52),(R (R Z3263 u123 123) u125 125),(R (R Z4025 u90 90) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2262228 ok2262228)
