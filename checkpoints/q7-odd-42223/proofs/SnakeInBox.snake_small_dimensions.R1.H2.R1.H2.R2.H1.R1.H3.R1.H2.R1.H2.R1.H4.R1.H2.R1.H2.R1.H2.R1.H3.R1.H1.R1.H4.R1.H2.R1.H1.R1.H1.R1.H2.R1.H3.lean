import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478410 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1859779) (lf 3227943) (lf 9518817198302440767492)) (node (lf 10268876947) (lf 990909030104334484) (lf 13087506460) (lf 10268876947)) (node (lf 3422871587) (lf 1876069) (lf 2081008) (lf 3422871587)) (node (lf 12819226795) (lf 1085497268139327664) (lf 12819226795) (lf 12819226795))) (node (node (lf 13221798021) (lf 14027382921) (lf 3539285) (lf 13221798021)) (node (lf 1302679) (lf 14564368537) (lf 13892943916) (lf 1302679)) (node (lf 11342749829) (lf 1908841) (lf 11342749829) (lf 11342749829)) (node (lf 12685090965) (lf 8255266875) (lf 12685090965) (lf 12685090965))) (node (node (lf 24740957921293) (lf 14832738445) (lf 3539321) (lf 24740957921293)) (node (lf 981886983952629915) (lf 139103322218709) (lf 1966275) (lf 981886983952629915)) (node (lf 10920940892388331913224) (lf 16040943843) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12416524441) (lf 139104999932092) (lf 12416524441) (lf 12416524441))) (node (node (lf 1140957193) (lf 1745107) (lf 1966215) (lf 1140957193)) (node (lf 10671579287) (lf 8302034753247350751392) (lf 126458065109076) (lf 10671579287)) (node (lf 1053944579064422562) (lf 139104127393965) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1564735) (lf 3383707) (lf 1564735) (lf 1564735)))) (node (node (node (lf 1597573) (lf 15369609413) (lf 3359035) (lf 1597573)) (node (lf 10268876933) (lf 118761350283414) (lf 16107405340) (lf 10268876933)) (node (lf 11476983971) (lf 130307497681093) (lf 11476983971) (lf 11476983971)) (node (lf 1450033) (lf 1007699) (lf 1450033) (lf 1450033))) (node (node (lf 1122439) (lf 12175328519692063703106) (lf 3457381) (lf 1122439)) (node (lf 88520954929301) (lf 104576584825608357357961242) (lf 16107536428) (lf 88520954929301)) (node (lf 15369281669) (lf 7047258153) (lf 15369281669) (lf 15369281669)) (node (lf 12617973924) (lf 16980599003) (lf 12617973924) (lf 12617973924))) (node (node (lf 112710479126669) (lf 1958095) (lf 3383707) (lf 112710479126669)) (node (lf 85837127663781805736280084) (lf 139103322218653) (lf 2080963) (lf 85837127663781805736280084)) (node (lf 8560118005452542083208) (lf 59930162339885) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1126004373065261226) (lf 140204511707326) (lf 1126004373065261226) (lf 1126004373065261226))) (node (node (lf 14027071633) (lf 1728659) (lf 2080903) (lf 14027071633)) (node (lf 14966841503) (lf 1013430876934635680) (lf 15302656100) (lf 14966841503)) (node (lf 90673421238059478307651620) (lf 140203907735787) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12819325087) (lf 3211535) (lf 12819325087) (lf 12819325087)))) (node (node (node (lf 1597587) (lf 125908377247941) (lf 3522881) (lf 1597587)) (node (lf 14295408773) (lf 5973385241) (lf 13087604776) (lf 14295408773)) (node (lf 55528357404707) (lf 1892455) (lf 55528357404707) (lf 55528357404707)) (node (lf 132503030849709) (lf 13651140118577370775602) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 1122313) (lf 1679437) (lf 3359091) (lf 1122313)) (node (lf 7969822190145161576584) (lf 1810525) (lf 13893058618) (lf 7969822190145161576584)) (node (lf 96218610196643) (lf 16175145189) (lf 96218610196643) (lf 96218610196643)) (node (lf 12819161239) (lf 17114816699) (lf 12819161239) (lf 12819161239))) (node (node (lf 1187975) (lf 123709085556881) (lf 11543830572) (lf 1187975)) (node (lf 6936696433977169445004) (lf 8265136760400524181660) (lf 15302516836) (lf 6936696433977169445004)) (node (lf 58827831894059) (lf 139104127639781) (lf 58827831894059) (lf 58827831894059)) (node (lf 4094124077) (lf 3195139) (lf 4094124077) (lf 4094124077))) (node (node (lf 10403111059) (lf 12544200349672429731908) (lf 10201194520) (lf 10403111059)) (node (lf 123705863954589) (lf 6778806307) (lf 2080992) (lf 123705863954589)) (node (lf 8707709976289488437388) (lf 8855513644349823500462) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 17114325151) (lf 3277079) (lf 17114325151) (lf 17114325151)))) (node (node (node (lf 13221568645) (lf 1468216364241534982) (lf 3244363) (lf 13221568645)) (node (lf 10268893331) (lf 1843417) (lf 16912810024) (lf 10268893331)) (node (lf 125905424130211) (lf 131407143526599) (lf 125905424130211) (lf 125905424130211)) (node (lf 132503030800529) (lf 16779067602) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 92919001391241) (lf 15906513101) (lf 3424633) (lf 92919001391241)) (node (lf 102815008792731) (lf 123709890977949) (lf 1597519) (lf 102815008792731)) (node (lf 15503515811) (lf 1925227) (lf 15503515811) (lf 15503515811)) (node (lf 12752044182) (lf 139105067049149) (lf 12752044182) (lf 12752044182))) (node (node (lf 1433735) (lf 16174948497) (lf 1695879) (lf 1433735)) (node (lf 8117414157133615890572) (lf 140202833862815) (lf 2064591) (lf 8117414157133615890572)) (node (lf 102816082649251) (lf 139104396091597) (lf 102816082649251) (lf 102816082649251)) (node (lf 103916399599773) (lf 3416479) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 46730922074131) (lf 990910679573217476) (lf 16912678936) (lf 46730922074131)) (node (lf 725166411895472272) (lf 15772475619) (lf 16108011622) (lf 725166411895472272)) (node (lf 4228243495) (lf 1085498367919587536) (lf 4228243495) (lf 4228243495)) (node (lf 581699) (lf 3490073) (lf 581699) (lf 581699))))) (node (node (node (node (lf 1106053) (lf 1613893) (lf 3424553) (lf 1106053)) (node (lf 10537312403) (lf 990910679573102740) (lf 13892812828) (lf 10537312403)) (node (lf 11208532131) (lf 13134568226422340206660) (lf 2081020) (lf 11208532131)) (node (lf 16040452267) (lf 974947) (lf 16040452267) (lf 16040452267))) (node (node (lf 73735) (lf 1044953874766020804) (lf 3359067) (lf 73735)) (node (lf 1253401) (lf 15101272217) (lf 116559775957036) (lf 1253401)) (node (lf 15369314469) (lf 7047274597) (lf 15369314469) (lf 15369314469)) (node (lf 12416491669) (lf 8255135803) (lf 12416491669) (lf 12416491669))) (node (node (lf 42334217805837) (lf 8707854109071898083468) (lf 3187075) (lf 42334217805837)) (node (lf 981886983952621714) (lf 123709890928797) (lf 2064451) (lf 981886983952621714)) (node (lf 97318121824421) (lf 16040943787) (lf 97318121824421) (lf 97318121824421)) (node (lf 1531963) (lf 139104060407996) (lf 1531963) (lf 1531963))) (node (node (lf 3288473609) (lf 14698586323) (lf 2064391) (lf 3288473609)) (node (lf 12819095707) (lf 1013431976714764448) (lf 16107864148) (lf 12819095707)) (node (lf 1417261) (lf 8855504637150434525356) (lf 1417261) (lf 1417261)) (node (lf 4228341807) (lf 3178761) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 1204359) (lf 13758931077) (lf 3375425) (lf 1204359)) (node (lf 14295441557) (lf 122060287819926) (lf 16912711708) (lf 14295441557)) (node (lf 15235080355) (lf 1062977070778040516) (lf 15235080355) (lf 15235080355)) (node (lf 3288719405) (lf 811091) (lf 3288719405) (lf 3288719405))) (node (node (lf 1237127) (lf 1794253) (lf 3539301) (lf 1237127)) (node (lf 6789122479188201341064) (lf 14967087323) (lf 16912842796) (lf 6789122479188201341064)) (node (lf 8412490009117514285188) (lf 132506789404901) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12617973908) (lf 16980598971) (lf 12617973908) (lf 12617973908))) (node (node (lf 112711552966797) (lf 15101206733) (lf 10201653272) (lf 112711552966797)) (node (lf 85837127663781805736280076) (lf 139103053717709) (lf 14227767375) (lf 85837127663781805736280076)) (node (lf 8560118009301034123400) (lf 132507057873125) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1126004373065261210) (lf 140204511576254) (lf 1126004373065261210) (lf 1126004373065261210))) (node (node (lf 14027202705) (lf 14698569875) (lf 85772107743256) (lf 14027202705)) (node (lf 1318945) (lf 1859683) (lf 15436873830) (lf 1318945)) (node (lf 90673421238059478307602444) (lf 140203907735783) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 17114325179) (lf 3244303) (lf 17114325179) (lf 17114325179)))) (node (node (node (lf 1597603) (lf 117111747289221) (lf 3547567) (lf 1597603)) (node (lf 1237015) (lf 15101272277) (lf 13892911144) (lf 1237015)) (node (lf 55528357437477) (lf 108203214782563847118798886) (lf 55528357437477) (lf 55528357437477)) (node (lf 132503030849705) (lf 2056419) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 22541666164741) (lf 5167947789) (lf 3252619) (lf 22541666164741)) (node (lf 32437673631771) (lf 51133398294557) (lf 15033909306) (lf 32437673631771)) (node (lf 11342766243) (lf 132506789388457) (lf 11342766243) (lf 11342766243)) (node (lf 12752191654) (lf 16846250171) (lf 12752191654) (lf 12752191654))) (node (node (lf 1302673) (lf 132505178579089) (lf 12483354682) (lf 1302673)) (node (lf 8117414157133615939732) (lf 15101321435) (lf 1966159) (lf 8117414157133615939732)) (node (lf 102816082665643) (lf 139104127639725) (lf 102816082665643) (lf 102816082665643)) (node (lf 4094124061) (lf 3219847) (lf 4094124061) (lf 4094124061))) (node (node (lf 945840594210685075) (lf 12544200349672429731860) (lf 15033630744) (lf 945840594210685075)) (node (lf 123705863954585) (lf 15504023779) (lf 16107995236) (lf 123705863954585)) (node (lf 3288719403) (lf 9372022478413690945710) (lf 3288719403) (lf 3288719403)) (node (lf 1144019321196232862) (lf 3375385) (lf 1144019321196232862) (lf 1144019321196232862)))) (node (node (node (lf 10000375941) (lf 1892551) (lf 3375445) (lf 10000375941)) (node (lf 10671562903) (lf 15101272217) (lf 17047027752) (lf 10671562903)) (node (lf 11611185315) (lf 1071984270166999238) (lf 11611185315) (lf 11611185315)) (node (lf 797232803100295312) (lf 974951) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 10268844169) (lf 14832738501) (lf 3449251) (lf 10268844169)) (node (lf 102814874558611) (lf 139103053766869) (lf 14228676692) (lf 102814874558611)) (node (lf 8486285992611741450374) (lf 16040960235) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1515689) (lf 139104127525053) (lf 1515689) (lf 1515689))) (node (node (lf 1433759) (lf 132506252353681) (lf 14228185172) (lf 1433759)) (node (lf 2080595991) (lf 17114587355) (lf 2080847) (lf 2080595991)) (node (lf 129205167022243) (lf 139104396091565) (lf 129205167022243) (lf 129205167022243)) (node (lf 12684992669) (lf 3449251) (lf 12684992669) (lf 12684992669))) (node (node (lf 46731190509587) (lf 8117540287063797563540) (lf 17046896664) (lf 46731190509587)) (node (lf 1008894837821505688) (lf 15504007331) (lf 16913317990) (lf 1008894837821505688)) (node (lf 12819243183) (lf 1085498367919587504) (lf 12819243183) (lf 12819243183)) (node (lf 1614019) (lf 3522841) (lf 1614019) (lf 1614019))))) (node (node (node (node (lf 1204357) (lf 55531042021381) (lf 3457321) (lf 1204357)) (node (lf 14295408787) (lf 122060287918278) (lf 116558702215196) (lf 14295408787)) (node (lf 11476967587) (lf 13134568226422340206628) (lf 11476967587) (lf 11476967587)) (node (lf 12819226791) (lf 974931) (lf 12819226791) (lf 12819226791))) (node (node (lf 188423) (lf 1044953874766020744) (lf 3514795) (lf 188423)) (node (lf 10330573015638421454868) (lf 1794139) (lf 15033794604) (lf 10330573015638421454868)) (node (lf 125905424130181) (lf 57731273498665) (lf 125905424130181) (lf 125905424130181)) (node (lf 12684927125) (lf 17114833147) (lf 12684927125) (lf 12684927125))) (node (node (lf 9887797121270329483268) (lf 647239) (lf 3219847) (lf 9887797121270329483268)) (node (lf 1286173) (lf 139103322218701) (lf 2064579) (lf 1286173)) (node (lf 128104447402149) (lf 1941613) (lf 128104447402149) (lf 128104447402149)) (node (lf 94905178124558541550665770) (lf 140204578824415) (lf 94905178124558541550665770) (lf 94905178124558541550665770))) (node (node (lf 10805715081) (lf 14295916691) (lf 2064519) (lf 10805715081)) (node (lf 12819095703) (lf 1013431976714698912) (lf 16913170516) (lf 12819095703)) (node (lf 59926403964941) (lf 1957999) (lf 59926403964941) (lf 59926403964941)) (node (lf 4228341791) (lf 3244301) (lf 4228341791) (lf 4228341791)))) (node (node (node (lf 1335431) (lf 15369674949) (lf 3408193) (lf 1335431)) (node (lf 10537312389) (lf 122059885166742) (lf 17046929436) (lf 10537312389)) (node (lf 1017906985415508131) (lf 1062977070778040484) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 3288703017) (lf 811059) (lf 3288703017) (lf 3288703017))) (node (node (lf 1368199) (lf 1925339) (lf 3359079) (lf 1368199)) (node (lf 7969822190145161576596) (lf 16846135515) (lf 17047060524) (lf 7969822190145161576596)) (node (lf 1368103) (lf 16175145191) (lf 1368103) (lf 1368103)) (node (lf 12349374612) (lf 17114816747) (lf 12349374612) (lf 12349374612))) (node (node (lf 774704907479523460) (lf 16174948557) (lf 10470088732) (lf 774704907479523460)) (node (lf 85837127663781805736230924) (lf 139103053717661) (lf 14228774996) (lf 85837127663781805736230924)) (node (lf 8560118009301034107016) (lf 139104396091627) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1126003273486385306) (lf 140203706269886) (lf 1126003273486385306) (lf 1126003273486385306))) (node (node (lf 7674638256168252833928) (lf 1744981) (lf 94568200896536) (lf 7674638256168252833928)) (node (lf 18144022470681) (lf 6913040483) (lf 1966304) (lf 18144022470681)) (node (lf 8707709976289488486540) (lf 140203907735727) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 140200551866543) (lf 3260687) (lf 140200551866543) (lf 140200551866543)))) (node (node (node (lf 873787397950718084) (lf 125908377182341) (lf 3227975) (lf 873787397950718084)) (node (lf 1252017190627065862) (lf 1777877) (lf 15033761832) (lf 1252017190627065862)) (node (lf 55528357404677) (lf 108203214782563297027211302) (lf 55528357404677) (lf 55528357404677)) (node (lf 132503030833321) (lf 2056403) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 22541666230281) (lf 14027432133) (lf 3375481) (lf 22541666230281)) (node (lf 32437539397651) (lf 123709890978005) (lf 16912957498) (lf 32437539397651)) (node (lf 11745435815) (lf 15638241449) (lf 11745435815) (lf 11745435815)) (node (lf 12752191638) (lf 16846119099) (lf 12752191638) (lf 12752191638))) (node (node (lf 1433745) (lf 16175079633) (lf 1597575) (lf 1433745)) (node (lf 8117414157133615939724) (lf 140202833862875) (lf 1966287) (lf 8117414157133615939724)) (node (lf 102815948431523) (lf 139104396091621) (lf 102815948431523) (lf 102815948431523)) (node (lf 4094009373) (lf 3227907) (lf 4094009373) (lf 4094009373))) (node (node (lf 1220629) (lf 12544182333624451366932) (lf 126454038577176) (lf 1220629)) (node (lf 123705863938193) (lf 15772459235) (lf 16913301604) (lf 123705863938193)) (node (lf 3288719399) (lf 132507192107241) (lf 3288719399) (lf 3288719399)) (node (lf 516157) (lf 3408153) (lf 516157) (lf 516157)))) (node (node (node (lf 11074183301) (lf 14027382981) (lf 3391829) (lf 11074183301)) (node (lf 1253527) (lf 1777817) (lf 102266124582956) (lf 1253527)) (node (lf 15369281699) (lf 1071984270166999206) (lf 15369281699) (lf 15369281699)) (node (lf 3959840803) (lf 206716105719896) (lf 3959840803) (lf 3959840803))) (node (node (lf 11342585993) (lf 15906480325) (lf 3473785) (lf 11342585993)) (node (lf 120409073885339) (lf 139103053766813) (lf 1835203) (lf 120409073885339)) (node (lf 1384489) (lf 15906726115) (lf 1384489) (lf 1384489)) (node (lf 1515673) (lf 139105000063196) (lf 1515673) (lf 1515673))) (node (node (lf 927837191354318982) (lf 6107603027) (lf 1835143) (lf 927837191354318982)) (node (lf 12819112095) (lf 17114587295) (lf 2080975) (lf 12819112095)) (node (lf 1053937981860438178) (lf 132507057627309) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 16980091053) (lf 3482023) (lf 16980091053) (lf 16980091053))) (node (node (lf 46731190542357) (lf 990910679573217428) (lf 94568469331996) (lf 46731190542357)) (node (lf 1008894837821472912) (lf 15772442787) (lf 17047535718) (lf 1008894837821472912)) (node (lf 16040468655) (lf 1085498367919390896) (lf 16040468655) (lf 16040468655)) (node (lf 1630403) (lf 3391773) (lf 1630403) (lf 1630403))))) (node (node (node (node (lf 1335429) (lf 14295867589) (lf 3522861) (lf 1335429)) (node (lf 10537345173) (lf 122060287918230) (lf 15033663516) (lf 10537345173)) (node (lf 15235063971) (lf 13134550210374361710628) (lf 15235063971) (lf 15235063971)) (node (lf 16040583343) (lf 1007715) (lf 16040583343) (lf 16040583343))) (node (node (lf 581639) (lf 1044953874766004360) (lf 3391845) (lf 581639)) (node (lf 10330573015638421438472) (lf 6376104027) (lf 125355869110316) (lf 10330573015638421438472)) (node (lf 11611185285) (lf 7047274537) (lf 11611185285) (lf 11611185285)) (node (lf 103366442385556) (lf 16980599019) (lf 103366442385556) (lf 103366442385556))) (node (node (lf 95118293082253) (lf 1827023) (lf 3416479) (lf 95118293082253)) (node (lf 85835946946058649289785356) (lf 123709890863261) (lf 2080835) (lf 85835946946058649289785356)) (node (lf 8560118009301034123428) (lf 59930565189677) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 94905178115550791936065562) (lf 140204511707358) (lf 94905178115550791936065562) (lf 94905178115550791936065562))) (node (node (lf 11879587985) (lf 1794259) (lf 2080775) (lf 11879587985)) (node (lf 14966579351) (lf 1013431976446263456) (lf 17047388244) (lf 14966579351)) (node (lf 26941055082509) (lf 132507192090855) (lf 26941055082509) (lf 26941055082509)) (node (lf 12819325103) (lf 3162383) (lf 12819325103) (lf 12819325103)))) (node (node (node (lf 1335443) (lf 14295801989) (lf 3440961) (lf 1335443)) (node (lf 14295474325) (lf 1777753) (lf 94569274638376) (lf 14295474325)) (node (lf 1351717) (lf 1062977070777794724) (lf 1351717) (lf 1351717)) (node (lf 26941055115281) (lf 679987) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 1630343) (lf 1053962173398220994) (lf 3285391) (lf 1630343)) (node (lf 7969822186296669536392) (lf 9224371956933029675162) (lf 13087752250) (lf 7969822186296669536392)) (node (lf 10847144907794593103878) (lf 132506789404841) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12617810068) (lf 17114816731) (lf 12617810068) (lf 12617810068))) (node (node (lf 9961593105864873607174) (lf 132506252353741) (lf 11275395112) (lf 9961593105864873607174)) (node (lf 121506572230805) (lf 139103053652125) (lf 1835087) (lf 121506572230805)) (node (lf 58827831877675) (lf 132507057873069) (lf 58827831877675) (lf 58827831877675)) (node (lf 1548349) (lf 1148555359906676926) (lf 1548349) (lf 1548349))) (node (node (lf 1812127763) (lf 51132995625029) (lf 13087473688) (lf 1812127763)) (node (lf 2214830105) (lf 7181475939) (lf 2064608) (lf 2214830105)) (node (lf 8707709974640019669132) (lf 140203773485287) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 17114325167) (lf 3227927) (lf 17114325167) (lf 17114325167)))) (node (node (node (lf 872488965) (lf 8412670172895966150788) (lf 3195211) (lf 872488965)) (node (lf 10268893331) (lf 14564368537) (lf 16107503656) (lf 10268893331)) (node (lf 11342749859) (lf 131407277777063) (lf 11342749859) (lf 11342749859)) (node (lf 132503030833297) (lf 1859795) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 9740061023700435124228) (lf 14832771277) (lf 3408249) (lf 9740061023700435124228)) (node (lf 50031738724379) (lf 139103322218715) (lf 17047175226) (lf 50031738724379)) (node (lf 15503532199) (lf 16175145129) (lf 15503532199) (lf 15503532199)) (node (lf 12349390998) (lf 139105067180221) (lf 12349390998) (lf 12349390998))) (node (node (lf 1302663) (lf 15101206673) (lf 1105999) (lf 1302663)) (node (lf 8117414155484147122316) (lf 17114603743) (lf 2064463) (lf 8117414155484147122316)) (node (lf 129205167038635) (lf 132507057823949) (lf 129205167038635) (lf 129205167038635)) (node (lf 16980091067) (lf 3252619) (lf 16980091067) (lf 16980091067))) (node (node (lf 15944596496403) (lf 12544200349672429617172) (lf 16107372568) (lf 15944596496403)) (node (lf 123705863905425) (lf 15369789603) (lf 17047519332) (lf 123705863905425)) (node (lf 7449485359) (lf 132507192107217) (lf 7449485359) (lf 7449485359)) (node (lf 1441185969645944864) (lf 3424537) (lf 1441185969645944864) (lf 1441185969645944864)))) (node (node (node (lf 13221666949) (lf 15637995717) (lf 3473749) (lf 13221666949)) (node (lf 1237139) (lf 15101272277) (lf 13087637548) (lf 1237139)) (node (lf 11611218085) (lf 1044962122311188646) (lf 11611218085) (lf 11611218085)) (node (lf 12685090981) (lf 2056315) (lf 12685090981) (lf 12685090981))) (node (node (lf 11342651529) (lf 15906611405) (lf 3506553) (lf 11342651529)) (node (lf 837756402579759250) (lf 123709890928845) (lf 15302418532) (lf 837756402579759250)) (node (lf 10920940892388331929636) (lf 15906726059) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12416524441) (lf 139105000063164) (lf 12416524441) (lf 12416524441))) (node (node (lf 1187857) (lf 5704933395) (lf 15301927012) (lf 1187857)) (node (lf 14966595743) (lf 1013431976714764496) (lf 15034122324) (lf 14966595743)) (node (lf 1053944579064430763) (lf 139104127590605) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 16980091037) (lf 3547567) (lf 16980091037) (lf 16980091037))) (node (node (lf 46731190509573) (lf 972894631594852500) (lf 102265050841116) (lf 46731190509573)) (node (lf 1008894837687255184) (lf 8634112179769926238370) (lf 2064624) (lf 1008894837687255184)) (node (lf 11745452199) (lf 1085498367650955440) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 3522845) (lf 1728707) (lf 1728707))))))
set_option maxRecDepth 65536 in
private def p2478410 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1416279832309f1 0x8ba283c20d04f1 0x52167c2bd059e 0x6a40d581210102) (w 0x48400a45098382 0x3c402e450b822e 0x111c21b40f181ea 0x143e16083bc8a1b)) (q (w 0x8a41ea84330831 0xb1411745118002 0x111c20e4513856e 0xaec165822e8a2b) (w 0x10461ef84108a2f 0xf9400083d707a9 0x3340648045016a 0x2d621d840e808b))) (q (q (w 0x4aa1f2c10705fd 0x10b2002c005001e 0x96c172412b8892 0x5b40828160885b) (w 0xae4172410582e2 0xf9c22183e28a33 0x17201bc04f006e 0x98414243e381ee)) (q (w 0x110e130828687cf 0x6aa28dc43b0871 0xb0413e451d810a 0xfa422284168a3f) (w 0xe62290c04f0452 0x114c00a452385fa 0x133402e44af895e 0x12ec00a452588b6)))) (q (q (q (w 0x149e08f84a68977 0xefa294c0810355 0x45c0d4452b86b6 0x14260e085090a5b) (w 0x109a297c447084d 0xf7c1ff450d8a1a 0x14c606e805c87ff 0xc8c183417b82f6)) (q (w 0x4cc0db453385da 0x14de10d82888a6b 0xef229cc36b0791 0x8ec1de453b874a) (w 0x37c07c423b847a 0xe0206fc2df05d2 0xc320cac19506b6 0x111c1fe453d86aa))) (q (q (w 0x14fe179830a888f 0x1722a0c18100b9 0xea41174543826a 0xba22a3c3a70a8b) (w 0x3742a045498496 0x140a06ec1cb039a 0x9f22a0c3ab0762 0x5540e6454b84c2)) (q (w 0x153e1ca82868a9b 0x12d22a8c2d70795 0x79c0e4455383a2 0x155620b822883cf) (w 0x79a2abc20d0615 0x7a40e5415382a6 0x54c02e81e78172 0x3ec02980fe82a7))))) (q (q (q (q (w 0xd341ac854481f7 0x2fa07fc3c30782 0xbb418240e381c6 0xe44137830283d3) (w 0xe4610d828a84df 0x9e22a2c25900b9 0xe9429c4559840e 0x156628b85588a73)) (q (w 0x156e10d8137063d 0xd2c2aec2f50615 0x158616982de8abf 0xe040c9c19300b9) (w 0xd341bc456381ee 0xa022b3c3690acb 0x84413c456984c6 0x15a615d85688ad7))) (q (q (w 0xf0c1df83a70a25 0x15be04e81b68adb 0xfda1f1c0f307c5 0x78405281f7016a) (w 0x2d60db81b30126 0xe4c17a85130779 0x12b40ee85028ae3 0x81c13d4573831a)) (q (w 0x6cc27381a1053e 0x8a41ca85470566 0xd141a48347077a 0x137426384c909b6) (w 0x9ee15881dd095a 0xc140f482f1025d 0x71c0808000825f 0x32c064816500ee)))) (q (q (q (w 0x9ec11483a3016e 0x10040978349068e 0xf4c1eb83d1082e 0x79402783e907d6) (w 0x75c0ee84b7095a 0x5e4096850309e2 0x4fc01a803303c2 0x73c2b9814103ee)) (q (w 0x3bc263846709b6 0xff421a83e10812 0x103c21b83d9084e 0xf74202843907b6) (w 0xce194839d087a 0x10fc01ac42507f1 0x4240b04077814a 0x12c0b840cb82fe))) (q (q (w 0x42609981b28203 0x6e105801b0485 0x151c1d383950ab1 0x4be1d284c909ba) (w 0xc2a0b0c2a30a91 0xcdc2b141658412 0x584079850106b2 0x137428984690496)) (q (w 0x156c27e41718992 0x13f20bcc3930736 0x80c13b417f8736 0x82e04e81b4838f) (w 0x109c183838b04e9 0x15b4278427b883a 0xe9426e84c90693 0xe741c1830687a3)))))) (q (q (q (q (q (w 0xe0e0ee84ad0226 0xe7420f838504e9 0xf441c1842907ba 0xd1c2884383874a) (w 0x8a620c8228868f 0x9c41ea82b307ae 0xe2c17782f10002 0x9ec183807f00f6)) (q (w 0x9ba000c427083a 0xe3c12e825f068e 0x45408883850716 0x109c000827504ee) (w 0xf841ec8431083a 0x6da000c435086e 0x4256407b813e 0xedc0ee848d0706))) (q (q (w 0x119c26d839f03be 0x13742a38231098e 0x100a000c3a50992 0x9340ca407f8876) (w 0xcdc26484dd0a8e 0x58423d4111874a 0x6ca08ac0eb01de 0x7840cac1bb026e)) (q (w 0xdcc278811503ee 0xde41c0817d0312 0xe9c0ef83b9091a 0x13742a3824d06b2) (w 0x44425681d10992 0xf6c20783ab096e 0xcdc0bc839d0872 0x14041ac8349074a)))) (q (q (q (w 0xe9426484dd0a8e 0x5c414c80de8223 0x15b41c081df0332 0xd6412684f10a26) (w 0xe9c08883210a02 0xe9426484dd0a8e 0x69404c80728223 0x1ce28483950a16)) (q (w 0x4c4121821f0291 0x2a400a804d0512 0x1cc0d680810112 0x3cc1f180f70182) (w 0x77c1db81dd02c2 0x92c01f85090382 0xa44278847b0a26 0xe9c1ca8111051e))) (q (q (w 0x151c23483ab0752 0x1ce1d284c909ba 0x137426480ff0a01 0x14041ac83488133) (w 0xe9426484dd0a8e 0x13dc1af81648183 0x151c1c983210652 0x1cc24d84c909ba)) (q (w 0x6f42b740f3874a 0xa6417440ff825a 0x5f40cd80670223 0x1404098c3790702) (w 0x13742a384f10496 0x5261d280730992 0x504018809d015d 0x7dc0f0820a8283))))) (q (q (q (q (w 0x50420183db081e 0x11ec14880328283 0x13f41cd814102cb 0x1404198832d09ee) (w 0x6341d584b703a6 0xc84039849b095a 0xedc1dc81dd0292 0x151c08a8299074a)) (q (w 0xee41d284c909ba 0x3040d2819f09e2 0x45608783a5091a 0xe9c26e82cf0131) (w 0x4541d281df0992 0x4561b083c28133 0x44c1cd81bd02c9 0xcc419684f709fa))) (q (q (w 0x1404256849b0262 0x87c121413189e2 0x2a407b8289009a 0xa3c148854908f6) (w 0x2a6125801b072a 0x11ec02680f702c1 0xe6c10180330486 0x13dc27e81130002)) (q (w 0x2a42808331065a 0x6b40a480750036 0x12b4278824b0262 0xedc1dc81dd091a) (w 0x151c07980c103be 0x1cc24d84c909ba 0x9e2000c099074a 0x6e1ca82e9046a)))) (q (q (q (w 0x6aa019c29f09e1 0x4ba026c1df011e 0xe9400084e70542 0x2661f4804e80e7) (w 0x29c054c3df07f5 0xcc27340c18882 0xdca019c3a50002 0xe041be810d062e)) (q (w 0x154033801502be 0x37c1098085034a 0xcc13c827d0036 0x93c2b681df03ba) (w 0xe541c9850106b2 0x145c2a384690756 0xe9c264800109ce 0xe94278807309ba))) (q (q (w 0xce21d83f68037 0x14c2039c38904e5 0x37e0db81b5030a 0x9f2079c2bb055d) (w 0xe62086c261052a 0xf40a5413185f6 0x49418641418332 0x5261a1815c824b)) (q (w 0xc2a0a5c45300b9 0xe14139415d8662 0x58604e80b082bf 0x1720b2c25705cd) (w 0x150a0b8c1ef03e2 0x5e60da81b30136 0xb5c14c854f0795 0xda41a7837c82fb))))))) (q (q (q (q (q (q (w 0xcb41b5837e8337 0x84e0fd8216833f 0xfb210bc35d06f9 0x12c40a5421f885e) (w 0x8d604e828a8297 0x6e2121c2d7079d 0xf2a125c02b005a 0x722126c2ad0556)) (q (w 0x64402e42578766 0xa6416f4191832e 0xb5c138c25504df 0x19e033817a84f7) (w 0x13ca0bdc4490811 0x87c02742898652 0xa8610d831a843f 0x522155c2d705c5))) (q (q (w 0x9241b941498306 0xb3e10082fe855b 0xdc2174c20107c9 0xb409d42ef8492) (w 0x25601280948277 0x7a2013c0270431 0x98c07941e98646 0x50619b814081e7)) (q (w 0xda10cc2010ae1 0x6fc0bc40238046 0x13e1f5804e806f 0x5e622484230551) (w 0x1552154c413080d 0x10cc20a42f1888a 0xc1e21983ee85ff 0x52100c2010029)))) (q (q (q (w 0x7fc00a41fb83f6 0x7f60fe801483ff 0x5218bc4b90029 0x124400a431b893e) (w 0xd1e26480148687 0x521a4c4bf0029 0x11bc00a43718902 0xe0e262801486e7)) (q (w 0x521c2c4bd0029 0x4411740158982 0x26004822e8023 0x8ba009c013045d) (w 0x7e4013422f88aa 0xbc0fe4027848a 0x7f622b831683f3 0x3ca117c459045d))) (q (q (w 0x114418d40f38752 0xc5e2278342848b 0xd2218dc469068d 0x11341b8434388be) (w 0xd2622d84ba868f 0xe0a1b8c44b06e5 0x11741c2437388ca 0x5623080148707)) (q (w 0xd220a9c1d902a5 0xec40e443858022 0xbd41cc438983d6 0xeae1da82ae873f) (w 0x12521dbc25b0701 0x12721e8c4e90652 0x11fa1e9c1d303aa 0xf4e1e9847d03a2))))) (q (q (q (q (w 0xd1a1c2c0130709 0x12ba1a3c0130022 0x9121eac0130022 0x30a1ebc0110026) (w 0x30e06c80d50106 0x9ca06ac0830355 0x441a1425f84be 0xf5e00483d687b3)) (q (w 0xf6e25084a906b2 0x63e0c7804102d5 0xe621eac00907a9 0x3bc24343dd820e) (w 0xf86089830487bf 0xf021a3c009068d 0x241c243e583be 0xbac096831c870b))) (q (q (w 0xe62096c305027e 0x8240ae431d84ce 0x4c008831682bb 0x9ca104c4930012) (w 0xacc0bc825d054e 0xe6205bc25d016e 0xf620bcc1ff0402 0x13441ac80130012)) (q (w 0x4400a420189e6 0x5626a80130012 0x52153c35506be 0xb92159c35b06c2) (w 0xa9c10043d9849e 0xfa61aa83bc8403 0xe121f5c0010781 0x441b94385899a)))) (q (q (q (w 0xfb626c80130012 0x14821f7c3310619 0xf1a1fbc467098e 0x4421fcc369075a) (w 0x322088c4f104aa 0x14da059c0b301da 0x912076c09f04d2 0xe5c13f43fb8252)) (q (w 0x100616b83e687fb 0x85e0cb8253042d 0x89a129c1bd036d 0x6640c9422784aa) (w 0x666199853c8327 0x141a199c01b07d1 0x98413c4403852a 0x101e04981b6880b))) (q (q (w 0xe721fec20307f9 0x3a41e444098a1a 0xf1a209c36b078e 0x104c2a2441585ae) (w 0xbe4150419f833e 0xdac20a42f986ce 0x5dc0ba8312882f 0xc4e16b828482ef)) (q (w 0x9d613a838b0605 0xd1a181c3af0639 0x4dc03d431d8906 0xe2e09c81b6868f) (w 0x106616a83af0795 0x13a20ec2930a3d 0x532027c22902a2 0x91c1e3414d807a)))))) (q (q (q (q (q (w 0x9641c041518492 0x9e404281fa848f 0x814011424984fa 0x81611e82128047) (w 0x84e08b81210635 0x6da11ec137036d 0x7fa20fc02b005a 0x9940d681170242)) (q (w 0x6dc07281b28847 0x76405d80d681cb 0x9a404f828c884b 0xcd619a855c851b) (w 0x137400980110635 0x55e0ab81cc884f 0x224214c1210359 0xac40e3830a885f))) (q (q (w 0x137400484268863 0xf5625883d4884f 0xa9a1ebc4a107ad 0xd4c15942a786a2) (w 0xbe619682f88567 0x5721edc2b307b5 0x107c06f415d86ae 0xfde26d83f681bf)) (q (w 0x107205bc3a3016d 0x2f41d5441d84c2 0xd741a783ec8757 0x46c0938372869f) (w 0xbb420483e08867 0xd5c1a583ec8813 0x87c1f880948697 0x95e19f8256843f)))) (q (q (q (w 0xcfe1da80bd0395 0x7360ad83b30399 0x8e61bf823906f5 0x97a1f5c2c907d5) (w 0xed42a6407980f2 0xf0205ec1d9017a 0x4a12fc3bf047e 0x54a1b0c36106a6)) (q (w 0x12c02380130766 0x5ba0a9c00d017a 0xd841a7416f8236 0x55405e81d902de) (w 0xb24276415382a6 0x76427f82b30786 0x125a05ec0bd02a6 0xe940a841538512))) (q (q (w 0x6aa0a8c4d909ba 0xb82043c087037a 0x77c04341558532 0x2561838094810f) (w 0x5be19682550445 0xa2615c82670755 0x7e13c801f04f9 0xb2615e8353084d)) (q (w 0x172078c15101e1 0x54406e405d82a2 0xb860a883e281bb 0x37a10cc1510431) (w 0x5440c840df82a2 0xde0a880368323 0x19a0b8c15102e1 0x544009406782a2))))) (q (q (q (q (w 0x460a880108027 0x64a004c1510011 0x5440cf419382a2 0x2f60a880bc833f) (w 0xfb20a8c2610805 0xdb402e4307875a 0xf2c1e482dd069f 0x4c0fd436182e2)) (q (w 0xf0e11783ab8022 0xe0a108c2150422 0x85600880090026 0x8521f1c1eb0371) (w 0xe941e343f18596 0x10e616984268807 0xefc24682c90959 0x172164c3c104be))) (q (q (w 0x5c401b403b8076 0x4e418f4037883e 0xde4035837a8273 0x596170816480d7) (w 0x2400880130685 0x4c008837085c3 0x12406c43438012 0x61c0b2817081b3)) (q (w 0xa2c01784030aa2 0x27414d8287072a 0xbec09c416585ae 0x61e1aa83ee8273) (w 0x852014c0290075 0x97c276834d057a 0xa2e04481ac8077 0xa6e08b81210705)))) (q (q (q (w 0x2bc056806501bd 0x75c0d44065813a 0x8341988222815b 0x88e15d83f0815f) (w 0x420d7c127035d 0x4920abc0bb02ae 0xe0a092c2f506a2 0x2040d642bd8a52)) (q (w 0xdee14d81a68103 0x6aa1f7c34d084d 0x27c14343f18376 0x9410f440384d2) (w 0x7408d8372804b 0x76c0d481ab01aa 0x49c08d831681ab 0x484122411b891e))) (q (q (w 0x46e08d811f022e 0x47e176832507c1 0x49e1aa82190331 0x49a0ccc2c50779) (w 0x53402e41278246 0x51a0a6c3370326 0xcdc0c9814d026a 0xe041a682ac826b)) (q (w 0xecc008414d86fe 0xae4163815782ae 0x3741da81568327 0x34a023c04b008e) (w 0xc72069c0bb0326 0x55e1a980dd856e 0xc7208ac2c50229 0xefa0edc3a70752)))))))) (q (q (q (q (q (q (q (w 0x4540ed83c102ae 0xb3a0abc1cf07a6 0x6f410541db867a 0x3bc03e80a4843f) (w 0xac050805c855b 0xbb61aa834a859f 0xf02111c2c10445 0x7042174317874a)) (q (w 0x64e0ec8192863b 0x34a01bc1bf006d 0xc9420440d383b2 0x4c0bc41bf8736) (w 0x8cc06641d98012 0x6ec0da423384ee 0xcf614c8390864b 0x9211ec1bb0479))) (q (q (w 0x7ea012c0db00de 0x7c12440218042 0x244042838280df 0xc2e1ab830a8697) (w 0x7c13c82070785 0xd5e01280c8803f 0xdce005800306e1 0x34a1bfc5530955)) (q (w 0x2c0418425008e 0x4cc19b8146808f 0x18c01140d38376 0x18e12881548047) (w 0x3620a3c08d035d 0x4c078805d058e 0xd3a06cc15902b6 0x5561e583c905b2)))) (q (q (q (w 0x56607882c70859 0xf34172836d01e1 0x5f20d7c24f058e 0xd3e16b81af0056) (w 0xb641e2819106f9 0x9e013831485b3 0xc561d283b10969 0xda410a437d8aa2)) (q (w 0xf2c1e4825f05b6 0x78427781d70723 0xdf427684b3062a 0x1544277437d83c2) (w 0x57427a43b383c2 0xd421f839d0646 0x13ec049839b055a 0xf34245836b02fa))) (q (q (w 0x13fc27782d7069e 0xeb41f6839303c2 0x13b201ac3b3075e 0x27c0bc8121026a) (w 0xc940dd81090142 0x27e12580010aa2 0x4262a8839109d9 0xa82090c01103b1)) (q (w 0x54c27c82f506de 0x54e24b8321064e 0x2a41ff83570559 0x14ec03e84410562) (w 0xc9c1ac8487073a 0x17c09081df0736 0x125408482db09d6 0x14e41b08369099e))))) (q (q (q (q (w 0x27c27683cb0792 0x78c12580010aa2 0x77c084409f83c2 0x42a8809f07be) (w 0xa4401a837d03c2 0x27e0ef83ea806b 0xcf2090c22f0241 0x7d401a415d8126)) (q (w 0x7660e98486806b 0x1de04980770739 0x7d611d835f0a7d 0xefc15b8257084d) (w 0x8ee0eb83c104be 0x32406680610049 0x3bc05483ff055a 0xa64113402580fa))) (q (q (w 0xe7410183210a02 0x94210844104ee 0x1f401a84db0062 0x1041fb40618522) (w 0x145406680b70086 0x1061f983f5088e 0x94030842102bd 0x109c19c8041014e)) (q (w 0xac416282b7095a 0x136c1df83bd03ba 0x74c07781e503c6 0x784000823b096e) (w 0x140c04f848d00fa 0x1402020c291006a 0x97c15b8427069a 0xd6428040618782)))) (q (q (q (w 0xd3421c8270816f 0xd428180b70a02 0x402080610776 0x29a020c0350a06) (w 0x9603e80a9004a 0x73c0e881d30591 0xd402084f080c3 0x20c10981a8806b)) (q (w 0xfba020c3f10376 0x77c02040b7856e 0x48416383d88083 0xb92064c3c706d2) (w 0xd3c183415f847e 0x3220e8c5510832 0xd7416c40c9875a 0x124061423b849e))) (q (q (w 0xfb2024c22b058e 0x56421682b90192 0x7440f7817101e2 0x13bc23282d709fe) (w 0x64c02340c38916 0xb1406e40478176 0x27c16b827b07f2 0x30c04f84890186)) (q (w 0x8041a684f28177 0xd3427640c9854e 0xec1df40dd842a 0x77c01dc00107ca) (w 0x2ec24380bb0186 0x81400381da8177 0x19c0af40078612 0xcbc11c83cd06f2)))))) (q (q (q (q (q (w 0x662033c24f06d6 0x25402740c386b2 0x1454139807904ba 0xcc0e280b3055a) (w 0x1034207817b088e 0x5c022404f8816 0x7dc05380cd0316 0x104405483ff004a)) (q (w 0xe3c0ce82730842 0x940b981c4802f 0xadc13d404582f6 0x10d4022844080f3) (w 0xedc190839d008b 0xa4407780350312 0x25402781f6812b 0xa4403e80ef006a))) (q (q (w 0xd400b404f80be 0x118c148807d01de 0x9a00bc4c309ae 0x104401281f702ea) (w 0x106c21082ff0256 0xe841d180730452 0xac400b804f070e 0x1f4077803504f6)) (q (w 0x130c26b84630522 0x8c427d839b00be 0x9e11f827a802f 0x14541194017802e) (w 0x2540fb840d088e 0x1f40778035009e 0xc841db404f8522 0x940fb81770312)))) (q (q (q (w 0x106c210812b0822 0xe341c7827300bf 0xa4403e80ef006a 0x17c03940958736) (w 0xd404a804f070e 0xe6c148807d01de 0xa6401e8226809f 0xe6c1ce83270932)) (q (w 0x3bc01a8044807b 0xf40038302808b 0x112003c4fb04da 0xf6139838f00e6) (w 0x10dc208851503ee 0x13c1ba80070882 0x5c1f6827b0562 0x7ac1b284fb096a))) (q (q (w 0x105420b836107f2 0x3bc01a82d70aa2 0x1194231829100fa 0x1e05d84c309ae) (w 0x13fa00bc17102a9 0xdb41674007800e 0xb5c0b8817d079a 0x13c158827a808b)) (q (w 0x13ec26184d708c6 0xc542328045004e 0x9e1d783ad07da 0x103c019815d0559) (w 0x85c255818d03ee 0x19c1e6849902e2 0xd416b802706d6 0xfb4232829101de))))) (q (q (q (q (w 0x13fc00383af075a 0x1e409040078176 0x406182d707f2 0x7742544027800e) (w 0x104401281f70316 0x134c07780350882 0x100c08c81fa804b 0xa641868335024a)) (q (w 0xe74190850502a6 0xefc1de82b1004a 0xbbc1cd833b0682 0x118414880bb09f2) (w 0x15440f782d7078e 0x94413740258002 0x11840b882d7058a 0xc0a022c0010aa2))) (q (q (w 0xabc05f828d0632 0x11400a82b704ce 0x7c40f5802506de 0x31416b8551078e) (w 0x1c01380010176 0xc4060839c800f 0x9041c0806d0642 0xb74168805d046e)) (q (w 0xf241e5824d06da 0xc3c15881c6802b 0x52012c33306aa 0x91a00ac45d04da) (w 0x9e1cd839d0642 0x9c21b85150079 0x540f581710966 0x1f407783bd0562)))) (q (q (q (w 0x406280a301f6 0x133c0c480bb09de 0x31a00ac39b08ba 0x9d40b3802301b6) (w 0x14bc15680a703d2 0x10dc05483ff0a2a 0x62c191839d0882 0xd5425284e9037e)) (q (w 0xe6c00a834506b6 0xd40fb84cf09d6 0x2ec277807d01de 0x13a40918024802b) (w 0xc841938323092a 0x146c275839b073a 0x54206840f0a2a 0x5605d84ef00fa))) (q (q (w 0x5429c81ef033d 0xd40fb818908ba 0x13b4277800101de 0x8e05d80070522) (w 0x13a41e881130259 0xde4252834506aa 0xcb412c81890322 0x5c411e8495033e)) (q (w 0x14e41b5841303de 0x11741568093002a 0x103c297803300fe 0xa442768023081a) (w 0x2ec00384ef0002 0x4e400c81fa800f 0x86c076816f044a 0x5fc19682550532))))))) (q (q (q (q (q (q (w 0x66191839c802b 0x30c1df80b70781 0x16c07c81108047 0x7ca012c0a300aa) (w 0x5340ca813701ca 0x27c1c083bb004a 0x960eb81bb09e2 0x8f427e817f0031)) (q (w 0xcc28d82ad0126 0x940c481f7081e 0x3bc12a83370046 0x49c04f84f7091a) (w 0xa4401a84f10a02 0x6600385030002 0xd5410c83310861 0x541ce402587d2))) (q (q (w 0x146c01284f70652 0x7dc206840f0a2a 0x3bc03e84ad031a 0x27c011848d03ba) (w 0x6424d84f10a02 0x41488469006a 0x12a2003c0070a06 0x5615983db069a)) (q (w 0x7b40e48183079d 0x33c0e681788033 0x172011c08d0106 0x56c05c812100c6) (w 0x3c414481c90396 0x73c0f582d70032 0x1194046808302f2 0x5241214019800e)))) (q (q (q (w 0xe240f3833f01b2 0x9623281cf03d6 0xb1c15c80230241 0x11940e780250032) (w 0xb41f14019800e 0x51c02381790056 0x1c0e78019017a 0xb5428c401989de)) (q (w 0x96c024819b07da 0x5c02980f5032e 0xdfc23284ef09fe 0x5e00381cf0032) (w 0x6627781eb0aa1 0x6425a81d30915 0x3f200bc007002e 0x1c406b80d1058e))) (q (q (w 0x16c0c080cb0372 0x5b421981a300aa 0x660258101020a 0x7c4277823b035d) (w 0x13fc1ae80190322 0xeb41f684650762 0x74c24580d5075e 0x5c1d8837f096a)) (q (w 0x5e00381cf0146 0x1c0e781eb0211 0xea00cc0170002 0x5c00381cf07d6) (w 0xadc1a983d48047 0x55c1e083bf03a6 0x961e981cf022a 0x9400381d90965))))) (q (q (q (q (w 0x6401180170002 0x27c2814017800e 0x6600b84f1002e 0x15040e7852b0a01) (w 0x123428181d5095a 0x6600b80070032 0x12dc281800100c1 0x600b80070032)) (q (w 0x3e2003c2930801 0x1ea00bc0a100d2 0x8441854019828a 0x9614982aa8047) (w 0xb7a013c2db01e5 0x9841438025002e 0x13c200bc29305ae 0xa5413f402581ee))) (q (q (w 0xb0c16684ee8063 0xd60dd84288067 0xcc01dc08f0219 0x4a408e81fe807b) (w 0x8ac1168362808b 0x6cc0a08170808f 0x12e147854a8093 0xa7c16082550ac1)) (q (w 0x7ec0ff8278809f 0x8bc00980090022 0x30c1a6804f00ab 0xb0414f801b0a1e) (w 0xf040ee8362809f 0x8ac027801b0a1e 0xa7c1318507045a 0x148c02a404f8582)))) (q (q (q (w 0x98400d8279040e 0x214048831b009e 0x7a027c29f0582 0x13a02ac39705fa) (w 0xb04045808f002e 0x81c1d54017883a 0x5c275404f841e 0x59427d401789f6)) (q (w 0x423a84fd09d6 0x69a00bc01709c2 0xaec00a405b8122 0x18614e816080bf) (w 0xac0a583e308d1 0x16402b8051005a 0x1494003838280c7 0x6e41b981f30002))) (q (q (w 0xc015800b04a6 0x144017802d001a 0x18c0e1805900ae 0x1e19580168007) (w 0xba2005c2f3002d 0xdac00b400d8622 0xb618f80168057 0x5a017c3110275)) (q (w 0xbec00b4051865a 0x1661b3801680af 0x5a031c21b002d 0x4b400b40678262) (w 0x1c617c801680db 0x5a039c38b002d 0xc440ed4079847a 0x1f60fa801680f7)))))) (q (q (q (q (q (w 0xc6a00bc347002d 0x7e40ff82930626 0x41a483830006 0xa3c18983828107) (w 0x23600181ff03f2 0x5c202ec00300b9 0xc0ff40938006 0x27e0018248812b)) (q (w 0x4d2050c0030845 0xc03740a38006 0x86001802080df 0x13a024c0030091) (w 0xc022404f8006 0xf2403580928007 0x1ae08581b2808b 0xf2a00fc223003d))) (q (q (w 0xa6c02d409381c6 0xaf2053c51d0706 0x6402240898112 0xe64006807b06d2) (w 0xa6c05084f1074a 0x29c27681a50246 0x13bc239800109be 0xd40d68383002e)) (q (w 0x11cc00084df0696 0x9c16d80928033 0x88c1de835901ba 0x13b4130839905fa) (w 0x9e27783a5001e 0x45c09980e50145 0x37200cc4ed0032 0xc5c1df825f0576)))) (q (q (q (w 0x6201ac4ef09e2 0x2241bd40198376 0x1160e0852d0a52 0xc741c1809d0a69) (w 0x1ee00c81c10102 0xd641cc826b0021 0x13b42b38381001a 0x50c0a280ab00d2)) (q (w 0xe9401b82530072 0x70404b807909e2 0x11414d81a509de 0x3603d81230032) (w 0x137a00cc02b078d 0x21c01e84730002 0xd2c1fe403789de 0x1c401383990a66))) (q (q (w 0x75c111829504c2 0x9e27783a5006a 0x47c015805100d9 0x1fc013853b068a) (w 0x13bc206840f0a5e 0x3424a81130652 0xd6416d80dc804f 0xf2c1b482230a76)) (q (w 0x9c0fb81e10792 0x41ef84df09da 0xe940068495031a 0xdc24381d509de) (w 0xa5c032402789e2 0x11ca015c1bd0116 0x3ac030403581fe 0x7bc0f881f70052))))) (q (q (q (q (w 0x1fc207820b03c2 0xca40c68035027e 0x11cc0de81d50226 0x13c401b8487004e) (w 0xe0a013c00d092a 0xe6413480030516 0x2740de800b00e6 0xbdc0c384ec8007)) (q (w 0x6dc001802f023a 0x34105809d03de 0x11cc0de84ef074a 0x137c01384e90002) (w 0x9841cf82228007 0xe9401384e902a2 0xe278800309de 0x13c41d2852b09d9))) (q (q (w 0x13bc00184a503ba 0x2e031802c8007 0x132a006c1bb0359 0x7f2013c4710002) (w 0xb600980110012 0x1592017c3510aad 0xa7c001403580b2 0xe61608002806f)) (q (w 0xa022c2c50005 0x93c0014059857e 0x19616b800280c7 0xa036c2d50005) (w 0xa8c001407184aa 0x1e614c800280e7 0xa03dc2b50005 0xb4c001407f856e)))) (q (q (q (w 0x21e07b80028103 0xa044c2df0005 0xb9c001408b85c6 0x24e01b812e8007) (w 0x8a00fc037003d 0xe41e040238456 0xb603f802c812f 0x222051c03904f9)) (q (w 0x11401640a780e2 0x1cc01b8026805b 0x136a013c4d3014e 0xfe2013c02700ca) (w 0xb426d80ab80ca 0x222013c4d3004e 0x222016c08b00d2 0x135a031c06300b2))) (q (q (w 0x48c2934027804e 0x2ce000846c80d3 0x7400482cb0501 0x761d483a7072a) (w 0xbc204cc0270131 0x20400f4027804e 0xef40448261069a 0x6c14780710072)) (q (w 0x98c03d8506803f 0x2e600084e6816f 0x22205dc0710449 0xbac1cc40bd80f2) (w 0x1141c240bf860a 0x2241fc84e500fe 0x139c038807900ca 0x19400c407989c6))))))))) (q (q (q (q (q (q (w 0x109c03880348033 0xccc003807d00fe 0xe41de40078036 0xca400384f6806b) (w 0x9406f4007864e 0x704012c061013a 0xcc2464061807e 0x84c02d831a80fb)) (q (w 0x1ba02dc51d0a5a 0x20a007c00f006e 0x84c006809101a6 0xd342138263001e) (w 0x140400d83bd06b2 0x427385030072 0x2d204ec06108f6 0x20c099809d0312))) (q (q (w 0x84c00680750122 0xd342138263001e 0x14041de801f06b2 0x6ec02d81cf0072) (w 0x139c020848d01de 0x6c030847b0002 0x99404a400f8a06 0x10604380b0803f)) (q (w 0xfe01f80730175 0x2c411a82210005 0x37c0da80e9053a 0xe0de809b00a6) (w 0x15bc01281850051 0x102012c1bd043e 0x6c40c2805d0052 0x9600180248053)))) (q (q (q (w 0xaba01fc337007d 0x19c037404181c2 0xc01440538072 0x1cc0de820b0ade) (w 0x12a2014c0b30007 0x20c09984ad0092 0x6ec23680850122 0x16e1cd80168093)) (q (w 0x14bc29982030061 0xc6191839d086e 0x5c01880390095 0x43c034811b00b6) (w 0x6ec024800d0142 0xcc4017400d827a 0xb2c1eb84a905ea 0x1410685690502))) (q (q (w 0x161328085035a 0xd200bc11d07f5 0x24400e8569002a 0xa0a00ac021048a) (w 0x144005401d852a 0x80c01c801c8017 0x694254800b0a66 0x40c00b84a7021e)) (q (w 0x340028015020e 0x1d420380a48017 0x54081800b0356 0x110421b80a90a5e) (w 0x5c2538329073a 0x13423e80ef000a 0x128c006848f08da 0x9841ee806e8017))))) (q (q (q (q (w 0x2c14780390126 0x204079400b8946 0xe64035805501c6 0xa3c01c809304c2) (w 0xc9c03b81b6802b 0x101200bc0570216 0xe9c1d483b9009e 0x98414a80170732)) (q (w 0x1d40488083002a 0x2c0d481ad015a 0x13423e80ef000a 0x128c006848f08da) (w 0xc5c02f83be800b 0x2c0d080a28017 0x98414a84ad0036 0x128c01584ab000a))) (q (q (w 0xa5402940058052 0xe6c25683a504c2 0xa425184ab000a 0x2e01b80b6800b) (w 0x36107809104fd 0x22200ac1d7012d 0x101403283e7043a 0x440fc40178072)) (q (w 0x1200ec0130012 0x1141a1402183ba 0xf1a014c0ab00fe 0xd0c03683a506ee) (w 0x1b405e8359069a 0x14ec1ac834d0686 0xa623b847b0052 0xae03f806d014d)))) (q (q (q (w 0x12017c3550069 0x58c023400586b6 0x2404183708063 0x2e2023c0130022) (w 0x8404b403d807a 0x2e428180218036 0x10c0a780268093 0x5a40f281e30132)) (q (w 0xaa40fb818f02d6 0x2fa013c18d0822 0xa9413180270856 0xd340e78113084e) (w 0x12dc27b834506b2 0x1c0178035012e 0x131c233801b002a 0x123405c800f0936))) (q (q (w 0x1e2818049007a 0x4077807d09cd 0x139c01d848c801f 0x1c00080ef001e) (w 0x4001846a800f 0x5601b8016801f 0x123400784850916 0x11ec0038500801f)) (q (w 0xcc0074007804a 0x3e047800e802f 0xa200ac01500f1 0x5600a800100e6) (w 0xb8200cc3a50031 0xd5400a80ab0056 0x44046402586b2 0x29c03f80130012)))))) (q (q (q (q (w 0xd6400a80ab00ca 0x8240fc803e804f 0x4c0048011008e 0x540df80ab0056) (w 0x940028359068a 0xaa002c019004e 0x541424019802a 0x4c00881f9012a)) (q (w 0x19405580190012 0x24022853a8013 0x24c01a4005800a 0x1600280068013) (w 0x13fa008c0590ad5 0x1a009c0c905da 0xe5c008401580ca 0x2bc2af801d0046))) (q (q (w 0xdc10680710662 0xc0400940118016 0x6600f809e8027 0x1a00ec2950885) (w 0xebc003401f875a 0x961b480068047 0x3e2003c3c7000d 0x5400e4027818a)) (q (w 0xae0738040803b 0x1e2003c015000d 0x5c086402f8002 0x15400c400f801e) (w 0x361308295001a 0x1e00f8025000d 0x1e200bc02908f1 0xc00b8001001e)))) (q (q (w 0x22c0168026801f 0x11c011807b0056 0x98401b8063000e 0x5a003c015003a) (w 0x603c80010006 0x84003c00709fd 0x560018001001e 0xc4130800d0731)) (q (w 0x6c0028039006a 0x40018015000e 0x160058001801e 0x2003c0130001) (w 0x1c00440018022 0x6000800509fe 0xc000802f002d 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2478410 : (runProg 5 (evenMask 217) (s2478410,get4 s2478410 0) p2478410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h48 h58 h60 h64 h90 h91 h100 h107 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u32 Z3271 32) 60) 64)
  have u62 := (R u64 (R u60 (R u32 Z3277 32) 60) 64)
  have u56 := (R u64 (R u60 (R u32 Z3282 32) 60) 64)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478410 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 (R u65 Z1704 65) 101),Z3501,(R (R u1 Z18 1) u5 5)⟩,⟨(R u90 Z469 90),(R Z2168 u122 122),Z3967,(R u90 Z469 90)⟩,⟨(R u1 Z825 1),Z2541,(R (R Z4164 u56 56) u63 63),(R u1 Z825 1)⟩,⟨(R u71 Z1169 71),(R Z2911 u128 128),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R u65 Z71 65),(R u100 Z1851 100),Z3715,(R u65 Z71 65)⟩,⟨(R u107 (R u91 Z538 91) 107),(R u100 Z2264 100),Z4007,(R u107 (R u91 Z538 91) 107)⟩,⟨(R u90 Z904 90),Z2647,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u90 Z1326 90),(R u57 Z3123 57),(R u90 Z1326 90),(R u90 Z1326 90)⟩⟩,⟨⟨Z261,(R u101 Z1940 101),Z3864,Z261⟩,⟨(R Z649 u69 69),Z2367,(R Z4096 u56 56),(R Z649 u69 69)⟩,⟨(R Z996 u28 28),(R u101 Z2738 101),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u90 Z1434 90),(R (R Z3207 u122 122) u128 128),(R u90 Z1434 90),(R u90 Z1434 90)⟩⟩,⟨⟨(R u7 Z335 7),(R u121 (R u107 Z2093 107) 121),(R Z3932 u56 56),(R u7 Z335 7)⟩,⟨(R u71 Z742 71),Z2483,Z4135,(R u71 Z742 71)⟩,⟨(R Z1075 u69 69),Z2799,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1553,Z3341,Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u100 Z1750 100),Z3589,(R u65 Z23 65)⟩,⟨(R u90 Z480 90),(R (R u107 Z2220 107) u123 123),(R Z3976 u56 56),(R u90 Z480 90)⟩,⟨(R u65 Z849 65),Z2573,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1182,(R u57 Z2924 57),Z1182,Z1182⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u37 (R Z1888 u5 5) 37),Z3780,(R u71 (R u65 Z115 65) 71)⟩,⟨Z573,Z2299,(R Z4013 u56 56),Z573⟩,⟨(R u90 Z910 90),(R u60 Z2662 60),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),(R u121 Z3137 121),(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩⟩,⟨⟨Z288,(R u101 (R u71 Z2000 71) 101),Z3881,Z288⟩,⟨Z675,Z2371,(R Z4102 u63 63),Z675⟩,⟨Z1020,Z2772,Z1020,Z1020⟩,⟨(R Z1495 u89 89),(R (R Z3259 u123 123) u128 128),(R Z1495 u89 89),(R Z1495 u89 89)⟩⟩,⟨⟨(R u71 Z369 71),(R u121 (R u107 Z2106 107) 121),(R Z3938 u63 63),(R u71 Z369 71)⟩,⟨(R u71 Z751 71),(R Z2487 u128 128),(R Z4147 u48 48),(R u71 Z751 71)⟩,⟨Z1098,Z2834,Z1098,Z1098⟩,⟨(R u91 Z1591 91),Z3384,(R u91 Z1591 91),(R u91 Z1591 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1755,Z3619,(R u65 Z32 65)⟩,⟨(R u90 Z486 90),(R u60 Z2239 60),Z3986,(R u90 Z486 90)⟩,⟨Z871,Z2594,Z871,Z871⟩,⟨Z1212,(R (R u57 Z2929 57) u58 58),Z1212,Z1212⟩⟩,⟨⟨Z141,Z1905,Z3833,Z141⟩,⟨Z597,Z2329,Z4055,Z597⟩,⟨Z944,(R u100 Z2685 100),Z944,Z944⟩,⟨(R u91 Z1384 91),(R u121 Z3144 121),(R u91 Z1384 91),(R u91 Z1384 91)⟩⟩,⟨⟨(R u71 Z319 71),Z2052,Z3902,(R u71 Z319 71)⟩,⟨Z699,Z2377,Z4121,Z699⟩,⟨Z1038,Z2784,Z1038,Z1038⟩,⟨(R u32 Z1502 32),Z3319,(R u32 Z1502 32),(R u32 Z1502 32)⟩⟩,⟨⟨(R u65 Z424 65),(R Z2138 u58 58),Z3949,(R u65 Z424 65)⟩,⟨Z788,(R u57 Z2497 57),(R (R Z4152 u48 48) u63 63),Z788⟩,⟨Z1128,Z2855,Z1128,Z1128⟩,⟨(R u91 Z1598 91),Z3427,(R u91 Z1598 91),(R u91 Z1598 91)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1787 u36 36) u43 43),Z3665,(R u65 Z65 65)⟩,⟨(R u107 Z523 107),(R u107 (R u100 Z2254 100) 107),(R Z3997 u62 62),(R u107 Z523 107)⟩,⟨Z894,Z2632,Z894,Z894⟩,⟨Z1227,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z1227,Z1227⟩⟩,⟨⟨Z184,(R u101 Z1934 101),Z3860,Z184⟩,⟨Z628,Z2359,Z4083,Z628⟩,⟨(R u91 Z958 91),Z2700,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z3194,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u71 Z328 71),(R u100 Z2056 100),Z3920,(R u71 Z328 71)⟩,⟨Z704,Z2418,(R Z4129 u62 62),Z704⟩,⟨Z1060,Z2793,Z1060,Z1060⟩,⟨Z1534,Z3331,Z1534,Z1534⟩⟩,⟨⟨Z444,(R Z2164 u122 122),(R Z3958 u62 62),Z444⟩,⟨(R Z805 u96 96),(R u121 Z2525 121),(R Z4158 u56 56),(R Z805 u96 96)⟩,⟨(R u7 Z1146 7),(R Z2906 u128 128),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3437,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1712,Z3510,(R u65 Z19 65)⟩,⟨(R u90 Z472 90),(R Z2169 u122 122),Z3970,(R u90 Z472 90)⟩,⟨(R u65 Z840 65),(R Z2562 u58 58),(R (R Z4167 u62 62) u63 63),(R u65 Z840 65)⟩,⟨(R u71 Z1171 71),(R u57 Z2920 57),(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u100 Z1865 100),Z3733,(R u7 (R u1 Z89 1) 7)⟩,⟨Z546,(R u100 Z2267 100),Z4008,Z546⟩,⟨(R u90 Z905 90),(R u60 Z2649 60),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u90 Z1328 90),(R u57 Z3124 57),(R u90 Z1328 90),(R u90 Z1328 90)⟩⟩,⟨⟨Z267,Z1957,Z3866,Z267⟩,⟨(R Z651 u69 69),Z2368,(R Z4099 u62 62),(R Z651 u69 69)⟩,⟨Z997,(R u101 Z2742 101),Z997,Z997⟩,⟨Z1447,(R (R Z3210 u122 122) u128 128),Z1447,Z1447⟩⟩,⟨⟨(R u7 Z340 7),(R u121 Z2096 121),(R Z3935 u62 62),(R u7 Z340 7)⟩,⟨(R u71 Z745 71),(R Z2484 u128 128),(R Z4136 u56 56),(R u71 Z745 71)⟩,⟨Z1076,Z2802,Z1076,Z1076⟩,⟨(R u32 Z1555 32),Z3351,(R u32 Z1555 32),(R u32 Z1555 32)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u100 Z1751 100),Z3614,(R u65 Z25 65)⟩,⟨(R u90 Z482 90),(R (R u107 Z2221 107) u123 123),(R Z3978 u62 62),(R u90 Z482 90)⟩,⟨(R u65 Z853 65),(R Z2588 u122 122),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u32 Z1184 32),(R u57 Z2926 57),(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u101 Z1891 101),Z3783,(R u71 (R u65 Z125 65) 71)⟩,⟨Z593,(R u101 Z2304 101),(R Z4015 u62 62),Z593⟩,⟨Z913,Z2674,Z913,Z913⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),(R u121 Z3138 121),(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩⟩,⟨⟨Z293,(R u100 Z2048 100),Z3896,Z293⟩,⟨Z676,Z2372,Z4114,Z676⟩,⟨Z1021,Z2780,Z1021,Z1021⟩,⟨(R Z1496 u89 89),(R (R Z3260 u123 123) u128 128),(R Z1496 u89 89),(R Z1496 u89 89)⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z2109 121),Z3939,(R u71 Z370 71)⟩,⟨Z758,Z2488,(R Z4148 u48 48),Z758⟩,⟨Z1102,Z2837,Z1102,Z1102⟩,⟨(R u91 Z1592 91),Z3385,(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1756,Z3620,(R u65 Z33 65)⟩,⟨Z493,(R u107 Z2250 107),Z3989,Z493⟩,⟨Z877,Z2616,Z877,Z877⟩,⟨Z1215,(R u121 Z2939 121),Z1215,Z1215⟩⟩,⟨⟨Z155,(R u37 Z1912 37),Z3854,Z155⟩,⟨Z602,Z2336,(R Z4058 u48 48),Z602⟩,⟨(R u91 Z945 91),Z2686,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),(R u121 Z3149 121),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u71 Z320 71),Z2053,Z3908,(R u71 Z320 71)⟩,⟨Z701,(R u107 Z2409 107),(R Z4124 u56 56),Z701⟩,⟨Z1051,Z2788,Z1051,Z1051⟩,⟨(R u32 Z1503 32),Z3320,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨(R Z436 u89 89),(R Z2140 u58 58),(R Z3953 u48 48),(R Z436 u89 89)⟩,⟨Z791,(R u121 Z2516 121),(R Z4154 u56 56),Z791⟩,⟨(R u7 Z1132 7),Z2858,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1603 u96 96),Z3432,(R Z1603 u96 96),(R Z1603 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u107 (R u100 Z1799 100) 107),Z3707,(R u65 Z66 65)⟩,⟨(R u91 Z525 91),(R u107 Z2256 107),(R Z3998 u63 63),(R u91 Z525 91)⟩,⟨(R u90 Z895 90),(R Z2641 u123 123),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R Z1229 u96 96),(R u60 (R u57 Z3001 57) 60),(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨(R u100 Z185 100),(R u101 Z1936 101),Z3861,(R u100 Z185 100)⟩,⟨Z631,Z2361,Z4086,Z631⟩,⟨Z966,(R u101 Z2729 101),Z966,Z966⟩,⟨(R u91 (R u90 Z1422 90) 91),Z3204,(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩⟩,⟨⟨(R u71 Z330 71),Z2057,Z3922,(R u71 Z330 71)⟩,⟨(R u7 Z716 7),(R u107 Z2420 107),(R Z4130 u63 63),(R u7 Z716 7)⟩,⟨Z1067,Z2794,Z1067,Z1067⟩,⟨(R u90 Z1543 90),Z3333,(R u90 Z1543 90),(R u90 Z1543 90)⟩⟩,⟨⟨Z447,Z2165,(R Z3959 u63 63),Z447⟩,⟨(R Z807 u96 96),(R u121 Z2529 121),(R Z4160 u62 62),(R Z807 u96 96)⟩,⟨(R u71 Z1163 71),(R Z2907 u128 128),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3439,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1732,Z3512,(R u65 Z21 65)⟩,⟨(R u90 Z476 90),(R (R u107 Z2217 107) u123 123),Z3971,(R u90 Z476 90)⟩,⟨(R u65 Z843 65),(R Z2563 u58 58),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z1172 71),(R u57 Z2921 57),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u100 Z1869 100),Z3763,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z569 u28 28),Z2276,(R Z4010 u48 48),(R Z569 u28 28)⟩,⟨Z906,Z2651,Z906,Z906⟩,⟨(R u90 Z1331 90),(R u121 Z3132 121),(R u90 Z1331 90),(R u90 Z1331 90)⟩⟩,⟨⟨(R Z270 u5 5),(R u37 (R u7 Z1971 7) 37),Z3868,(R Z270 u5 5)⟩,⟨Z652,Z2369,(R Z4100 u62 62),Z652⟩,⟨Z1000,Z2753,Z1000,Z1000⟩,⟨Z1469,Z3251,Z1469,Z1469⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z2100 121),(R Z3936 u62 62),(R u71 Z365 71)⟩,⟨(R u71 Z748 71),(R Z2485 u128 128),(R Z4138 u62 62),(R u71 Z748 71)⟩,⟨Z1086,Z2806,Z1086,Z1086⟩,⟨(R u32 Z1556 32),Z3375,(R u32 Z1556 32),(R u32 Z1556 32)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u100 Z1752 100),Z3615,(R u65 Z26 65)⟩,⟨(R u90 Z483 90),(R (R u107 Z2222 107) u123 123),(R Z3979 u63 63),(R u90 Z483 90)⟩,⟨(R Z859 u89 89),(R Z2589 u122 122),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u32 Z1193 32),(R u57 Z2927 57),(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u101 Z1901 101),Z3784,(R u71 (R u65 Z126 65) 71)⟩,⟨Z595,(R u101 Z2310 101),(R Z4016 u63 63),Z595⟩,⟨Z917,(R u100 Z2679 100),Z917,Z917⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R u121 Z3142 121),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩⟩,⟨⟨(R Z294 u69 69),(R u100 Z2049 100),Z3898,(R Z294 u69 69)⟩,⟨Z678,Z2374,Z4115,Z678⟩,⟨Z1022,Z2781,Z1022,Z1022⟩,⟨(R Z1498 u89 89),(R (R Z3262 u123 123) u128 128),(R Z1498 u89 89),(R Z1498 u89 89)⟩⟩,⟨⟨Z386,Z2117,Z3941,Z386⟩,⟨Z759,(R u57 Z2490 57),(R (R Z4149 u48 48) u56 56),Z759⟩,⟨Z1126,Z2841,Z1126,Z1126⟩,⟨Z1594,Z3386,Z1594,Z1594⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1758,Z3645,(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z519 u27 27) u43 43),(R u107 (R u100 Z2251 100) 107),(R Z3992 u48 48),(R (R Z519 u27 27) u43 43)⟩,⟨Z883,Z2620,Z883,Z883⟩,⟨Z1221,(R u121 Z2940 121),Z1221,Z1221⟩⟩,⟨⟨Z158,(R u101 Z1932 101),Z3858,Z158⟩,⟨Z605,Z2356,(R Z4063 u62 62),Z605⟩,⟨(R u91 Z948 91),(R u100 Z2689 100),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u121 Z3150 121),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u71 Z321 71),(R u100 Z2054 100),Z3914,(R u71 Z321 71)⟩,⟨Z702,Z2411,(R Z4125 u56 56),Z702⟩,⟨Z1054,Z2790,Z1054,Z1054⟩,⟨(R u32 Z1514 32),Z3321,(R u32 Z1514 32),(R u32 Z1514 32)⟩⟩,⟨⟨Z440,(R Z2141 u58 58),Z3955,Z440⟩,⟨Z799,(R u121 Z2519 121),(R Z4156 u62 62),Z799⟩,⟨(R u7 Z1135 7),Z2886,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u64 (R u32 Z1610 32) 64),Z3433,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u100 Z1845 100),Z3708,(R u65 Z69 65)⟩,⟨(R u107 (R u91 Z529 91) 107),(R u107 (R u100 Z2258 100) 107),Z4001,(R u107 (R u91 Z529 91) 107)⟩,⟨(R u90 Z899 90),(R Z2642 u123 123),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u57 Z1253 57),(R u60 (R (R Z3076 u28 28) u58 58) 60),(R u57 Z1253 57),(R u57 Z1253 57)⟩⟩,⟨⟨(R u100 Z186 100),(R u101 Z1937 101),Z3862,(R u100 Z186 100)⟩,⟨Z635,Z2365,(R Z4090 u48 48),Z635⟩,⟨Z970,(R u101 Z2732 101),Z970,Z970⟩,⟨(R u91 (R u90 Z1423 90) 91),(R (R Z3205 u122 122) u128 128),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z2070 57),(R Z3926 u48 48),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z739 71),(R u107 Z2427 107),(R Z4131 u63 63),(R u71 Z739 71)⟩,⟨(R Z1072 u69 69),Z2795,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u90 Z1544 90),Z3335,(R u90 Z1544 90),(R u90 Z1544 90)⟩⟩,⟨⟨Z453,(R Z2166 u122 122),Z3961,Z453⟩,⟨(R Z809 u96 96),(R u121 Z2532 121),(R Z4161 u63 63),(R Z809 u96 96)⟩,⟨(R u71 Z1165 71),(R Z2909 u128 128),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3452,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u100 Z1749 100),Z3534,(R u65 Z22 65)⟩,⟨(R u90 Z478 90),(R (R u107 Z2219 107) u123 123),(R Z3973 u48 48),(R u90 Z478 90)⟩,⟨(R u65 Z847 65),(R Z2565 u58 58),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z1175 71),(R u57 Z2923 57),(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u100 Z1870 100),Z3776,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z572 u28 28),(R u37 Z2278 37),Z4011,(R Z572 u28 28)⟩,⟨(R u90 Z907 90),(R u60 Z2656 60),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u90 (R Z1335 u89 89) 90),(R u121 Z3136 121),(R u90 (R Z1335 u89 89) 90),(R u90 (R Z1335 u89 89) 90)⟩⟩,⟨⟨Z287,(R u101 (R u71 Z1999 71) 101),Z3875,Z287⟩,⟨Z673,Z2370,(R Z4101 u63 63),Z673⟩,⟨Z1018,Z2760,Z1018,Z1018⟩,⟨Z1472,(R (R Z3258 u123 123) u128 128),Z1472,Z1472⟩⟩,⟨⟨(R u71 Z368 71),(R u121 (R u107 Z2102 107) 121),(R Z3937 u63 63),(R u71 Z368 71)⟩,⟨(R u71 Z749 71),(R Z2486 u128 128),(R Z4139 u63 63),(R u71 Z749 71)⟩,⟨Z1088,Z2833,Z1088,Z1088⟩,⟨(R u91 Z1590 91),Z3382,(R u91 Z1590 91),(R u91 Z1590 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u100 Z1753 100),Z3616,(R u65 Z31 65)⟩,⟨(R u90 Z485 90),Z2223,Z3980,(R u90 Z485 90)⟩,⟨Z864,(R Z2593 u122 122),Z864,Z864⟩,⟨Z1194,(R u57 Z2928 57),Z1194,Z1194⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u101 (R Z1904 u69 69) 101),Z3823,(R u71 (R u65 Z127 65) 71)⟩,⟨Z596,Z2325,Z4052,Z596⟩,⟨(R Z943 u27 27),Z2680,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u121 Z3143 121),(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2051,Z3900,(R u7 (R Z317 u5 5) 7)⟩,⟨Z685,Z2375,(R Z4118 u48 48),Z685⟩,⟨Z1032,Z2783,Z1032,Z1032⟩,⟨Z1500,(R Z3263 u123 123),Z1500,Z1500⟩⟩,⟨⟨(R u1 Z398 1),Z2122,Z3947,(R u1 Z398 1)⟩,⟨(R u32 Z770 32),(R u57 Z2493 57),(R (R Z4151 u48 48) u62 62),(R u32 Z770 32)⟩,⟨Z1127,Z2843,Z1127,Z1127⟩,⟨(R u91 Z1597 91),Z3425,(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1763,Z3663,(R u1 Z36 1)⟩,⟨(R u91 Z522 91),(R u107 Z2253 107),(R Z3995 u56 56),(R u91 Z522 91)⟩,⟨(R u90 Z892 90),Z2627,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1224,(R u121 Z2942 121),Z1224,Z1224⟩⟩,⟨⟨(R Z164 u36 36),(R u101 Z1933 101),Z3859,(R Z164 u36 36)⟩,⟨Z609,Z2358,(R Z4064 u63 63),Z609⟩,⟨(R u91 Z952 91),(R u100 Z2692 100),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),Z3193,(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩⟩,⟨⟨(R u71 Z327 71),(R u100 Z2055 100),Z3919,(R u71 Z327 71)⟩,⟨Z703,(R u107 Z2414 107),(R Z4128 u62 62),Z703⟩,⟨Z1058,Z2791,Z1058,Z1058⟩,⟨(R u90 Z1533 90),Z3322,(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩,⟨⟨Z441,(R Z2143 u58 58),(R Z3956 u56 56),Z441⟩,⟨Z802,(R u121 Z2523 121),(R Z4157 u63 63),Z802⟩,⟨(R u7 Z1139 7),Z2888,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u32 (R Z1627 u28 28) 32),Z3434,(R u32 (R Z1627 u28 28) 32),(R u32 (R Z1627 u28 28) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u100 Z1847 100),Z3712,(R u65 Z70 65)⟩,⟨(R u107 (R u91 Z535 91) 107),(R u100 Z2260 100),Z4004,(R u107 (R u91 Z535 91) 107)⟩,⟨(R u90 Z901 90),(R Z2644 u123 123),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u90 Z1325 90),Z3105,(R u90 Z1325 90),(R u90 Z1325 90)⟩⟩,⟨⟨(R u100 Z187 100),(R u101 Z1939 101),Z3863,(R u100 Z187 100)⟩,⟨(R Z646 u69 69),Z2366,Z4092,(R Z646 u69 69)⟩,⟨(R Z992 u28 28),(R u101 Z2736 101),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u91 Z1428 91),(R (R Z3206 u122 122) u128 128),(R u91 Z1428 91),(R u91 Z1428 91)⟩⟩,⟨⟨Z334,(R u57 Z2074 57),Z3928,Z334⟩,⟨(R u71 Z740 71),(R Z2482 u128 128),(R Z4133 u48 48),(R u71 Z740 71)⟩,⟨(R Z1073 u69 69),Z2796,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u90 Z1545 90),Z3339,(R u90 Z1545 90),(R u90 Z1545 90)⟩⟩,⟨⟨Z458,(R Z2167 u122 122),Z3964,Z458⟩,⟨(R Z810 u96 96),Z2537,(R (R Z4163 u56 56) u62 62),(R Z810 u96 96)⟩,⟨(R u71 Z1167 71),(R Z2910 u128 128),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3458,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2478410 ok2478410)
