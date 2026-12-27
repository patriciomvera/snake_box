import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s1862618 : Store4 := (node (node (node (node (node (lf 286739) (lf 12819226791) (lf 13208364209916567371846) (lf 286739)) (node (lf 1220629) (lf 1423171021246398492) (lf 1007667) (lf 1220629)) (node (lf 85837127663781805736280084) (lf 13691822212) (lf 3522857) (lf 85837127663781805736280084)) (node (lf 25841275035683) (lf 118761685827734) (lf 3342703) (lf 25841275035683))) (node (node (lf 13221666949) (lf 11879702697) (lf 15638257865) (lf 13221666949)) (node (lf 47830836387863) (lf 34638576148527) (lf 14093889002893577404510) (lf 47830836387863)) (node (lf 12819112095) (lf 8560226109437932765320) (lf 3522881) (lf 12819112095)) (node (lf 26940786663461) (lf 104576584825608357357961242) (lf 3359103) (lf 26940786663461))) (node (node (lf 900812294115631236) (lf 1396149973036711974) (lf 1639370194860736556) (lf 900812294115631236)) (node (lf 18143619768341) (lf 140200551866551) (lf 3285391) (lf 18143619768341)) (node (lf 10625473221738958618640) (lf 100344827939109294114897932) (lf 3375445) (lf 10625473221738958618640)) (node (lf 8560118005452542083208) (lf 69825364451415) (lf 102265856147496) (lf 8560118005452542083208))) (node (node (lf 2214731785) (lf 105565532897432) (lf 16040911023) (lf 2214731785)) (node (lf 32437539397651) (lf 106115691421873) (lf 3260687) (lf 32437539397651)) (node (lf 11476983971) (lf 745555) (lf 3514795) (lf 11476983971)) (node (lf 59926672416805) (lf 14564335777) (lf 2080894) (lf 59926672416805)))) (node (node (node (lf 1335443) (lf 1450033) (lf 130857454854342) (lf 1335443)) (node (lf 1946361877) (lf 12953559213) (lf 25233981544) (lf 1946361877)) (node (lf 103914386137229) (lf 179227241136199) (lf 3359031) (lf 103914386137229)) (node (lf 56628003282983) (lf 729175) (lf 3424627) (lf 56628003282983))) (node (node (lf 22541666164741) (lf 106114751766673) (lf 128108541313192) (lf 22541666164741)) (node (lf 10256777031044749778962) (lf 69823216672815) (lf 14093884496544365527102) (lf 10256777031044749778962)) (node (lf 14966579355) (lf 1794253) (lf 3375433) (lf 14966579355)) (node (lf 10920940892388331929608) (lf 122060556427418) (lf 85772107743256) (lf 10920940892388331929608))) (node (node (lf 9887797112474236461060) (lf 105015642742935) (lf 1941709) (lf 9887797112474236461060)) (node (lf 10330573011789929414664) (lf 140200551833759) (lf 3482023) (lf 10330573011789929414664)) (node (lf 12953329823) (lf 14832738445) (lf 3539285) (lf 12953329823)) (node (lf 32438747504683) (lf 14967070935) (lf 126455112319016) (lf 32438747504683))) (node (node (lf 5436219409) (lf 94905178124558541550665770) (lf 16040960209) (lf 5436219409)) (node (lf 120407060603027) (lf 869299194305118384) (lf 3277079) (lf 120407060603027)) (node (lf 2751766563) (lf 1531274456747098132) (lf 3457381) (lf 2751766563)) (node (lf 90673421238059478307602444) (lf 122060287901856) (lf 90673421238059478307602444) (lf 90673421238059478307602444)))) (node (node (node (lf 2483200005) (lf 35737416605737) (lf 860263) (lf 2483200005)) (node (lf 86321931657349) (lf 1564735) (lf 8523833451) (lf 86321931657349)) (node (lf 1302559) (lf 15436792007) (lf 3440955) (lf 1302559)) (node (lf 100617059377319) (lf 729113) (lf 3424633) (lf 100617059377319))) (node (node (lf 9740205143287027277828) (lf 12953460905) (lf 7449960491) (lf 9740205143287027277828)) (node (lf 100615985504407) (lf 140200686117051) (lf 17114579134) (lf 100615985504407)) (node (lf 1318945) (lf 1679437) (lf 3195211) (lf 1318945)) (node (lf 128104447402149) (lf 1567303803656044572) (lf 1277980) (lf 128104447402149))) (node (node (lf 918828892453707908) (lf 101167352037526) (lf 1957999) (lf 918828892453707908)) (node (lf 119309428007061) (lf 1581121) (lf 3178761) (lf 119309428007061)) (node (lf 12953329821) (lf 184723389906960) (lf 3490135) (lf 12953329821)) (node (lf 102815948431523) (lf 14967038111) (lf 117659287601196) (lf 102815948431523))) (node (node (lf 11879456905) (lf 104466222637226) (lf 15638077617) (lf 11879456905)) (node (lf 837756402579759250) (lf 869298094524989600) (lf 3195163) (lf 837756402579759250)) (node (lf 3020201989) (lf 12617996333166656897094) (lf 3424615) (lf 3020201989)) (node (lf 7449485359) (lf 811043) (lf 7449485359) (lf 7449485359)))) (node (node (node (lf 10000375941) (lf 11215841098488869093392) (lf 7047274537) (lf 10000375941)) (node (lf 85772108734596) (lf 69823350956091) (lf 8255135803) (lf 85772108734596)) (node (lf 2080595991) (lf 99135754527527676485861384) (lf 3244349) (lf 2080595991)) (node (lf 127005875364007) (lf 14564270233) (lf 3539321) (lf 127005875364007))) (node (node (lf 110511187435657) (lf 3691405347) (lf 130857723322538) (lf 110511187435657)) (node (lf 118209782210711) (lf 140200686117039) (lf 3187075) (lf 118209782210711)) (node (lf 18143888220177) (lf 6241755205) (lf 3342667) (lf 18143888220177)) (node (lf 97318121808009) (lf 1810637) (lf 117658213859356) (lf 97318121808009))) (node (node (lf 1433745) (lf 106115288719513) (lf 16040943847) (lf 1433745)) (node (lf 7969822190145161576584) (lf 11806492703664705601568) (lf 3178765) (lf 7969822190145161576584)) (node (lf 12953329809) (lf 14027399313) (lf 3277149) (lf 12953329809)) (node (lf 1053937981860438178) (lf 14967054545) (lf 1572928) (lf 1053937981860438178))) (node (node (lf 7674638256168252833928) (lf 35738222026797) (lf 130857454665904) (lf 7674638256168252833928)) (node (lf 33537319477269) (lf 4899512325) (lf 3359011) (lf 33537319477269)) (node (lf 92370051022980) (lf 122609976533143) (lf 3211631) (lf 92370051022980)) (node (lf 12819243183) (lf 1603340847951921188) (lf 12819243183) (lf 12819243183))))) (node (node (node (node (lf 141839281831940) (lf 16040452263) (lf 13208364209916567371814) (lf 141839281831940)) (node (lf 1677893651) (lf 12953559227) (lf 811091) (lf 1677893651)) (node (lf 85837127663780156267462668) (lf 1630279) (lf 3522861) (lf 85837127663780156267462668)) (node (lf 30239321546787) (lf 122060220711062) (lf 3482023) (lf 30239321546787))) (node (node (lf 13221798021) (lf 12953460911) (lf 15638257833) (lf 13221798021)) (node (lf 47832447000599) (lf 69823216705591) (lf 14093889002893577404478) (lf 47832447000599)) (node (lf 14966595743) (lf 8560262142083443769480) (lf 3547567) (lf 14966595743)) (node (lf 22542605918217) (lf 14967087323) (lf 3383707) (lf 22542605918217))) (node (node (lf 900812294652559497) (lf 1396149973036711958) (lf 1941739) (lf 900812294652559497)) (node (lf 18143619768329) (lf 140200551866543) (lf 3293443) (lf 18143619768329)) (node (lf 10805829789) (lf 14832738501) (lf 3391829) (lf 10805829789)) (node (lf 8560118009301034123400) (lf 69825364451359) (lf 105564391079976) (lf 8560118009301034123400))) (node (node (lf 3288473609) (lf 101717040758936) (lf 17114718383) (lf 3288473609)) (node (lf 50031738724379) (lf 106115691421857) (lf 3293455) (lf 50031738724379)) (node (lf 93469629776035) (lf 679955) (lf 3375461) (lf 93469629776035)) (node (lf 59926672416781) (lf 122060556402896) (lf 117661166649416) (lf 59926672416781)))) (node (node (node (lf 10872832132) (lf 26941189365801) (lf 130857454854310) (lf 10872832132)) (node (lf 1677893637) (lf 12953559197) (lf 25233981528) (lf 1677893637)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 3506487) (lf 8117288054694580748428)) (node (lf 56628540153895) (lf 5973401625) (lf 3252619) (lf 56628540153895))) (node (node (lf 40133852209157) (lf 12953460909) (lf 1925227) (lf 40133852209157)) (node (lf 10256777044239291965458) (lf 106115691405495) (lf 140203773386943) (lf 10256777044239291965458)) (node (lf 12819095703) (lf 1925325) (lf 3457353) (lf 12819095703)) (node (lf 10920940892388331913224) (lf 1810525) (lf 1245208) (lf 10920940892388331913224))) (node (node (lf 112710479126669) (lf 855785096552431766) (lf 1941677) (lf 112710479126669)) (node (lf 10330573015638421438472) (lf 7084410014100092207262) (lf 3490053) (lf 10330573015638421438472)) (node (lf 106113677893785) (lf 15906480269) (lf 3359063) (lf 106113677893785)) (node (lf 32438613270563) (lf 17114587355) (lf 1409068) (lf 32438613270563))) (node (node (lf 9731940489) (lf 94905178124558541550665754) (lf 16040960177) (lf 9731940489)) (node (lf 120409073885339) (lf 869299194305118368) (lf 3375385) (lf 120409073885339)) (node (lf 3020202019) (lf 1531272257321074708) (lf 3506533) (lf 3020202019)) (node (lf 103915460010125) (lf 120960776274080) (lf 103915460010125) (lf 103915460010125)))) (node (node (node (lf 78582687194285503361908741) (lf 26941055115281) (lf 7047274569) (lf 78582687194285503361908741)) (node (lf 85772108734610) (lf 35738356244535) (lf 8523833435) (lf 85772108734610)) (node (lf 2214846487) (lf 1646665) (lf 3522875) (lf 2214846487)) (node (lf 127005338443943) (lf 14564384969) (lf 3449251) (lf 127005338443943))) (node (node (lf 9740205152083120300036) (lf 11879653521) (lf 16040960235) (lf 9740205152083120300036)) (node (lf 118208171548823) (lf 106115691372719) (lf 140203706269886) (lf 118208171548823)) (node (lf 18144022470681) (lf 5436448837) (lf 3244363) (lf 18144022470681)) (node (lf 101716705222823) (lf 1810651) (lf 102265050841116) (lf 101716705222823))) (node (node (lf 385041) (lf 855785096552431766) (lf 69826438291503) (lf 385041)) (node (lf 6789122479188201341064) (lf 70922862469153) (lf 3211529) (lf 6789122479188201341064)) (node (lf 106113677861009) (lf 1712333) (lf 3539287) (lf 106113677861009)) (node (lf 129205167038635) (lf 17114587295) (lf 126455380754476) (lf 129205167038635))) (node (node (lf 11879587985) (lf 104466222637210) (lf 130857723298000) (lf 11879587985)) (node (lf 981871590655615122) (lf 1613893) (lf 3522845) (lf 981871590655615122)) (node (lf 95119098552483) (lf 12617996333166656897046) (lf 3457383) (lf 95119098552483)) (node (lf 7449468971) (lf 7181492323) (lf 7449468971) (lf 7449468971)))) (node (node (node (lf 11074117765) (lf 106114751783085) (lf 860233) (lf 11074117765)) (node (lf 1237015) (lf 69823350956087) (lf 15839494332) (lf 1237015)) (node (lf 6375596055) (lf 119311039013063) (lf 3309885) (lf 6375596055)) (node (lf 819750800968704162) (lf 119311374549144) (lf 3187075) (lf 819750800968704162))) (node (node (lf 110512261177481) (lf 3691405331) (lf 1941613) (lf 110512261177481)) (node (lf 819742003801809042) (lf 140200686117023) (lf 3195139) (lf 819742003801809042)) (node (lf 35736342732825) (lf 7315497029) (lf 3440973) (lf 35736342732825)) (node (lf 6789194545579406164104) (lf 1810589) (lf 126454307012636) (lf 6789194545579406164104))) (node (node (lf 1433759) (lf 101717107875993) (lf 17114718443) (lf 1433759)) (node (lf 7969822190145161560200) (lf 96718788228421268288176160) (lf 3162383) (lf 7969822190145161560200)) (node (lf 2617548835) (lf 14027399313) (lf 3162463) (lf 2617548835)) (node (lf 1417261) (lf 14967054497) (lf 1638472) (lf 1417261))) (node (node (lf 1812127763) (lf 35738222026781) (lf 129757943038128) (lf 1812127763)) (node (lf 51129505521685) (lf 630853) (lf 3457315) (lf 51129505521685)) (node (lf 94569074278532) (lf 122060287959238) (lf 3244399) (lf 94569074278532)) (node (lf 16040468655) (lf 1603338648525766692) (lf 16040468655) (lf 16040468655))))) (node (node (node (node (lf 1204357) (lf 16040583343) (lf 13208337187768711561254) (lf 1204357)) (node (lf 1946329107) (lf 12685107373) (lf 811059) (lf 1946329107)) (node (lf 86322065875085) (lf 56630687899719) (lf 3178801) (lf 86322065875085)) (node (lf 56627600613411) (lf 1777753) (lf 3359091) (lf 56627600613411))) (node (node (lf 7231862348606289805445) (lf 97318390276241) (lf 128108608430249) (lf 7231862348606289805445)) (node (lf 30238650327059) (lf 69823216705583) (lf 14093889002893577273406) (lf 30238650327059)) (node (lf 10671579287) (lf 8560262142083443753096) (lf 3227975) (lf 10671579287)) (node (lf 26940786647049) (lf 14832853147) (lf 3441023) (lf 26940786647049))) (node (node (lf 24740957921293) (lf 1396149973036613654) (lf 15906726061) (lf 24740957921293)) (node (lf 18143619751945) (lf 140200551866527) (lf 3326211) (lf 18143619751945)) (node (lf 106113677910169) (lf 13758931085) (lf 3424597) (lf 106113677910169)) (node (lf 8560118009301034107016) (lf 69825364418591) (lf 109962437656616) (lf 8560118009301034107016))) (node (node (lf 5435957257) (lf 105565532782744) (lf 140203773485231) (lf 5435957257)) (node (lf 10404369013426501148690) (lf 106115557171377) (lf 3326223) (lf 10404369013426501148690)) (node (lf 1351717) (lf 5570600981) (lf 3391845) (lf 1351717)) (node (lf 59926403915789) (lf 122060556402848) (lf 126457259802696) (lf 59926403915789)))) (node (node (node (lf 2483101701) (lf 35737416622125) (lf 130857387475110) (lf 2483101701)) (node (lf 1946329093) (lf 12684992669) (lf 25233784920) (lf 1946329093)) (node (lf 8117414157133615939732) (lf 14362935495) (lf 3522871) (lf 8117414157133615939732)) (node (lf 10847144912193109418018) (lf 729161) (lf 3375481) (lf 10847144912193109418018))) (node (node (lf 22541666230281) (lf 11879686289) (lf 7449976939) (lf 22541666230281)) (node (lf 100615582834835) (lf 106115691405487) (lf 17114710238) (lf 100615582834835)) (node (lf 14966579351) (lf 1925339) (lf 3490121) (lf 14966579351)) (node (lf 97318121824421) (lf 6241869853) (lf 92369446043676) (lf 97318121824421))) (node (node (lf 918828891648401540) (lf 104465954168998) (lf 15906480301) (lf 918828891648401540)) (node (lf 88520954929289) (lf 9371810785588483047582) (lf 3522821) (lf 88520954929289)) (node (lf 10805813401) (lf 1712209) (lf 3408215) (lf 10805813401)) (node (lf 58827831877675) (lf 14967070879) (lf 102266124582956) (lf 58827831877675))) (node (node (lf 11879456909) (lf 94905178124557991190806554) (lf 15906709713) (lf 11879456909)) (node (lf 120409073901723) (lf 869299194305052832) (lf 3490073) (lf 120409073901723)) (node (lf 3020234789) (lf 1531274456746983444) (lf 3539301) (lf 3020234789)) (node (lf 8707709976289488486564) (lf 843875) (lf 8707709976289488486564) (lf 8707709976289488486564)))) (node (node (node (lf 9463472261) (lf 35737416605713) (lf 7047274537) (lf 9463472261)) (node (lf 83572884127876) (lf 35738356244527) (lf 8523833403) (lf 83572884127876)) (node (lf 4228128799) (lf 99135754527527676485877828) (lf 3178813) (lf 4228128799)) (node (lf 127005875314855) (lf 14564384921) (lf 3473785) (lf 127005875314855))) (node (node (lf 92918464454789) (lf 12953460881) (lf 15906726059) (lf 92918464454789)) (node (lf 118209782161559) (lf 106115691372703) (lf 8658083905) (lf 118209782161559)) (node (lf 35736342749213) (lf 6241787981) (lf 3260747) (lf 35736342749213)) (node (lf 97318121824393) (lf 14832853149) (lf 105563585773596) (lf 97318121824393))) (node (node (lf 148437157003280) (lf 104465886920854) (lf 1648378493627318318) (lf 148437157003280)) (node (lf 7969714099905612644488) (lf 11806208975238779502624) (lf 3227913) (lf 7969714099905612644488)) (node (lf 10805780625) (lf 14027432081) (lf 3359067) (lf 10805780625)) (node (lf 102816082649251) (lf 1144036915530088606) (lf 1490998) (lf 102816082649251))) (node (node (lf 14027071633) (lf 103366643761306) (lf 130857723297968) (lf 14027071633)) (node (lf 981886983952621714) (lf 5167980613) (lf 3178785) (lf 981886983952621714)) (node (lf 95119098552453) (lf 12617969311018801217558) (lf 3539303) (lf 95119098552453)) (node (lf 7449468967) (lf 6913024035) (lf 7449468967) (lf 7449468967)))) (node (node (node (lf 13221601413) (lf 11879702701) (lf 860201) (lf 13221601413)) (node (lf 47830433718291) (lf 69823350956079) (lf 2089087) (lf 47830433718291)) (node (lf 10805829787) (lf 128107668906183) (lf 3350935) (lf 10805829787)) (node (lf 1035923583082487970) (lf 1794139) (lf 3219847) (lf 1035923583082487970))) (node (node (lf 110512261243017) (lf 3959840803) (lf 7315742765) (lf 110512261243017)) (node (lf 963857191877664914) (lf 105015911309487) (lf 3227907) (lf 963857191877664914)) (node (lf 35736342732817) (lf 5167947789) (lf 3178833) (lf 35736342732817)) (node (lf 8560118009301034123428) (lf 14832738461) (lf 139648446742556) (lf 8560118009301034123428))) (node (node (lf 11678236816) (lf 106115288604825) (lf 16040943791) (lf 11678236816)) (node (lf 1269787) (lf 11806492703664705503264) (lf 3211535) (lf 1269787)) (node (lf 87650737709102135901454371) (lf 1712273) (lf 3277151) (lf 87650737709102135901454371)) (node (lf 59926403964965) (lf 14832836817) (lf 1753174) (lf 59926403964965))) (node (node (lf 10403094675) (lf 33539064438813) (lf 1007715) (lf 10403094675)) (node (lf 51131384602653) (lf 565253) (lf 3227943) (lf 51131384602653)) (node (lf 94569275629700) (lf 999917878962077846) (lf 3285391) (lf 94569275629700)) (node (lf 11745452199) (lf 1603340847951675428) (lf 11745452199) (lf 11745452199))))) (node (node (node (node (lf 1335429) (lf 8781505959783715651750) (lf 131407143297191) (lf 1335429)) (node (lf 15944596496389) (lf 12685107357) (lf 1666398938913718322) (lf 15944596496389)) (node (lf 121506572230805) (lf 179227241021511) (lf 3260721) (lf 121506572230805)) (node (lf 30239724216359) (lf 5973401673) (lf 3391859) (lf 30239724216359))) (node (node (lf 40133315338245) (lf 11879686313) (lf 15638012073) (lf 40133315338245)) (node (lf 47832446984211) (lf 69823216705567) (lf 14093889002892771967038) (lf 47832446984211)) (node (lf 12819095707) (lf 181426532859980) (lf 3342663) (lf 12819095707)) (node (lf 10920940892388331929636) (lf 14967070875) (lf 3211649) (lf 10920940892388331929636))) (node (node (lf 24740957888517) (lf 105015777091735) (lf 15906726061) (lf 24740957888517)) (node (lf 10330573015638421454868) (lf 140200551833775) (lf 3350935) (lf 10330573015638421454868)) (node (lf 10805829785) (lf 15906611405) (lf 3473749) (lf 10805829785)) (node (lf 1400875) (lf 1576312102422495262) (lf 117659019165736) (lf 1400875))) (node (node (lf 3288604689) (lf 1531963) (lf 1144045712696983726) (lf 3288604689)) (node (lf 120407194837147) (lf 106115557171361) (lf 3211543) (lf 120407194837147)) (node (lf 24741763391523) (lf 1531274456747098180) (lf 3424613) (lf 24741763391523)) (node (lf 90673421238059478307651620) (lf 122060556337312) (lf 90673421238059478307651620) (lf 90673421238059478307651620)))) (node (node (node (lf 4630585349) (lf 35737416622121) (lf 1908841) (lf 4630585349)) (node (lf 86321931657363) (lf 864795044787617948) (lf 206716776808536) (lf 86321931657363)) (node (lf 8117414157133615939724) (lf 15436677319) (lf 3359035) (lf 8117414157133615939724)) (node (lf 100616656707747) (lf 5973286937) (lf 3408249) (lf 100616656707747))) (node (node (lf 9740061028098951421956) (lf 106114751733905) (lf 7449960547) (lf 9740061028098951421956)) (node (lf 118207768879251) (lf 106115691405471) (lf 17114710206) (lf 118207768879251)) (node (lf 14966841503) (lf 15705260236) (lf 3162443) (lf 14966841503)) (node (lf 92919941079177) (lf 6241755165) (lf 94568469331996) (lf 92919941079177))) (node (node (lf 918828892453732493) (lf 104465954168982) (lf 15906480301) (lf 918828892453732493)) (node (lf 119307817394327) (lf 9371806279240076607646) (lf 3547567) (lf 119307817394327)) (node (lf 10805813393) (lf 44535388905489) (lf 3473751) (lf 10805813393)) (node (lf 102816082665643) (lf 17114587351) (lf 109962706092076) (lf 102816082665643))) (node (node (lf 14026940557) (lf 105016045559979) (lf 15906513073) (lf 14026940557)) (node (lf 120409073868947) (lf 869299194036617376) (lf 3522841) (lf 120409073868947)) (node (lf 2751766533) (lf 52232641372183) (lf 3359079) (lf 2751766533)) (node (lf 3288719399) (lf 876643) (lf 3288719399) (lf 3288719399)))) (node (node (node (lf 10000343173) (lf 35737416572945) (lf 7047274569) (lf 10000343173)) (node (lf 85771907383428) (lf 35738356244511) (lf 8255266875) (lf 85771907383428)) (node (lf 6375612447) (lf 99135754527523827993837576) (lf 3195197) (lf 6375612447)) (node (lf 127005875298467) (lf 119311441666201) (lf 3506553) (lf 127005875298467))) (node (node (lf 92919001391241) (lf 3959873587) (lf 16040943787) (lf 92919001391241)) (node (lf 118209782145171) (lf 140200686117047) (lf 211114890608704) (lf 118209782145171)) (node (lf 35736342749209) (lf 7315529805) (lf 3293515) (lf 35736342749209)) (node (lf 128105521160359) (lf 14832853149) (lf 109961632350236) (lf 128105521160359))) (node (node (lf 1302673) (lf 106115288719529) (lf 1648386740300103726) (lf 1302673)) (node (lf 7969822190145161576596) (lf 11806492703664705601584) (lf 3326217) (lf 7969822190145161576596)) (node (lf 12953329817) (lf 1712329) (lf 3178845) (lf 12953329817)) (node (lf 837765199746654370) (lf 14967087321) (lf 1523770) (lf 837765199746654370))) (node (node (lf 14027202705) (lf 1548349) (lf 130857723101360) (lf 14027202705)) (node (lf 1286173) (lf 598085) (lf 3277089) (lf 1286173)) (node (lf 94569275629730) (lf 122610110881943) (lf 3309933) (lf 94569275629730)) (node (lf 11879702695) (lf 1603340847951921220) (lf 11879702695) (lf 11879702695)))) (node (node (node (lf 11074183301) (lf 106114751783081) (lf 7047028777) (lf 11074183301)) (node (lf 30238650343447) (lf 69823350956063) (lf 69826438225983) (lf 30238650343447)) (node (lf 10805829783) (lf 7969930299079227113608) (lf 3440961) (lf 10805829783)) (node (lf 1384489) (lf 6376104027) (lf 3416479) (lf 1384489))) (node (node (lf 900803498022609028) (lf 3959840787) (lf 7315497005) (lf 900803498022609028)) (node (lf 1253401) (lf 105015911309471) (lf 3252619) (lf 1253401)) (node (lf 35736342700049) (lf 7315628109) (lf 3342673) (lf 35736342700049)) (node (lf 8560081976655523119240) (lf 1826911) (lf 1376296) (lf 8560081976655523119240))) (node (node (lf 1187857) (lf 105565532897448) (lf 17114718439) (lf 1187857)) (node (lf 32437673631771) (lf 11806492703664571285536) (lf 3244303) (lf 32437673631771)) (node (lf 11208532131) (lf 712787) (lf 3318163) (lf 11208532131)) (node (lf 26941055082509) (lf 14832771233) (lf 1884262) (lf 26941055082509))) (node (node (lf 10403111059) (lf 35738221912093) (lf 1007699) (lf 10403111059)) (node (lf 85835946946058649289785356) (lf 13691846853) (lf 3457321) (lf 85835946946058649289785356)) (node (lf 1368103) (lf 122060287959190) (lf 3309935) (lf 1368103)) (node (lf 12819226795) (lf 1892455) (lf 12819226795) (lf 12819226795))))))
set_option maxRecDepth 524288 in
private def p1862618 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x11ea2aac679065d154601c835b00f114ee28e8272806b00d403c453787e215f228ec0ef001500561cb8014898b147426244d78a3a135a193c55f064d01562af80548007157c00144fd8b1613f2292c58b0a4914b62ce862e8977167425d45178b3a145a266c59b0999148e2cd855a8027148c00945018a461402281c5230a05121e2c9848689bf167c26f44c38ac2130a295c5610aa113ee2b0852c89b7160c26d44f98b0615ca271c5830a550e862d183a082bb168c0ae44878b12121a26fc587090d0e862aa83a0868314ec1a043278a6e0c9a0aec4f902b9136e27d815c80ab138c02a44cd89b60152265c4df00a9004e26680128987132c00940038986000a262c4c50005183612d860c802b005431e464f8712193a330c38b0d0d197e213865e8c6f104431b42c5846e0b12083c4230cc101f6083807c8d130fb4201468786be028c1b944e189c2015225dc4bb00051a1601a81ba8d071144201468185ee0c5230cc5950bde0ff2289c5230a25143e2d1850e80e701cc30c4585879612c22bec5a30b090876116821d00b914c619384550a6216742bc45078a0e15f427b467f8172093a33ec09701a519ee23184768cf3074c13844f589ea015233bc41b0b8913d626d859b09e919d622884748ce7016402b82ce86fb02cc1e8837c89c315f4270436f86de1012338c42108be11e2337c25d05e118261af83890c12122a1b2c48306ca0fea336c35f06d11836127824d01621832335c19104990d1e23c847b068e10cc1974669852211442514667856a0acc02e4615845e1852164c2c705920172332c3a50b19198e01b807886eb0d7c1ba41d183a2058a330c19308c2102a32fc2330cbb00ec0e1465b83de090232cc09b06e913562c584d48c1318241b3465788be10222b2c2570ac914e629c832687e70fcc1fa85328cab11fc1b4464982fe094227fc2f70c9113be051824284530c14202421b8452086c02e44cf899e13ba26ec4dd00a903d609480f48993132427f45f38be61232329c58d091919460ca824c8c431884247464f86be123430483688c9b09ec09d82d88c930fb41fb464787f6120c1b5460f85ee183a320c0b504b6093a20bc38d082e12322fdc0cd037517de213847a8a6b09e416b44c1864e130429a42a1830e0a8412045bd891e031c2cb84ed8ac213b22ddc1470bf516d605a82508a97062c12043a58b46152a0bec2ab04e505de0bb800702f901f603e83a501e516a60a9822f04ba0bba091c12306f301cc02e41fb86f207ec20d85b687b70f3c256431b896a122a110c0b306fd07ee1bc81fb0726103c110864706361904188422186f216a40fd848b044216f425a85b506ae17b4207841d082216b42dd8227046211e423d846108920cbc1ed84078bf20f9a1edc3cd07b6017401d807900a2007400d8321080e06fa110c379081e107420885ad0b760d5c110845f0bd212bc256812f00b907ee1bc85a9081e0d5c24585f70c9216d425a85bd0c9617b41f183eb07a60f2c0fd832f089211ca325c45b0b71192620782310c7216b40a4841907d616ec2f686418886116423945f7881e11e423d84330c82118422f85bd096a16d42f683e307d6048c2fb464786f219041bc840f0c8d16e622184728b53103c1c28641071216e418583570b520c8a323c459081116a61c8841d0b5200f42d6437b87920dea322c0b100b9190e09882d88c8310442dd463b86161022297c3cf08be12b21bcc489091a14bc2de84b50b6a0de41c885a886f30e342db83570c760e140ab83eb0bda0ee422183890b720f4431c847708f610dc22e842700ba00e403c863d00a20c04144831f03da0de40bc80d50c7f002404b463d8032007406a8379063d18ee1c28391071a16a431d85b68a5f123429783890b7118ee1ab815707d118e611a822300b914be1e78385095a12c4231845b0bda0f941f1812106ba01720fdc07303f6017225cc4b90a5e0c9a311c0b50c4518de1f683f8885f10b421783f68c6b0d7c1b94065862e019418a4633892a09a2318c48109490886231822108f115162c98544858b0a8c12141cf839e0b12317c531064d0b1615e827085870b0c162805c8c370f3c25842ad855a186a316c3bb0c570534314c35707320faa313c2b9057601720afc1c302be0712306c19100b9089e113860c8c4b06540e045698ad21224264c4c90b29188e18583808c4317c416f461f87da10441fd461d856e12ba30dc2af00b915960c885648c3307e4090805c8c2f088402e45658566092a279c4cf09e5141628285648c2b087c02e46138b3e1592308c3890c1f0d7c1b5460d889611ea278c59d09e1182e1b586098a86163a303c3570645159e2c985668c0b04a4079460380aa0c9c26e859d0a6115c62c985708a1b133c28645a18b461682300c5710b2616922c8c5930b2117fe2b7858c824b049403f80ba8bfb062c20145fb82aa01722c2c585090d134602a803309b6166c26844e58a4e131e02a84c709c917e60a485f782b201722fac35d07cd17ce284858c8adf168c2b745098b4614222f8c5910b26147a25fc00300aa12ec2ce84dc897b000c25f84bc8bdf160c2b44521899e14822a1c59f0a8517b61d985eb87720cba299c003064e12f42c585328bd30d7411984788a0b167c2c7414f80aa086426d859b0a09050e0a7814300b9179e21181950385) (ReplayFast.packedGroup 6 0x4ac1bf4527898a149a0cdc30506e105860b0819a8d7b04c402446bb8106137235cc3bb050e126a359c18b04891aa611b86b28c330e3417b8619091915a620885690c6d0ef61de83b7065d0af635482bd00b91ade20e85be8d6b121412044d989b2168a359c2a304810ce604583388d630bdc1c685048d5f110c24d405580aa15fa342c0eb04e502ae27084e9015518761f6861d0b3918c612c824e89eb13d40a046238c62152a0e8c17303a10b3613a812f059911160e9844508b210e2295c0eb07510e8624c83a0872f0e5c3114225870e14aa0aec23d02b905d6112817489ff104c27f463b871218d229dc4210c750cb60ff820508710c961cc8324859b07fc16641d987460f52077c0ef00120014196853b03b209d20bac1750d090c761c1831d06fd19fe333867f00b90af60c882bd04991ab614583bd0935162e209858a8d5702dc1c1422988260fb411442f585ea0be429946a984a204ac12646a788f610cc23c46a5858212ba0ecc1ff03b11a8e15582e88d430ae423184ae886710cc233469f8076071234ec45908191a6e02080d8802f035c00b80d882f30014004817886f30cb421b827500fe03ca08ec11d06f11a6613e826a8a0b0dac24183f687f312141fc848c84a702c412944c9834e132424643f98a0a0fe2312c25b0c491a5e12d80b101b11a560f881ef08051a4e0ca825b049916d60ca825b0b6918ee22c863a8d231164205468f8606138a0a5c14b0cdd1a3622f84ad025e12ba336c419091119162a5818b090a100a310c6370c3b1414246454f82620bba25fc187030612fa295c0a3060a0dd2041c083011612ea27cc3bf0a550d0e1a18300880b124420244e386be0dc2202c4930c05026620983ed0a9a153c30984e309f20fec18b81a30809024e04980050131185e2a1854c8b270dcc2c980c68a5714ac25642018402080c257450b89de142c33045bd8466185a192c357064900a601480870195166e24084a283330964333824d049e066432243ef887a0fba2c4c0a1013a12fa2c3c239047612ea232c465095d14ae22884008a1714ac2854537871619b21f7c3ef0b3914d622e847689bf08f41f884de847f08fc1b184de89fb07d40f881a6897307c429844a187de0fda150c2370541123e22d84ac88d7083c14e82d6873f10840cb840a8673184c2a182fd02de191a14bc2370a950a561f88690809301242df4213805205bc0d541f388fe125c24c83390a71059e0d5815b035103161df84a4809316ac2eb8049083a0e44245858f0c261664290858d018a02240f981670b6107ce0458083092a126c21d84430892112c19785cb073a05b41fe836507f20bec1f78536831b084c0d540c58722122c2cc8521018a09dc0b385b103ce1764144818d0b95031624d843b0896172c062827d031b0e442458599099e082c24a858d0b1e150c1d085a10972184c280850302da191c0f982fb05fa1374346818c841700b409c80ca83e71254152820b094607d40d3418d82da12542d0850f0c6e0fe42c3848509060fbc296853709ba038415281f2818b0e44245858f0a861664267858d0b4212e424a86130a0205b431b83f909060fc41f7839f0942129415182a508aa15ec2c084fd098e063410981a68093012420e808b010602240408391091e16642c785210a02184c2f085b108d609dc145828d0bb2172c14a853504220a5c062446b8936043421d84430892112c19785cb074e05b42568637067b117c2ef4049883a01241c8848f0b1a163c1d2856f0a86184c2f0833d0bb20a2414585cb0b6205b41c786470bb60bec17e835707ce0efc34983cf056e18742ee845108be193c31a809d0bbe0eb404d83f304aa05fc201433d84ee0e442478599099e163c2a185010a4216341d282d10d1e0a54132833d0b620a342e5816d042214d42cd81ab0c420a5c2ee80c30aae18d219ec48f0b32148409d864d0b7a0a44149809b049e175215dc35707cd012620e849b0bc201242ec846b04c6162417882bb0c7101261c8848f0b1e150c3098599099e1404281843b0d1e110c224844b065e172c1ce8279042205b431081ab03d2191c09d8029067a01220b3c28b051a17642ac85ca818b188409f80c509ba06ac0b384ba8d270efc2ea83cf0cc21772348c16907f11a3e016813f01950e7e1cf836907630ce41d8400d834e00340d44559853214d2199c33506660db228dc0030a3514de29c84c5047a14da19cc36906720daa1d8c4c10ab20ec22abc39f099a13842ab855d078e0d7c308836906720ec2346c43d0a590e861b080e3075a0e7c1d0468b826e0a5c16c4295841e0a5416b44b9892a045408b80c6873f0d841cf8368822f125408d84b8822b045408b84a48d0f08f40b483f106ca15f231ec36b05fa12ea10dc289043518be0d083fa89b313f40c6446b856e0bb423584ae89730a9c25241e785321932024c1e903ce01240e684b909b1086e17882eb056a086a20fc17f013609521c7c38f083d168e14e829f0995167e2b683fa8b3b05b41fc459b85ae0a4414c861b0bc1164e1d284ea8b170fb4202441f883e0bdc323458984c60baa1fac2890ae505760e583f502b9161e109804503d1160e224832e84db0a342b941f3892a128c13681f3086201542bf84548ae7112c24d4535842214d22b0c1c9097d139627283088abf0d741f5455b86ba)) (q (ReplayFast.packedGroup 6 0x128c21784a5071a1424054859709f6014c3048453067e0cd41fb831903461ad2029c4b50b3214841e083c5098212e429884f700a60b72043c4b508d60b6408983b6805712d420e84890b321484273858f0c261634284838d05ee03e4107802b090211f4317824080571074244858d0b42163c30985090946129421784550b02131c08d83c3048608e4122400b8b5600c425a849d001600aa011c5b7038a173a005c58f0c26150c2cc85210b1a1684079800b0b7e16c40a683bb0c5a09b42ed85cb08360e3417b802304ee024424d86af0876112419780870a09008e12d84b505ae0b642d181b1022204542ef8495032a179c15e85d6801703cc2df825b0016176c1cc8357084e00f40598227028e0c940af802302f5002e2df859709f6163c30985430b3214842c685a1096a0e3417b80f9041203f416c827b04fe002c26c85cb0bbe0ee41d986d50a7a0cba07ec2f7071a16fc12d84b5026204f409a80fb0bba03dc1ca80b5029e035c0f8808106d6128a07bc135027a0bdc1c6841b0362083413c84e509aa0c5401784cd011a0cca079c58f0c26166429084b5083a03cc2d883bb0c5a09b42ed85cb05ee05b42ac83fd0bae10ec35c40f3833e1664290858d0b4212d407b84bb0b96112c07e81c304ee09ec0fb849b0ae60afc1d9821d065e074c0f6817901e503f62cc8521096a12ec2e5844b0b1a165c27d858f0c26150c2b785db071a0bdc07c80fd0bbe050413b827b03ee126c22281c08283083c17b838d096a139c20e82d9099604d429280fb06120c5418b84cd034a0cdc20a40fb85ee113c07d860881fb067c1ff8429028103e62c785430b32148416b82dd01f203f41b641c386ae0e6425a82d705b20824098862907d20ecc1df84a708a206863618476828308241f6841d09fe1b5421d81a10d0611d2015c4890916104420e841b070a0e2401585c90b8a0e5c2e3402b881e096c0a08357007a02cc0a3802b038506c627f81e10da9050620d84110bca16d42f141018432141c0a040318536175414c85d7052216ac080849f06260a4429f85bf0d6e15cc13f84b50912166429084cb09aa085c28081b102da084417e8031035504061488101093f16c41dd82870d721a14357858282030a44080827704fe09c42e581d303ee070426c4101896a0a4408084890b1a176c17b849f0b7e06c42b9c5cb0da213640fb86790381127e148825b0c8219442ee85df07da127a0d8c4b5091216642908217099613540d844d98b961b442b941b1896a12242c786130b32140414d816d042206c41fd81a707e21362080c411083a106c2f286930b89037606e81008a7b05940f64435886a09d2266c4cd0a7a0d42226c44d08f5149e213822682bf109c2de815e828f051c34b4217842e181a059c399007a149c12d862501660c4229fc39904b600f432086510a7d127e18283a50ade066c24f840089b30a7426c41c58896071215ec037057906c6336858f0c2610641f6816f0b321404290816d042218ec36a81ab027a00c208cc19504a902ae08c807b015503961d680e482eb0e4c1874113822604542408242810f02040ba402b836200aa009c0870025105620d861880570654015401385f2004a1fcc4150c390df620a83f883db0a140f641fd872a0df20b0c1fd02c1181e09e82de8b0f161c121459f82760224063447f8922124c1d8c47f0761166e1c8848a8b170ed4295454186be183c2a08305074a19642c5413f826e04fa227c3870c1d0a361dd86bc83ef0ee4227849a838b0eec146849a83830ecc197402b832206b43534013808e05c401580130b3d06f621385bd038206440de41c1884e16f434f805c8167109c01e8399038207140fb85bd0b7602cc06c458b8ade19242c5405380a605022a5c43b0c6d0b6e1d782fb06cd085613f813d042a0b6a29fc3110a4f109c303419b86be0e1c0cd44e987da10542ce44d786be0e241b4413f827e137205bc0b706fd0dae23f836a87630ec432a444789ae14fa0f6c44703a607b21b7c32f02eb0a1c0ba40a9896a0a6c20c866d0b1a16641b78501015103ce13880f304e908e60d08238890b15041b340f3824e03ca216c4810a950fe60c5868885eb062c35441ef83de07c42cd824082df05bc36b42398912163c309858d0b421204242823904760fe425183fb085a0bd2273c217027a0b7225dc21104fe0b5a183c527060d114e17d8609067e0ff20bac0eb02e90dbe2b785090316106431186b30d6a0dba054c56f0a120a6c0c5854b0c461acc32282390476046c22980a909ce13a436984ba897f090412180a7097d1b5e17e83fa8c4714242d086228dab0bdc30f46d389c2085c00641c38b7a070a368c2850b95058e0e38162899711ac13c82d909960b7a13dc27b0bad1b3e10885cc8c7709fc05645a385b20b5c033820d09e9026617b8098876f0b5c16c821709e907462c683a50c75018603084f482eb0edc08640ad84220b7a005c25b032a09fc13d85cb0bae074412882bd015a05d400544cb842e168a13cc135027a132a048c5d704f2172a047c08f0122002a1dec3bd021900be18b8065005d19c61ad86708d9b054c0a2805c8bcf16f42f3407788e601dc23a460d85921832365c03900b91b2612b824c8d8f0adc25846c588be108423946578842195a361c4430b051b06231805c8817117c20546bf825e) (ReplayFast.packedGroup 6 0x6a40c4858881570f3c29783db096202ac231812b013601741c885df082212342cc84cf0b3e16c40a183bb0be903162ff848c81670d6c2fb4031859200c2055c0ab070502b61c1831d061d02ae0ba837e8153003416c85f10b35029e24b84990761029609082ca81230fcc201843109b5020e041863c810f109c2f4408185760e6c1f2407b88b60cba006c00d00161782029c24f04aa06dc132400d80a601ec2ea838b06be0a4416880bf0b0a12c425783bf001a16c409d80890b26026c018845b065e1124127825504ca06dc0d9855a801b12c41df82d1001a099435b824f091a026c0e8400d877612bc2c2845b001a0cba03dc0530526175c148807981460e2c25883bf0cc2154c267859f093d019e1b0836880c705b40d340538522186c2ee404b86aa08b4226403d889e185c0cd400d86a612bc23184b107a6186c01881430096157c006839a806312c425783d30d8100362de800c80470e9c302400b801612d41c8848b0b1e150c2cc85210b1a1684287803100a6175c14c84950d160b5c16c84a30046019c0f8803d00c21aea029c03100a5018611e81cb0c6500c600584b50722122c2c785430b3214842c685a1010e00c403082d705b2019c09881370b9608342d8803d07760a1c35c80810d5e11241b7406180c200c61338031033e002c25a83910916163c2a1859909e6133c290813b0112167c03c82d905be032c04d829105360a7c14e806301220464052807b09ba02ac27880e509ad029604480ff03c6077c2b485de81230a6c2ea40878062067c0ed802300f3002c25a83910916166426785210276022416c82df01960a7c14e8063029d00f623f8557094900c600584b50722122c2cc8521006200f40ed802300a712d41c8848b0b3214840f385d6807b12d405f803d00a616b42e083bb0532190c0244053896a014c14c855905b20a342d740538b6617341dd86bd015900f625a813b03ce0b7c36785c0806316fc018800b096a0e4424585990a42014c01e82d680a7014c030c291093d014e01885bf096a0e4424585990276002c29082df007b08442e5403183b6008c142800b096a0e44245859909e6148409d808905b20a44225849b07560374139400d807601e2005c277096a0e44245858f0a8616342d0800b04fe022413d85cb089613640fb83ab07660cbc32a81d304e219a421c400b801a002a015c1c50121003625a83910916163c2a1858d0b4209dc25a85b107761ae43578449093e0cbc14880eb0a5609d41df81ff094a050c23f80810779002e04881db0045000e005849d0056000c00680238b6207142e5400d84ee0b440ed85b101220eec35c86af0892127c19780eb059a14aa001c02b001a00c400580030b5612d401e8053091207ec20d862d0045014e25a858d0b3214242d0852105ae0b6403380610226120432d84f4807b00ac00680310016000c2d584b500a600f4244848b03f6103c208841b070a0e240a683bb0c5a17941f283eb0bc60f241e8835d06a601740c98691065d014e25a85ad007a18b433b8488807b12d42c685990a12168429082d90226168a015c0310016000c015827704fe09ec2df85cb09b207dc1d583b3065e00f42ed83570a4d00f625a841b071a0bdc244858f01f2150c309820906ce0db429e836480570034018800b000616ac25a802b00a61224245840f0822106c1c28389010e176c1ab803d044e0c8c2e9830b0ba1021e2e485c5014a171a029c58d0b3214242d0852100a500ae018800b000616ac25a802b010e029c2ed839906ae109c01e83230152147c2c8848b0712177c18585dc81530d5c05440a7896a104424485990a420b5c16c82090262176c1ab8427014d00ae25a80870b8a0e641ab802b081e10442e480a50b8e0e2424585990a4202a616b82d9041204c4053c62907660d1a052c357073214ec18581fd06f60c8c19786cb08921184239402b896a12242c685990b1e1684290861305ae0b6410a820d026204d41f4802b0189021e25a841b071a0bdc24480f90b32163c2cb85210a86184c27d82d901f603da030c067094604540f8810080a712d416b82d9027a04d40f7814e805711f420282fb087e0fda006c00b0ba9000e25a841d091216342cc858f0a12168429085010c26000c2ea80870056003425184a7090211f42498495048609040b781830502046c28c8515097a148c05383c6801b12d420e84890b1a000c28485a10b32148428085d5005602a4043800d0902124424a8241030e11542bc85170501003625a841d091216342d084a5077e11442cc8521000616ac2ea80b3083a12d4244858d0a12166428085a10a42021c015800d0152165c27d858f0c260e3417b8053085e0182006c1870542083c27e8241001a0a040b4823b0a35018622a857b0af21604292851706120a0403282c5022e131a015c4b5083a05b410881a705ba06ac0c3811300c1000e2d584b5083a12242c685a10b1e184c2cc85210a12139c2ea80a90006128c253848108fa124c121824102de046c0c384e10aba12fc1e34003805612d420e84890b1a14242cc852109ce163c309848108fa1244121824102de061c0c184550b0215fc26380a5000500ae22884b5083a12242c6802b0b3214842d084a5077e02ce2ed839906ae0fa41f1813107660b7410481a080a712d420e84890b1e184c17b858d0b42))) (q (q (ReplayFast.packedGroup 6 0x7ea00dc01b016a0e54047401b8036007c12d80d30c2a055c0538035813a06fc1ea83a30abe199a00dc01b015e007c12d80d30c2a00640038173014e06fc0db86670cc606d40558050803702bc00f825b01a6185400c8035040e0d7400d4035815e096c00c821b02f5007e00c825b035a007c12481be8037006c01a401f82120adc12d81910d9a03641ca801e821300640d6820481a70ad4129408f84b6023a04ec157037e070c333408f8aca059a00fc667045e00642b286cd04b600dc069801f00de06dc33181eb0212083201bc01904b606bc01b86670495006612d80a7026e02740fe818f03da053c06c80d304620bbc3338395036e023c3318019036a0a24028420d80a206d61a481ee80f3018403c414f83fa04dc12d8037036a053a0f6c1fd032207b20fec137013a096c0fe861505c2094a0f6c0b1049216a402e413783da04da103c667037d081612d81be83fb096c0dd813703f700dc0a740a5872a186c2568075014a0f920fbc1db051d07d61ac805c83e712b425880a585920b0c10280a483e305541ac83e883df0ca41a983e7025e0f520f6c21f0d99079e0868019021d072e2d585bf00f61762037c2570462072c174406b80de01ac19041e385160eec357411b8cce19ac33f400d860a0fb417b858d0b1e165c1d2856f0c2613ec0cd837504521004032811b03ea10bc00641e186c614ca0efc38d08360bdc1fb86b107fa128424183f1002202141b384c5075a0ebc29c41d382920f441f440a9846602a20e8c1f908c9073e0b882f907f5072e33381590139038607080e30a65071e1c983e2838b087423b41c386ba0fa20dfc15705dd06de1ae83e1029d06ce1d983e6836305441da83e68333109c0cc403b807606fa0c1c0570305065e0ac8149032d06ae14882a30baa0964126415386a60faa0a6c5f305e904160a9814c81df041400c834b012a03bc21a832e80a7123402985988353052402e41a586b205641f4407587ca01d41f141a3879e123a0cec3b9093506661ab847a832f017431c811308f102461cc815707d500060008090826f097409b415384b2054a04ec2570139065608085b880f70a0c118807a826f1b340c885fb0ac902ce059854b026d064e2878509046e0904134817f038e081a0c4c0f7061904ee07f82570cbe199c09d41878d4201720c1c0b100bd054e0a981450c7105f6305848c823b0cf425640a184ae0a0c05082ab02fa0bac10f811c82f3040421c417581fa08c4221810108e9059e36680d882c70cf407e807682bf103c03bc4af095a11d403b812f058607e416482ca82b719940a34153829a0ba415986cc829f199c17740a7856e029a0a6c25905d60bc411a866680f309f403c414b82da10520a3c3910919050e1df84a88283118c15c84b281830ffc06040a987fe02a209fc40b0bbd02b61ff80ac827b0ffc353413b8ca2177a09bc6710bbd04d636285de82671a742ef41298d22177a090c68d0bbd04660cc85de822f0e7c2ef4107820e177a08ac1970bbd044e23085de820311642ef40ff832a177a07ec4230bbd03ee21285de81f30ffc21440f78842177a07ac3ff033903ce20685de81cb10242ef40dd87fe0c42067c3ff08cd032e1ff830e818715f42c640038016000a060c20508cd02f61558270815f1b34067856480f7097403d40ab8516052a054c35b00b2109c23c84330165029e2d4860c81430a0c351409f813e04cc063409d85e20bac15a8614810f0dcc1b8809d060d020e1d380f4803b00741a2830080ff02bc1c0407b85e20ba40a982ac80f31254135863301be03842b0405f802e1a6a02ac4af03fe10e2029c2370a261434120826902fe058a025c26f03fe075a018c16d0b8500ae14982968047047c05e400d80aa115a005c00b0bc20034011802b04f616c2015c00d0056008e02f800d04ee0b4405f80310106073c160827309620e9c094802300ba155403f80530095017e00682770062020c0fb805f00f213641ed83b300f5020e2e5805f84fe16c2018c6b90d860f2c2c5400d8016178407b80e5072202ac05f800d0bbe117c25684af077e0b1c02f80890b6200c41dd814301e6157c246839b0b1a195c1d2868e80bf117c25683bf006203cc246858d0b1e0e942a184e3089e0c0c32b85da801b03dc1af80e5072202ac006800b017e10441f6848d0b1a16642c783a50ade037429082c70582020c044808b0bae16c401883bb0286017c04083bf0c6a0304043869505a9021e30983ed08220d7c0508589098e137426f8581092e1264296845705f6100c0ad861e8107039407b835f072210441f6848d0b1a037416080ab074a163c2a185990a02133c290856f017e135c308844f07560bf42ed85d70062017c04180a702620b4c04083bf095618d404380c3019616fa053c54307da0d7c00680c705aa028434a84c70b1207cc26f408387221044246858f0a861664290858d0ade0fb41af800d0c9a02a416b80a70d2a137c11f8083027d03de05585dc81cb02ac03cc5dd06be0e4400682d1017e09842ea80a300f203942ef845f095a0efc1b9850b074a08dc2c685d7091a0b0c079c40f0bd21ada072c0a307221044246858d0a120e9427782450d66089411b817f0b7e176c2eb865f058501e600684b100f20efc2eb82370a15037625884af077e11441d2856f06e6107c20140cb82ce) (ReplayFast.packedGroup 6 0x55c010808f0bd6002c0188011019a02441e9863900ba11dc23d833d095616a407c40118016004401b80310bf200f4066802f07a618e40cc85be807b00dc00580310bf2023c01085ea806f00dc00540118016004401bc35d0c4e12c41e98186802300440058021006217e404785eb005f03341f583cf073500461ab800b006217e404781350b56067c168849d00220e1401b823508f6103c01783d7029e126c141828b009216c425b85a70112051c2c6858f0a86184c2eb84e9074204da017c00b004200ba01bc00b0bf2023c010805d07a600be2f580cc8023002c1ab8031002200ba018c2230cf500be02e85f9035d00460058357004201640ac80f3011e17aa005c011005e00c41dc835302a600dc2dd800a806f118c0a18476806300841978011006100be01780370822112421d8011091a163c309803d09fe176a01ec021007900de2248011004200dc01ec03d0382011a01ec3cb065d00de1c685da80630f2c1d983e500ea07ca017c0ab0239004602583cb0d860044005c5ab00161762008c04b07b20f4c1e783850022058c03b8037067a103c0bf847702be082401785c300621322017c0630023012c1e785dd00960e6405f83bf070a176c01e83050336153404c8613005e004436a404b8042012c1a9835d07ba12c4256846300ba049c1d4832e809717640258021001616ac0aa85ed07cd012e01085ed03e60f9a010c45b095a110c22d843907a6116c221805508ee16f40e8815f0346008401b8161022a1a940a6402180960eec2d883d70756116c221805508ee0f4c0e8805d00e2048c2de86390c96103c0af81a301ba03e418f80210686001c0a686a504be036c2d580c502e5012e22d844300aa11dc1e981d100ba01b409185bd0c72057c32581a30d5e10e425780df00960b2c0fb8009000e007c04180f9021618ac04a405587a6110c1ae805500b905ce1ed85dc82df0fac0ec83e881670ecc059416984ba16fa0aec43f0a6500061f6858f0c2605bc2a1858d0ade165426f8687052a08f40c2816906c2191c19d815d00021104193857682cb0fac1f383c907350196065810680bf06dc23d403b82ae18e4238805f07d100d60ab81830c7200d2017c41305ee0fb41c3830502ca05cc01d833f0a5201940178314804300841a1416786c602141b4408b85fa022c323416586be0fb417b8173090900160ed800482bf07142e540ef83b603ba025c1db0095053e1fa85ca80a3076c028404f83b6013a026c1db009905360ed81d68243076c0bb41178a1e0182071c5430c260da4241859c805b00b40c640c58112193a05bc3910b5500ae05b814d072a0fb41be8121018a15d42b8850d0b4a00ac2f084b505ea17642eb815705060e342ed835707d2074c1df863905da0a4421684a880570df42ba850d016e05341ca8419079e053c2ec802b0bae038c08b85da829f186c14882b1029d048620c812106f905362ee83ed07120312090c56f031d02de2d58419016e16340a340b78ade0df2057c601015d02ce1e483e481530f2405b83a907ca0524078403b87da00ea04ec35701ee065a039c0a90139003619783cb001900ee27f81730ac500362568463023a104400685d9001616ac08b85db00e60e14052400d823a12c4363803b0bb6105c2ed838d0baa104424e800d0242177201dc4b10562175c36385d5046e189c11a811d08220fb414884ad08a2053424680c50b1a163c2df85090c26109c059824102ca05fc01d414d870a0692090c5db0196105c1c1858d013614240b34117871a01ca052c357035901ce24e800b0b5602942c7854300e60eac1d983b90d860cbc0d185dd01ba0d7c1b382f3036a116c0a68357063e11dc01c81d100ba16ec0d740a5891a029418d85e0814b1044031407380c6104424e82d1001616ac03983570bb600342ee83cf014901ce00585ab00c612740dc85bb08c612b425783cb00e60682031c2d1023a048419e83cf07961774361811702be16fc1c4848d0b32140401b817f040201741ae8477038a082403185ca837310442f083e707d60f3c0a685dd036b00342ed409186ae02420d9c19708f60f9c1e68638835f0f4c1f4414d873205320d6c5bb07d106a620d85da831f1634244417b846e0a8c3194173860a0e942b784f90335059e14882b1048608dc2eb414f852e175a0a6c00b0b55051611585ca80bf015c0a2812d00bd038e07184b0828707e4257412b85d60bc4339812b03f201720a0c2890b9504fe0e585d6805f0d44223802e826f10f421f852c823f106c0e7407782420cf423a863900ed045e090833d01fa058c30a847481c310640a6406184fa125434c806101c104261b083ad06cd040e17b838d06da15242a384f30bde1b5427f817102d610fc0f280e10205007e08a8117003d03fe1fc85be81f70efc1f340538546014a079c5f907ca0fac1e981f481c707c416140df88b610e413784ae818b106406284190bf90366228814307cd027607f80fb013903360a08406815f05fc34480fe81570f2c361404786ae0f8a022c047008a01e611b8078815302a4333403f804606a4177402382b20bba002c25704960bbc0118159023e0014004817b037606f401f40a7879a0f9a04ec257056a199c30a865c811f0f2c0d94037827e0cf407b801f861a03ca00dc0e301be180a00cc25b003600dc00c81b9019a)) (q (ReplayFast.packedGroup 6 0x53c194828b02a2126c21d801706ae0fac1f38393077e0f341d386390022043408782ed003a03bc339806f00320c0c035800d01ed00661c885dd0d6e056c2714017800e0ecc001828b02a2006424d8015029e0ca4005816506ba11bc00882ed074e03ac07380e90cce020416780bb04c601941c14015800e0ecc001814f02ae024400a8385072a0c3400b828b0936006421d825d01a204341d381b108da11a40728411091a163c30983f909fe171200bc0170b61006600180070766126c178863908de029a00bc0070766000c0058015072a024405f814f05a20e742f085db00260a0c0e5849b02da10ec20a4015800e0ecc001809102ae053c1ce83290016178405983eb07ca0d741e683a70c7200442d8801505da0ab40094015800e0ecc001814f02ae024405983e506520fac1ae83a7002216c4005839d0bc20a0c009c5d70bba176c24a838906be0bdc20d848d02fa163c04680850a86184c26f84c505b6077c21e853880230a2c08781e70099003605b80fe80130e0c35580b901e100062088391028e18842c6858f087a150c0188000800f001c001c00b0bc2000c2ec400780121adc0034009801205d42c1800902ea08c4003840f08f60d4c19740098822001e006842b0886078c2d8802b04ee0a0c0a080070b56002400a8021072208c400585e10bae176c044849507da040c00983ab075e004412b85410bba046c1ae8159004611dc1f383eb052211441df8377095202bc1284015801617842d580090056050414181e30b6210ac2df83910bae051c24a858d0b1e150c018816d0003051c2c786130a860fb41fc808b000208fc0ae4009805605040f185b102ea00a41c8848d0b1e150c30985bf0bb602240b6838e800f0034015828304ee002c2f08443000e05e40ba8101005200241ae8015072a04640b0812908e2011c02e81ff0baa175c2ed81ab092a0e3400b401580120d74014830d0029005e0c98652802b05d408c8054801305d40158141088600a4090810102f20a0c13b800b0bc2065423b82e5044600ec0a68385072a007c2ea85d7092a014a003c157001a078c0158141050609dc221832b00161784003839500120d5c0e983e90c7211dc22e805d0aa2005402840098b62032c00485d5017e0b442ed838d002e03842eb4017885604fc11b82a305ee005c2b1856d0ad6159c287850302f6011400c801b02e201e4030834f004d006e11b82a302f6011400c82f7092a07a400d807900c201a4013c3af0681006e17b808d0986040c01383af0035006617b849503ba10fc030801b011a009c261401785ee0fb411b8495071a1b5408f84ff02d6077421f817b0a221514243810903c1002612c80b500fe035c00b8096800f0034016802f003216fc2ee83890bb60c14003809b01320dd2003c00d0886078c016801904b200bc005803502ae001c31c80f900bd001e12c801900b6015c06980f50012001c020867c805f096400c815703c6002c1ab839902de016c05880d301ae005c31f80f4805b02fc2ea800b0bc200ac141802d05a204fc2ee8495046e0e241af83ed01861232016c5d50bae17741c480e08057078c2d884430016126c1d5802d007a00fc01b82ed05e20cb401c80490b560414025802f059e04bc052830d00aa00ac2ea4055888605e40b08132805700ac07c867480970f741cc847708f603e40804049801602fc1318667056a0d740b78385091a163c2a185dd011214da01cc03f0886126c01b82f105da0a4401683ab03c616c400585e1007216ac1318667048e0d7423b847b08a2040405683bf01120e440a3858d0b1e16842a18655095100e6221849b006e0bb419681e3001600e201fc03d0886126c1d581e30b6210ac1048639028a00fc2d581050baa05b40248395008d01262ee8389099205fc0c58133031204a2023c3d1044100fe31c8111028a08240448391028e16642c784cf0a02150c19c816d01c6082c0d3836d00ce059c19d8603030214ca01ec02d0b7d00e60828395005e1afc167402f806e0bb415682af06ba11dc23d8101086e0de407c8275007201f406a402d8462110c24d802f0b5605d401080cb0756078c2d8802d011212342c7854306da0bdc2ed40378bf20f7c29a402f82ae19ba016c06f00160e141c683890722178c2d5838102ae01ec12e812a80530d5c07b8194804308c40cc400d80161784361800d005200bc2f5849b05060a2c17282e7065e16c42eb833106a6054c010816d092a0f9c23b83850b560efc228848d0b1a16642c785a10a02150c30984a9005a0fbc15282a70c0600c604483a0805f17ac0a74029801a1b0c197833107720d4c0ce86ad050616c4010800b0bc216ac1418277029e175c05b8495091a16342d0802905220b8417180d908ed006e13486990392006a014c00b0bc212342cc8501099e05b40148011049a05fc0d3820908ee080c01f4029842600a4104854e80430ee40a783530662002c2f081570122054c1f38385072a0f540f7812d0c6217742eb85db0baa052c17b835f046e0a8c21e817d091a023408b858c801b1b0c00585e1065e0cc41dc8353033a1ab40a78277050616c42eb85bf0462066423d84770bb603f406080cf04060fb400685ab016e004c36480118baa123415182370b1a143c0bd81cd00c100360b481be8017008400584490019002e01b800b0022) (q (ReplayFast.packedGroup 4 0xc0c002834d0b56005e0d48391091a165c27d86810bb500261c180090249001600383b307920ea40008015000605940a485f902b218e400c80170876126c002810705ce046c09280ac802f005c0008015002216c400785aa8033005c0018001000e0ecc00a8165029218e42d580110b6211ec21d800e802f000400383b3002a0594001840f0822065a007c39101120036246858f0a86184c35885da800b11ec23b80f90225000600383b306ae00041e481c68003001c1d980030016178400a85ab002216c40a780050042126c141800d0b7e175c0b68495000100361ab8003000e0ecc07b81b2800b00542d58391001a003c1ab8015000e0ecc001814f001608c4213813b00e604f40c88004801f003c27584ed074a165c24685d506ae001c1d98003002a16ac2ee84110cc2027407d400f802e067c1ab8313000e0ecc00585e1002a16ac00885b1011217742ea80a3013e031c098813907ce0efc33085530a9a14342a18611001e00cc26884d30552161a00bc0150b5600442d880890192177405185d4801b10ec00a80070766000c0a7800d002e0202006c0150b56001c1d98003029e10ec18980110b620efc35b83910112051c2c6858f074a150c30985050bba16fc00682fd06be0a540434017801a0272008c00b002a16ac00383b30006) (ReplayFast.packedGroup 3 0xa85ab000e0ecc00180110b6202240008391000a0e6c186800b00120a0c156849b087609cc1d383e308da11a407284110019002e0008015000a0e6c001800b00ae0d740ac816e8013001400585e10002001c1d98003002216c40a7839d0025001600080150b56001c1d983c9075200141a68009024a0e0c18180168013004400383290766000c0a7800506ba013c1e483a900020bfc00a809300120a0c07680bd014201740ea81210086009428e4009800a000c004846f0876001c1d980150b56000400885b1015206dc12b86b7001d002600080150022001c1e483b30752000c24d82830012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1862618 : (runProg 5 (evenMask 217) (s1862618,get4 s1862618 0) p1862618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  intro h26 h28 h48 h59 h120 h122 h126 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u42 := (R (R (R Z4025 u26 26) u90 90) u106 106)
  have u112 := (R (R (R Z4027 u26 26) u48 48) u90 90)
  have u50 := (R (R (R Z4028 u26 26) u90 90) u114 114)
  have u60 := (R (R (R Z4031 u26 26) u90 90) u124 124)
  have good : Claims4 f s1862618 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1172 71),(R Z2615 u59 59),(R u1 Z15 1)⟩,⟨Z440,(R (R Z1525 u26 26) u62 62),(R u57 Z2925 57),Z440⟩,⟨Z675,(R (R (R Z1763 u97 97) u106 106) u114 114),Z3515,Z675⟩,⟨Z918,(R (R Z2220 u105 105) u123 123),Z3825,Z918⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1215 120),(R u120 Z2679 120),(R u65 Z70 65)⟩,⟨Z500,Z1564,(R Z3232 u59 59),Z500⟩,⟨(R u71 Z739 71),Z1867,Z3619,(R u71 Z739 71)⟩,⟨Z971,Z2299,Z3880,Z971⟩⟩,⟨⟨(R Z190 u67 67),(R (R Z1363 u28 28) u59 59),(R (R Z2777 u56 56) u62 62),(R Z190 u67 67)⟩,⟨Z547,Z1592,Z3324,Z547⟩,⟨(R Z780 u48 48),Z1931,Z3707,(R Z780 u48 48)⟩,⟨Z1020,Z2394,Z3983,Z1020⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z1443 u90 90) u124 124),(R u120 Z2839 120),(R u7 Z339 7)⟩,⟨Z605,Z1634,Z3386,Z605⟩,⟨(R u65 Z849 65),(R u57 (R u42 Z2070 42) 57),Z3763,(R u65 Z849 65)⟩,⟨Z1089,(R u112 Z2479 112),(R (R Z4033 u26 26) u90 90),Z1089⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,(R (R Z2641 u113 113) u123 123),(R u65 Z31 65)⟩,⟨(R u42 Z453 42),(R u126 Z1541 126),(R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60),(R u42 Z453 42)⟩,⟨Z695,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3572,Z695⟩,⟨Z924,(R u60 (R u42 Z2226 42) 60),Z3837,Z924⟩⟩,⟨⟨Z155,Z1222,(R (R Z2697 u114 114) u124 124),Z155⟩,⟨(R Z515 u3 3),Z1571,(R Z3237 u59 59),(R Z515 u3 3)⟩,⟨(R u71 Z746 71),(R u101 Z1891 101),Z3652,(R u71 Z746 71)⟩,⟨(R Z995 u28 28),(R (R Z2325 u105 105) u125 125),Z3939,(R Z995 u28 28)⟩⟩,⟨⟨(R Z269 u5 5),Z1384,(R u126 (R u120 Z2793 120) 126),(R Z269 u5 5)⟩,⟨(R Z570 u28 28),Z1598,Z3335,(R Z570 u28 28)⟩,⟨(R u112 Z794 112),(R u101 Z1940 101),Z3715,(R u112 Z794 112)⟩,⟨Z1025,(R u112 Z2409 112),Z3994,Z1025⟩⟩,⟨⟨(R u7 Z344 7),Z1469,(R u120 Z2888 120),(R u7 Z344 7)⟩,⟨Z632,(R Z1654 u128 128),Z3427,Z632⟩,⟨(R u50 Z868 50),(R (R u42 Z2140 42) u58 58),Z3780,(R u50 Z868 50)⟩,⟨Z1102,(R (R u112 Z2486 112) u128 128),Z1102,Z1102⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1193,(R u60 (R u50 Z2649 50) 60),(R u1 Z43 1)⟩,⟨Z477,Z1553,(R u57 Z3116 57),Z477⟩,⟨Z705,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3593,Z705⟩,⟨Z948,(R u60 (R u42 Z2239 42) 60),Z3860,Z948⟩⟩,⟨⟨(R Z163 u3 3),(R u120 Z1226 120),(R u37 Z2716 37),(R Z163 u3 3)⟩,⟨Z525,Z1583,(R (R (R Z3260 u123 123) u125 125) u128 128),Z525⟩,⟨Z758,Z1905,Z3663,Z758⟩,⟨Z1000,(R (R Z2353 u48 48) u62 62),(R (R Z3962 u26 26) u90 90),Z1000⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1391 u89 89) u123 123),Z2806,(R Z298 u69 69)⟩,⟨Z588,Z1606,Z3351,Z588⟩,⟨(R u112 Z800 112),(R (R (R Z2035 u39 39) u48 48) u56 56),Z3722,(R u112 Z800 112)⟩,⟨Z1054,(R u112 Z2415 112),Z4009,Z1054⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1495 u89 89) u125 125),(R u120 Z2904 120),(R u71 Z366 71)⟩,⟨(R Z646 u69 69),(R Z1658 u128 128),Z3443,(R Z646 u69 69)⟩,⟨(R u50 Z883 50),(R Z2191 u59 59),Z3787,(R u50 Z883 50)⟩,⟨(R u7 Z1139 7),(R u57 (R u50 Z2497 50) 57),(R u7 Z1139 7),(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1205 u56 56),(R u60 Z2656 60),(R u65 Z66 65)⟩,⟨(R (R Z492 u90 90) u106 106),Z1557,(R u57 Z3124 57),(R (R Z492 u90 90) u106 106)⟩,⟨(R u7 Z716 7),Z1844,Z3601,(R u7 Z716 7)⟩,⟨Z961,(R u112 Z2267 112),Z3864,Z961⟩⟩,⟨⟨Z185,(R u57 Z1250 57),(R (R Z2748 u113 113) u125 125),Z185⟩,⟨Z538,Z1588,Z3318,Z538⟩,⟨Z769,(R u37 Z1910 37),Z3670,Z769⟩,⟨Z1008,(R u126 (R u112 Z2369 112) 126),Z3972,Z1008⟩⟩,⟨⟨(R u71 Z321 71),Z1426,(R u120 Z2833 120),(R u71 Z321 71)⟩,⟨Z597,(R Z1629 u28 28),Z3372,Z597⟩,⟨(R u112 Z804 112),(R u112 Z2055 112),Z3746,(R u112 Z804 112)⟩,⟨(R Z1072 u69 69),(R u112 Z2466 112),(R (R Z4019 u26 26) u90 90),(R Z1072 u69 69)⟩⟩,⟨⟨Z386,Z1502,(R (R u120 Z2910 120) u128 128),Z386⟩,⟨Z664,(R u50 Z1728 50),Z3477,Z664⟩,⟨(R (R Z914 u90 90) u114 114),Z2214,Z3820,(R (R Z914 u90 90) u114 114)⟩,⟨(R u71 Z1163 71),(R (R u50 Z2563 50) u58 58),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1174 71),(R Z2616 u59 59),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R u42 Z444 42),(R u126 Z1530 126),(R u57 Z2926 57),(R u42 Z444 42)⟩,⟨Z677,Z1765,Z3534,Z677⟩,⟨Z919,(R (R Z2222 u105 105) u123 123),Z3830,Z919⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1217 120),(R u120 Z2680 120),(R u65 Z71 65)⟩,⟨Z503,Z1566,(R Z3233 u59 59),Z503⟩,⟨(R u71 Z740 71),Z1869,Z3620,(R u71 Z740 71)⟩,⟨Z973,(R u101 Z2304 101),Z3881,Z973⟩⟩,⟨⟨(R Z192 u67 67),(R (R Z1364 u28 28) u59 59),(R u126 (R u120 Z2781 120) 126),(R Z192 u67 67)⟩,⟨Z551,Z1594,Z3325,Z551⟩,⟨(R u112 Z788 112),(R u101 Z1936 101),Z3708,(R u112 Z788 112)⟩,⟨Z1021,Z2398,Z3984,Z1021⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1444 u90 90) u124 124),(R u120 Z2841 120),(R u7 Z340 7)⟩,⟨Z609,Z1635,Z3388,Z609⟩,⟨(R (R Z859 u89 89) u113 113),(R u57 (R u42 Z2074 42) 57),Z3775,(R (R Z859 u89 89) u113 113)⟩,⟨Z1092,(R (R u112 Z2482 112) u128 128),Z4106,Z1092⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1183,(R (R Z2642 u113 113) u123 123),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u42 Z455 42),(R u126 Z1542 126),(R u60 (R (R (R Z3075 u28 28) u58 58) u59 59) 60),(R u42 Z455 42)⟩,⟨Z700,Z1799,Z3578,Z700⟩,⟨Z926,(R u42 Z2227 42),Z3854,Z926⟩⟩,⟨⟨Z156,(R u120 Z1223 120),Z2700,Z156⟩,⟨(R Z519 u3 3),Z1580,Z3257,(R Z519 u3 3)⟩,⟨(R u71 Z748 71),(R u101 Z1892 101),Z3656,(R u71 Z748 71)⟩,⟨(R Z996 u28 28),Z2329,(R (R Z3942 u26 26) u90 90),(R Z996 u28 28)⟩⟩,⟨⟨Z288,(R Z1388 u89 89),(R u126 (R u120 Z2794 120) 126),Z288⟩,⟨(R Z572 u28 28),Z1600,Z3336,(R Z572 u28 28)⟩,⟨Z796,(R u101 Z1941 101),Z3716,Z796⟩,⟨Z1028,(R u112 Z2411 112),(R (R Z3999 u26 26) u90 90),Z1028⟩⟩,⟨⟨(R u71 Z361 71),Z1470,(R u120 Z2889 120),(R u71 Z361 71)⟩,⟨Z635,(R Z1655 u128 128),Z3432,Z635⟩,⟨(R u50 Z871 50),(R (R u42 Z2141 42) u58 58),Z3782,(R u50 Z871 50)⟩,⟨Z1119,(R (R u112 Z2487 112) u128 128),Z1119,Z1119⟩⟩⟩,⟨⟨⟨Z61,Z1194,(R u50 Z2650 50),Z61⟩,⟨(R (R Z489 u90 90) u106 106),Z1554,(R u57 Z3117 57),(R (R Z489 u90 90) u106 106)⟩,⟨(R u7 Z710 7),Z1818,Z3596,(R u7 Z710 7)⟩,⟨Z950,(R u112 Z2254 112),Z3861,Z950⟩⟩,⟨⟨(R Z164 u3 3),(R u120 Z1227 120),(R u101 Z2729 101),(R Z164 u3 3)⟩,⟨Z526,Z1584,(R (R Z3262 u123 123) u128 128),Z526⟩,⟨Z759,(R u37 Z1906 37),Z3665,Z759⟩,⟨Z1001,(R u126 (R u112 Z2358 112) 126),Z3964,Z1001⟩⟩,⟨⟨(R u7 Z305 7),(R Z1392 u123 123),Z2824,(R u7 Z305 7)⟩,⟨Z593,Z1626,Z3352,Z593⟩,⟨Z801,(R u120 (R u112 Z2051 112) 120),Z3724,Z801⟩,⟨Z1058,(R u112 Z2418 112),Z4012,Z1058⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1496 u89 89) u125 125),(R (R u120 Z2906 120) u128 128),(R u71 Z368 71)⟩,⟨(R Z647 u69 69),Z1712,Z3458,(R Z647 u69 69)⟩,⟨Z891,(R Z2193 u59 59),Z3789,Z891⟩,⟨(R u7 Z1145 7),(R u57 Z2499 57),(R u7 Z1145 7),(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1210,(R u60 (R u50 Z2661 50) 60),(R u65 Z67 65)⟩,⟨Z493,Z1560,(R (R u126 (R Z3208 u125 125) 126) u128 128),Z493⟩,⟨(R u7 Z723 7),Z1849,Z3603,(R u7 Z723 7)⟩,⟨(R Z964 u67 67),(R (R Z2273 u106 106) u124 124),Z3866,(R Z964 u67 67)⟩⟩,⟨⟨Z186,(R u57 Z1251 57),Z2753,Z186⟩,⟨(R Z540 u67 67),Z1589,Z3319,(R Z540 u67 67)⟩,⟨Z770,(R u37 Z1911 37),Z3674,Z770⟩,⟨Z1017,(R u126 (R u112 Z2371 112) 126),Z3975,Z1017⟩⟩,⟨⟨(R u71 Z330 71),Z1428,(R u120 Z2834 120),(R u71 Z330 71)⟩,⟨Z598,Z1630,Z3382,Z598⟩,⟨(R u1 Z814 1),(R u120 Z2056 120),Z3750,(R u1 Z814 1)⟩,⟨Z1076,(R u112 Z2468 112),(R (R Z4022 u26 26) u90 90),Z1076⟩⟩,⟨⟨(R u1 Z398 1),Z1503,(R (R u120 Z2911 120) u128 128),(R u1 Z398 1)⟩,⟨Z665,(R u50 (R u42 Z1729 42) 50),Z3483,Z665⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z2217 u105 105) u123 123),Z3821,(R (R Z915 u90 90) u114 114)⟩,⟨(R u71 Z1165 71),(R (R u50 Z2565 50) u58 58),(R u71 Z1165 71),(R u71 Z1165 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1175 71),(R Z2618 u59 59),(R u65 Z21 65)⟩,⟨(R u42 Z447 42),(R u126 Z1535 126),(R u57 Z2927 57),(R u42 Z447 42)⟩,⟨Z683,Z1773,Z3545,Z683⟩,⟨Z921,Z2223,Z3833,Z921⟩⟩,⟨⟨Z87,Z1220,Z2683,Z87⟩,⟨Z505,Z1568,(R Z3234 u59 59),Z505⟩,⟨(R u71 Z742 71),Z1870,Z3645,(R u71 Z742 71)⟩,⟨Z982,(R u101 Z2311 101),Z3883,Z982⟩⟩,⟨⟨Z261,(R (R Z1366 u28 28) u59 59),(R u120 Z2783 120),Z261⟩,⟨Z557,Z1595,Z3327,Z557⟩,⟨Z790,(R u101 Z1938 101),Z3710,Z790⟩,⟨Z1022,Z2401,Z3987,Z1022⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1446 u90 90) u124 124),Z2847,(R u7 Z341 7)⟩,⟨(R Z625 u5 5),Z1643,Z3390,(R Z625 u5 5)⟩,⟨Z864,(R u42 Z2126 42),Z3776,Z864⟩,⟨Z1095,(R (R u112 Z2484 112) u128 128),Z4109,Z1095⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1184,(R (R Z2646 u113 113) u123 123),(R u1 Z38 1)⟩,⟨(R u42 Z458 42),(R u126 Z1546 126),(R u60 (R (R (R Z3076 u28 28) u58 58) u59 59) 60),(R u42 Z458 42)⟩,⟨Z701,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3579,Z701⟩,⟨(R Z943 u3 3),(R u60 (R u42 Z2237 42) 60),Z3858,(R Z943 u3 3)⟩⟩,⟨⟨Z158,(R u120 Z1224 120),(R u37 Z2703 37),Z158⟩,⟨Z522,Z1581,(R (R (R Z3258 u123 123) u125 125) u128 128),Z522⟩,⟨(R u71 Z749 71),(R u101 Z1901 101),Z3658,(R u71 Z749 71)⟩,⟨Z997,(R u42 Z2336 42),Z3960,Z997⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1389 u89 89) u123 123),(R u120 Z2795 120),(R Z296 u69 69)⟩,⟨Z577,Z1604,Z3338,Z577⟩,⟨(R u112 Z797 112),Z2011,Z3718,(R u112 Z797 112)⟩,⟨Z1032,(R u112 Z2412 112),Z4001,Z1032⟩⟩,⟨⟨(R u71 Z363 71),Z1473,(R u120 Z2897 120),(R u71 Z363 71)⟩,⟨Z641,(R Z1656 u128 128),Z3437,Z641⟩,⟨(R u50 Z877 50),(R (R u42 Z2143 42) u58 58),Z3783,(R u50 Z877 50)⟩,⟨Z1124,(R u57 (R u50 Z2490 50) 57),Z1124,Z1124⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1196,(R u50 Z2651 50),(R u65 Z62 65)⟩,⟨(R (R Z490 u90 90) u106 106),Z1555,(R u57 Z3118 57),(R (R Z490 u90 90) u106 106)⟩,⟨(R u7 Z713 7),Z1839,Z3598,(R u7 Z713 7)⟩,⟨Z952,(R u112 Z2256 112),Z3862,Z952⟩⟩,⟨⟨Z179,(R u120 Z1228 120),(R u101 Z2736 101),Z179⟩,⟨Z529,Z1585,(R u60 Z3271 60),Z529⟩,⟨Z761,(R u37 Z1907 37),Z3666,Z761⟩,⟨Z1002,(R u112 Z2359 112),Z3965,Z1002⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1393 u89 89) u123 123),(R (R Z2829 u39 39) u56 56),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z594,(R Z1627 u28 28),Z3353,Z594⟩,⟨(R u112 Z802 112),(R u120 Z2053 120),Z3733,(R u112 Z802 112)⟩,⟨Z1060,(R Z2434 u103 103),(R (R Z4017 u26 26) u90 90),Z1060⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1498 u89 89) u125 125),(R (R u120 Z2907 120) u128 128),(R u71 Z369 71)⟩,⟨(R Z651 u69 69),(R u50 Z1724 50),Z3469,(R Z651 u69 69)⟩,⟨Z902,(R Z2194 u59 59),Z3792,Z902⟩,⟨(R u7 Z1148 7),(R u57 Z2503 57),(R u7 Z1148 7),(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u120 Z1212 120),(R u60 (R u50 Z2662 50) 60),(R u65 Z68 65)⟩,⟨Z497,Z1562,Z3211,Z497⟩,⟨(R u71 Z733 71),Z1852,Z3613,(R u71 Z733 71)⟩,⟨(R Z966 u67 67),Z2276,Z3868,(R Z966 u67 67)⟩⟩,⟨⟨Z187,(R u57 Z1253 57),(R u50 Z2760 50),Z187⟩,⟨(R Z541 u67 67),Z1590,Z3321,(R Z541 u67 67)⟩,⟨Z772,(R u37 Z1912 37),Z3689,Z772⟩,⟨Z1018,(R u126 Z2375 126),Z3979,Z1018⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1437,(R u120 Z2836 120),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z599,(R Z1631 u28 28),Z3384,Z599⟩,⟨Z833,(R u120 (R u112 Z2057 112) 120),Z3754,Z833⟩,⟨Z1083,(R u112 Z2472 112),(R (R Z4026 u26 26) u90 90),Z1083⟩⟩,⟨⟨(R u65 Z418 65),Z1508,(R u57 Z2923 57),(R u65 Z418 65)⟩,⟨Z668,(R u50 (R u42 Z1732 42) 50),Z3501,Z668⟩,⟨(R (R Z916 u90 90) u114 114),(R Z2218 u105 105),Z3823,(R (R Z916 u90 90) u114 114)⟩,⟨(R u71 Z1167 71),(R (R u50 Z2567 50) u58 58),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1177,Z2639,(R u65 Z22 65)⟩,⟨Z451,(R u126 Z1536 126),(R (R (R u57 Z2929 57) u58 58) u59 59),Z451⟩,⟨Z685,(R (R (R Z1788 u3 3) u33 33) u39 39),Z3548,Z685⟩,⟨Z922,(R u42 Z2225 42),Z3835,Z922⟩⟩,⟨⟨Z154,(R u120 Z1221 120),(R u120 Z2692 120),Z154⟩,⟨Z509,Z1569,(R Z3236 u59 59),Z509⟩,⟨(R u71 Z745 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3651,(R u71 Z745 71)⟩,⟨(R Z992 u28 28),(R u101 Z2317 101),Z3888,(R Z992 u28 28)⟩⟩,⟨⟨Z264,Z1373,(R u126 Z2788 126),Z264⟩,⟨(R Z569 u28 28),Z1597,Z3328,(R Z569 u28 28)⟩,⟨(R u112 Z791 112),(R u101 Z1939 101),Z3712,(R u112 Z791 112)⟩,⟨Z1023,(R (R Z2404 u39 39) u48 48),Z3991,Z1023⟩⟩,⟨⟨(R u7 Z342 7),Z1447,(R Z2858 u103 103),(R u7 Z342 7)⟩,⟨Z629,Z1644,Z3424,Z629⟩,⟨Z865,(R (R u42 Z2138 42) u58 58),Z3778,Z865⟩,⟨Z1098,(R (R u112 Z2485 112) u128 128),Z1098,Z1098⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1187,Z2647,(R u1 Z39 1)⟩,⟨Z467,(R Z1547 u90 90),(R u60 (R (R Z3078 u28 28) u58 58) 60),Z467⟩,⟨Z702,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3589,Z702⟩,⟨Z945,(R u42 Z2238 42),Z3859,Z945⟩⟩,⟨⟨(R Z162 u3 3),Z1225,(R u37 Z2712 37),(R Z162 u3 3)⟩,⟨Z523,Z1582,(R (R (R Z3259 u123 123) u125 125) u128 128),Z523⟩,⟨(R u71 Z751 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3661,(R u71 Z751 71)⟩,⟨Z999,(R u42 Z2347 42),Z3961,Z999⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z1390 u89 89) u123 123),(R u126 Z2799 126),(R Z297 u69 69)⟩,⟨Z579,Z1605,Z3339,Z579⟩,⟨(R u112 Z799 112),Z2024,Z3721,(R u112 Z799 112)⟩,⟨Z1051,(R u112 Z2414 112),Z4005,Z1051⟩⟩,⟨⟨(R u71 Z364 71),Z1475,(R u120 Z2901 120),(R u71 Z364 71)⟩,⟨Z644,(R Z1657 u128 128),Z3439,Z644⟩,⟨(R u50 Z880 50),Z2188,Z3784,(R u50 Z880 50)⟩,⟨(R u7 Z1135 7),(R u57 (R u50 Z2493 50) 57),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1199,(R u60 Z2655 60),(R u65 Z63 65)⟩,⟨(R (R Z491 u90 90) u106 106),Z1556,(R u57 Z3123 57),(R (R Z491 u90 90) u106 106)⟩,⟨(R u7 Z714 7),Z1842,Z3599,(R u7 Z714 7)⟩,⟨Z958,Z2258,Z3863,Z958⟩⟩,⟨⟨Z184,(R u57 Z1248 57),(R u101 Z2742 101),Z184⟩,⟨Z535,Z1586,(R (R (R Z3288 u48 48) u56 56) u62 62),Z535⟩,⟨Z764,(R u37 Z1908 37),Z3668,Z764⟩,⟨Z1005,(R u126 Z2365 126),Z3968,Z1005⟩⟩,⟨⟨(R u71 Z320 71),Z1425,(R (R Z2830 u39 39) u56 56),(R u71 Z320 71)⟩,⟨Z595,(R Z1628 u28 28),Z3359,Z595⟩,⟨(R u112 Z803 112),(R u120 (R u112 Z2054 112) 120),Z3742,(R u112 Z803 112)⟩,⟨(R Z1070 u69 69),(R u112 Z2462 112),(R (R Z4018 u26 26) u90 90),(R Z1070 u69 69)⟩⟩,⟨⟨(R u71 Z370 71),Z1500,(R (R u120 Z2909 120) u128 128),(R u71 Z370 71)⟩,⟨Z652,(R u50 (R u42 Z1726 42) 50),Z3472,Z652⟩,⟨(R (R Z912 u90 90) u114 114),Z2203,Z3816,(R (R Z912 u90 90) u114 114)⟩,⟨(R u71 Z1161 71),(R (R u50 Z2562 50) u58 58),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1213,(R u50 Z2663 50),(R u65 Z69 65)⟩,⟨Z499,Z1563,Z3231,Z499⟩,⟨(R u71 Z736 71),Z1866,Z3616,(R u71 Z736 71)⟩,⟨Z970,(R u37 Z2278 37),Z3875,Z970⟩⟩,⟨⟨(R Z189 u67 67),(R u57 Z1254 57),(R u50 Z2772 50),(R Z189 u67 67)⟩,⟨Z546,Z1591,Z3322,Z546⟩,⟨Z775,(R u37 Z1913 37),Z3696,Z775⟩,⟨Z1019,Z2382,(R (R Z3981 u26 26) u90 90),Z1019⟩⟩,⟨⟨Z334,(R (R Z1442 u90 90) u124 124),(R u120 Z2837 120),Z334⟩,⟨Z602,(R Z1632 u28 28),Z3385,Z602⟩,⟨(R u65 Z840 65),(R u57 (R u42 Z2067 42) 57),Z3756,(R u65 Z840 65)⟩,⟨Z1088,(R u112 Z2476 112),(R (R Z4029 u26 26) u90 90),Z1088⟩⟩,⟨⟨(R u65 Z424 65),Z1514,(R u57 Z2924 57),(R u65 Z424 65)⟩,⟨Z673,(R (R (R Z1759 u97 97) u106 106) u114 114),Z3512,Z673⟩,⟨Z917,(R (R Z2219 u105 105) u123 123),Z3824,Z917⟩,⟨(R u71 Z1169 71),Z2594,(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1862618 ok1862618)
