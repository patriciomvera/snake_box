import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2366294 : Store4 := (node (node (node (node (node (lf 286739) (lf 11812503688) (lf 9003002018649834291348) (lf 3506485)) (node (lf 1187857) (lf 4094074901) (lf 140202833862815) (lf 11543085063)) (node (lf 7895918115861830975622) (lf 106115691405495) (lf 1135037413930401964) (lf 15302230060)) (node (lf 14966579351) (lf 1695949) (lf 17114816699) (lf 15033983072))) (node (node (lf 11074084997) (lf 97318390292621) (lf 119311441666201) (lf 3244363)) (node (lf 12013707411) (lf 135801968320663) (lf 141302345474257) (lf 15033171975)) (node (lf 972865490711117960) (lf 9371810785588751483038) (lf 1007667) (lf 15436513332)) (node (lf 106113677861009) (lf 15906513101) (lf 1139548161054703836) (lf 14228774996))) (node (node (lf 10268778629) (lf 16040452267) (lf 53332555767885) (lf 3375457)) (node (lf 99516339626131) (lf 105015911211163) (lf 1099008066820260004) (lf 10201194520)) (node (lf 981886983952629915) (lf 680003) (lf 1859795) (lf 139650191573046)) (node (lf 1315075282931302404) (lf 1712209) (lf 9408965512754617893054) (lf 15302574166))) (node (node (lf 112711552966797) (lf 3959857203) (lf 121510330736797) (lf 3219847)) (node (lf 7822230218758660702340) (lf 35738221912093) (lf 16846266603) (lf 116558702215196)) (node (lf 990879889489084564) (lf 1630279) (lf 1144050110474928310) (lf 13893107776)) (node (lf 8412526040113556504708) (lf 14698602707) (lf 3162383) (lf 8412526040113556504708)))) (node (node (node (lf 1335429) (lf 10994736874783114616866) (lf 1540278906820018198) (lf 3350935)) (node (lf 11879456909) (lf 99517749035156) (lf 9371954918371161129118) (lf 12214255623)) (node (lf 2214797335) (lf 106115691372719) (lf 140203773485287) (lf 100067638165556)) (node (lf 53330676293661) (lf 1794255) (lf 68726792364093) (lf 1884355))) (node (node (lf 11074183301) (lf 1062946280693907620) (lf 123709622395033) (lf 3391829)) (node (lf 14161207443) (lf 1107986125593821334) (lf 9445746397716005191840) (lf 1884167)) (node (lf 50029725442067) (lf 4362592317) (lf 2023669) (lf 105565330604086)) (node (lf 8265006124671624773776) (lf 13758931085) (lf 1720444884832075870) (lf 1867855))) (node (node (lf 110511187435657) (lf 1450033) (lf 68725718556701) (lf 3514795)) (node (lf 99516339658901) (lf 1126004372998013082) (lf 131407143297191) (lf 123155503644696)) (node (lf 33537319477269) (lf 1859779) (lf 16980549861) (lf 13893058618)) (node (lf 125905692565667) (lf 123709085556881) (lf 141304291885280) (lf 15436873824))) (node (node (lf 647185) (lf 12550840499) (lf 9298167940976811344028) (lf 3441021)) (node (lf 47832446984211) (lf 68723570810909) (lf 16040943787) (lf 138548935098396)) (node (lf 2214846487) (lf 8486430125394151096454) (lf 8389615707) (lf 15302393920)) (node (lf 15503581351) (lf 1744981) (lf 3326223) (lf 15503581351)))) (node (node (node (lf 1335443) (lf 129205167055019) (lf 8191327264458147414166) (lf 3178821)) (node (lf 14026940553) (lf 1098977826827436180) (lf 1585320401457348640) (lf 12886007872)) (node (lf 119307280507029) (lf 140200686117023) (lf 1144045712696787118) (lf 13087703092)) (node (lf 106113677910169) (lf 1925339) (lf 14020088513050138345532) (lf 1695944))) (node (node (lf 188423) (lf 7449468971) (lf 104576584825608357357961242) (lf 3359063)) (node (lf 46732801122323) (lf 450585) (lf 1859683) (lf 85772107743256)) (node (lf 120407194837147) (lf 141300197630113) (lf 2007219) (lf 12214460470)) (node (lf 11476967587) (lf 663631) (lf 141304358887647) (lf 16913129596))) (node (node (lf 1155085) (lf 11879702701) (lf 139103053766869) (lf 3457393)) (node (lf 117110136316053) (lf 35738222026781) (lf 1108012517094375590) (lf 139648178307096)) (node (lf 85837127663781805736230924) (lf 125908377215173) (lf 16443547829) (lf 15302344762)) (node (lf 15369347237) (lf 1008921229322190992) (lf 3162371) (lf 16913301628))) (node (node (lf 1187975) (lf 12282388643) (lf 69825498701915) (lf 3359103)) (node (lf 100615582834835) (lf 69823350956087) (lf 139104127639781) (lf 105564659515436)) (node (lf 10805829787) (lf 936859236700815496) (lf 8523833403) (lf 1638595)) (node (lf 8486322024707295297670) (lf 1531274456545656852) (lf 3178785) (lf 8486322024707295297670)))) (node (node (node (lf 1089541) (lf 1417261) (lf 9076798001593970114710) (lf 3227975)) (node (lf 1204243) (lf 3691405335) (lf 123710025212113) (lf 1105999)) (node (lf 720660063086346376) (lf 140200551866543) (lf 893009) (lf 116560312827956)) (node (lf 106113677893785) (lf 5167947789) (lf 9445872513900345131228) (lf 1867976))) (node (node (lf 1368199) (lf 12819243183) (lf 14967070875) (lf 3359067)) (node (lf 46732801122309) (lf 1531963) (lf 15772475619) (lf 102264782405656)) (node (lf 102815008776339) (lf 1153027620231053472) (lf 2023603) (lf 123157516910646)) (node (lf 8338730055520019054755) (lf 1712335) (lf 9445881521099734106302) (lf 15302557780))) (node (node (lf 86321394720901) (lf 11879686289) (lf 123709890928797) (lf 3506547)) (node (lf 117110136283269) (lf 68723570860061) (lf 7449960491) (lf 102265050841116)) (node (lf 121506840682637) (lf 125908377182341) (lf 17114783927) (lf 12885450816)) (node (lf 99517413499013) (lf 5704933395) (lf 3350935) (lf 99517413499013))) (node (node (lf 1433735) (lf 6863008549520194945170) (lf 105784551419033653416149022) (lf 3506559)) (node (lf 118209782161559) (lf 69823216705583) (lf 130307497500845) (lf 13892943916)) (node (lf 10671579287) (lf 647245) (lf 16980599003) (lf 14228676692)) (node (lf 96768164659336) (lf 8117540287063797563540) (lf 3244331) (lf 96768164659336))))) (node (node (node (node (lf 9518817198302440767492) (lf 1400875) (lf 1761367) (lf 3522869)) (node (lf 5436088337) (lf 3557072917) (lf 140202699612375) (lf 11543830572)) (node (lf 7896026205551422750854) (lf 106115691405487) (lf 1957999) (lf 15436447788)) (node (lf 14966841503) (lf 1679555) (lf 16846250171) (lf 1867843))) (node (node (lf 13221568645) (lf 95119232770189) (lf 123709622493385) (lf 3342667)) (node (lf 14161191059) (lf 855784546461073558) (lf 123709890896033) (lf 15033491552)) (node (lf 1269787) (lf 9371810785588483047582) (lf 811091) (lf 138550545711156)) (node (lf 123705863905425) (lf 14027432077) (lf 1153060609204256988) (lf 14362992726))) (node (node (lf 110511187370117) (lf 12819226791) (lf 68725987057749) (lf 3408225)) (node (lf 117108525670547) (lf 855786745484361882) (lf 1062975421309026468) (lf 13892780056)) (node (lf 981886983952621714) (lf 1614019) (lf 1859763) (lf 105565599039546)) (node (lf 11611185315) (lf 6510223437) (lf 141304359002305) (lf 15436791894))) (node (node (lf 918820095555379332) (lf 3959873587) (lf 139103053717661) (lf 3375485)) (node (lf 7822230220957683957892) (lf 68723839311917) (lf 15906726059) (lf 123155772080156)) (node (lf 990879889489084556) (lf 1468216364241534982) (lf 2056315) (lf 116561118134336)) (node (lf 12282290339) (lf 14430134419) (lf 3211535) (lf 12282290339)))) (node (node (node (lf 1597573) (lf 102816082665643) (lf 1540282755446259734) (lf 3375425)) (node (lf 14026940557) (lf 134152566751396) (lf 9371950412022486253726) (lf 12214919222)) (node (lf 2214797333) (lf 106115691372703) (lf 131407411994799) (lf 102266661453876)) (node (lf 87045020344130017658339344) (lf 1925327) (lf 1711436586065690716) (lf 16913031292))) (node (node (lf 13221666949) (lf 1062946280693907596) (lf 1008925627905638600) (lf 3424597)) (node (lf 12013756563) (lf 1107989974220062870) (lf 9445746397716005126304) (lf 1884295)) (node (lf 50031738724379) (lf 4362592289) (lf 2056437) (lf 12214362166)) (node (lf 1335331) (lf 15906611405) (lf 1720444884832075838) (lf 1867983))) (node (node (lf 13490069641) (lf 3288719405) (lf 68725718491165) (lf 3457387)) (node (lf 117108525703317) (lf 1126002723126591642) (lf 1108016365720846534) (lf 15302066200)) (node (lf 51131384602653) (lf 1613893) (lf 16980549845) (lf 116560715481146)) (node (lf 125906229436579) (lf 123709085524113) (lf 141304291885248) (lf 138553498501216))) (node (node (lf 647199) (lf 12148170915) (lf 9298154428528259072156) (lf 3473789)) (node (lf 47832447049751) (lf 68723570745373) (lf 9224444023324234498218) (lf 98967589650476)) (node (lf 6375596059) (lf 8486466157489704943750) (lf 8389615675) (lf 15436611648)) (node (lf 15503646887) (lf 1531274456545771588) (lf 3326231) (lf 15503646887)))) (node (node (node (lf 1597587) (lf 837765199746654370) (lf 9076798002144061571222) (lf 3195205)) (node (lf 11879587985) (lf 134152566636692) (lf 1585320401457250336) (lf 1597575)) (node (lf 119307817394327) (lf 105015911309487) (lf 909421) (lf 13423247412)) (node (lf 123705863954585) (lf 1053962173398220994) (lf 1711436585126035516) (lf 14228717652))) (node (node (lf 581639) (lf 7449600047) (lf 14967087323) (lf 3408215)) (node (lf 29139004497941) (lf 532533) (lf 15504023779) (lf 94568200896536)) (node (lf 102814874558611) (lf 106115624206496) (lf 2056439) (lf 13893025846)) (node (lf 12013838499) (lf 647239) (lf 141304358887615) (lf 17047347326))) (node (node (lf 24740957921293) (lf 106114751783085) (lf 121510733455517) (lf 3482023)) (node (lf 99516339626117) (lf 33539064504365) (lf 1108016365720617126) (lf 94568469331996)) (node (lf 88521223397525) (lf 117111478853765) (lf 16443416757) (lf 15436562490)) (node (lf 12148056197) (lf 1728595) (lf 3227907) (lf 17047519358))) (node (node (lf 1302673) (lf 12282388627) (lf 69825498701911) (lf 3383707)) (node (lf 118207768879251) (lf 69823350956079) (lf 130307900350637) (lf 13087637548)) (node (lf 10805829783) (lf 972888033719779464) (lf 8255135803) (lf 1695811)) (node (lf 11208532105) (lf 121510599237829) (lf 3211553) (lf 11208532105)))) (node (node (node (lf 4630683653) (lf 90673421238059478307651596) (lf 119311441764505) (lf 3342663)) (node (lf 3422773267) (lf 4228309015) (lf 123710025212065) (lf 1695879)) (node (lf 972865490711134356) (lf 140200551866527) (lf 663601) (lf 117659824472116)) (node (lf 123705863938201) (lf 100344827939109294114897932) (lf 1153060609606975724) (lf 1884360))) (node (node (lf 1630343) (lf 16040468655) (lf 9224371956933029675162) (lf 3211615)) (node (lf 86321931657363) (lf 94905178124558541550665770) (lf 15504007331) (lf 105563317338136)) (node (lf 120409073868947) (lf 140750441808032) (lf 2056419) (lf 15302311990)) (node (lf 1351717) (lf 1695943) (lf 9445881521099733975230) (lf 15436775508))) (node (node (lf 95117487743109) (lf 106114751766673) (lf 123709890863261) (lf 3252619)) (node (lf 6641530511650192507012) (lf 35738221977645) (lf 7181459499) (lf 105563585773596)) (node (lf 121506572181645) (lf 7822338331541218279556) (lf 16577781975) (lf 13087801408)) (node (lf 125906229502117) (lf 14430150867) (lf 3449251) (lf 125906229502117))) (node (node (lf 1433759) (lf 1482805) (lf 123710025195735) (lf 3539327)) (node (lf 100615985488019) (lf 69823216705567) (lf 139104127393965) (lf 116559775957036)) (node (lf 12819095707) (lf 745551) (lf 16980598971) (lf 14362001475)) (node (lf 11812520100) (lf 9003002018649834406036) (lf 3375405) (lf 11812520100))))) (node (node (node (node (lf 1106053) (lf 32438613270563) (lf 1540282755446358086) (lf 3359035)) (node (lf 9731940489) (lf 11363464594523139899412) (lf 140202699612319) (lf 12080021511)) (node (lf 1253401) (lf 106115691405471) (lf 8523735147) (lf 138550008840236)) (node (lf 1318945) (lf 1794253) (lf 16846119099) (lf 1867971))) (node (node (lf 10000375941) (lf 130303739076749) (lf 123709622493337) (lf 3490125)) (node (lf 10403111059) (lf 1107989974220161190) (lf 141302345474209) (lf 1867783)) (node (lf 32437673631771) (lf 9371806279240076607646) (lf 679987) (lf 139650057355316)) (node (lf 123708011454617) (lf 14832738501) (lf 2089087) (lf 15033172047))) (node (node (lf 13490004101) (lf 16040452263) (lf 53332555767837) (lf 3440993)) (node (lf 117110136283283) (lf 1126004372998078634) (lf 1099004218327990436) (lf 116558433779736)) (node (lf 1286173) (lf 1630403) (lf 1728691) (lf 13087752250)) (node (lf 12148056227) (lf 5436448785) (lf 141304358772929) (lf 138552827412566))) (node (node (lf 918828891648401540) (lf 3959840803) (lf 139103053652125) (lf 3391869)) (node (lf 7822230220957885309060) (lf 68723839311901) (lf 16040943843) (lf 15302098972)) (node (lf 990878240020267148) (lf 127008023060679) (lf 8523849851) (lf 117660629778496)) (node (lf 15503515811) (lf 14698569875) (lf 3244303) (lf 15503515811)))) (node (node (node (lf 1204359) (lf 102815948431523) (lf 122610110881943) (lf 3506497)) (node (lf 10805715081) (lf 134152566751380) (lf 1843297) (lf 12483354682)) (node (lf 88520954929301) (lf 140200686117047) (lf 140203773452463) (lf 105565196386356)) (node (lf 88521357631641) (lf 1794243) (lf 1711436586065690684) (lf 17047249022))) (node (node (lf 13221798021) (lf 1062944631225090188) (lf 1794139) (lf 3473749)) (node (lf 7748434236364146507923) (lf 450613) (lf 9445746397715736690848) (lf 16912539772)) (node (lf 10404368998033204142098) (lf 4362575905) (lf 2007267) (lf 13087719478)) (node (lf 2885984291) (lf 14832738445) (lf 1720444884831944766) (lf 1884239))) (node (node (lf 13490135177) (lf 4362477613) (lf 123709890978005) (lf 3285391)) (node (lf 99516071190661) (lf 35738222026805) (lf 1108016365720846502) (lf 15436283928)) (node (lf 51131384569877) (lf 1459208065340948484) (lf 16980549813) (lf 117660227125306)) (node (lf 12148121765) (lf 1008921229322191048) (lf 141304291655872) (lf 139653010145376))) (node (node (lf 647215) (lf 12148170899) (lf 9298167940976408625308) (lf 3506557)) (node (lf 84022336846697872777953286) (lf 1564735) (lf 1941613) (lf 100067101294636)) (node (lf 4228112407) (lf 110514274869385) (lf 8523833451) (lf 138551351017536)) (node (lf 127005875298467) (lf 1531274456545771540) (lf 3195163) (lf 127005875298467)))) (node (node (node (lf 1597603) (lf 1053937981860438178) (lf 9076770979996205891734) (lf 3162439)) (node (lf 14027202705) (lf 1499191) (lf 1585320401323032608) (lf 1638535)) (node (lf 119307280507017) (lf 105015911309471) (lf 7449976913) (lf 12080242740)) (node (lf 123708011454623) (lf 1679437) (lf 139105067180253) (lf 14362935382))) (node (node (lf 1122439) (lf 11879702699) (lf 14832853203) (lf 3424599)) (node (lf 46732801155093) (lf 434201) (lf 15772459235) (lf 98966247473176)) (node (lf 120407060603027) (lf 140750441922736) (lf 2023651) (lf 116560447045686)) (node (lf 11476983971) (lf 778319) (lf 140203773386943) (lf 117661971955796))) (node (node (lf 24740957888517) (lf 12953460911) (lf 139103053766813) (lf 3359091)) (node (lf 117108525670533) (lf 68723570860085) (lf 1925227) (lf 98966515908636)) (node (lf 121506572230805) (lf 125907571875973) (lf 17114783975) (lf 138550948364346)) (node (lf 15369412773) (lf 5839167571) (lf 3252619) (lf 16913318012))) (node (node (lf 1433745) (lf 12550824099) (lf 53332690001951) (lf 3408255)) (node (lf 100615985504407) (lf 69823350956063) (lf 139104127590605) (lf 13423181868)) (node (lf 12819112095) (lf 972891882211819656) (lf 17114833147) (lf 1597519)) (node (lf 11879637129) (lf 121510599237781) (lf 3178789) (lf 11879637129)))) (node (node (node (lf 4630814725) (lf 90673421238059478307602444) (lf 123709622509769) (lf 3162443)) (node (lf 10134659219) (lf 105015642841255) (lf 123709890961617) (lf 14228185172)) (node (lf 972861642219094152) (lf 140200551833775) (lf 1657385143260282928) (lf 123157382692916)) (node (lf 106113677893777) (lf 14027432133) (lf 1153060609606975708) (lf 16913072252))) (node (node (lf 84122371432581) (lf 11745452199) (lf 1810525) (lf 3277151)) (node (lf 99516071190675) (lf 94905178124558541550665754) (lf 15772442787) (lf 13087473688)) (node (lf 837756402579759250) (lf 565315) (lf 2056403) (lf 15436529718)) (node (lf 29140078338083) (lf 1827023) (lf 9445881521099197104318) (lf 138552693194836))) (node (node (lf 95118293082253) (lf 12953460881) (lf 139103322218653) (lf 3449251)) (node (lf 7822122132367603810436) (lf 35738221977629) (lf 109412288176133265261609002) (lf 13087506460)) (node (lf 720662262378037388) (lf 8412634141899923931268) (lf 16577781943) (lf 13423345728)) (node (lf 125905692565637) (lf 14698586323) (lf 3514795) (lf 125905692565637))) (node (node (lf 1695903) (lf 3557187605) (lf 140202833862875) (lf 10201653272)) (node (lf 118209782145171) (lf 69823216672815) (lf 1135037413930598604) (lf 117659287601196)) (node (lf 14966579355) (lf 876623) (lf 17114816747) (lf 14362894422)) (node (lf 11141415048) (lf 9002984002601856041108) (lf 3522861) (lf 11141415048))))) (node (node (node (node (lf 1204357) (lf 58827831877675) (lf 1540282755446358038) (lf 3522875)) (node (lf 10805715085) (lf 134702322458773) (lf 140202699579551) (lf 12080701492)) (node (lf 1677910037) (lf 140200686117051) (lf 8523735087) (lf 139649520484396)) (node (lf 53328528777233) (lf 1925325) (lf 2072701) (lf 1884227))) (node (node (lf 13221601413) (lf 792728653582860428) (lf 119311307448473) (lf 3375445)) (node (lf 12013723795) (lf 1107989974220161174) (lf 8302034753247350751392) (lf 1867911)) (node (lf 32437539397651) (lf 1581121) (lf 1666398938913718322) (lf 102266795671606)) (node (lf 123708011454609) (lf 15906480325) (lf 69827243663423) (lf 15034081376))) (node (node (lf 10268844169) (lf 16040583343) (lf 68725987057693) (lf 3490145)) (node (lf 86321931657349) (lf 1126004372998078618) (lf 1099008066820014244) (lf 117657945423896)) (node (lf 18143888187405) (lf 1728707) (lf 9224480056518695862450) (lf 13423296570)) (node (lf 15369281699) (lf 6510223377) (lf 141304224555201) (lf 15302656096))) (node (node (lf 918828892453707908) (lf 12282405043) (lf 9298167940976811344076) (lf 3416479)) (node (lf 1237015) (lf 68723570810925) (lf 16846282987) (lf 15436316700)) (node (lf 990879889489035404) (lf 7896134315035445444742) (lf 8389615723) (lf 123158187999296)) (node (lf 12282355879) (lf 8043744303020015894674) (lf 3260687) (lf 12282355879)))) (node (node (node (lf 1335431) (lf 129205167038635) (lf 9076798002144061571270) (lf 3547567)) (node (lf 11879456905) (lf 1098977826827436180) (lf 1585320401457348688) (lf 12885426183)) (node (lf 84122774184073) (lf 140200686117039) (lf 1076488969238724782) (lf 12080144436)) (node (lf 106113677910173) (lf 1925315) (lf 1711436586065559612) (lf 1638479))) (node (node (lf 7231862348606289805445) (lf 1062946280693858444) (lf 6376087579) (lf 3490133)) (node (lf 1220629) (lf 532535) (lf 9445746396616225063072) (lf 17046757502)) (node (lf 102815008792731) (lf 11806208975238779502624) (lf 2007251) (lf 13423263798)) (node (lf 11208532131) (lf 15906480269) (lf 1720444884026638398) (lf 1884367))) (node (node (lf 7379382255801213173892) (lf 3288702993) (lf 123709890977949) (lf 3408241)) (node (lf 117108257235077) (lf 35738222026797) (lf 1071983720075411622) (lf 138548666662936)) (node (lf 85837127663781805736280084) (lf 125907840344261) (lf 16443547861) (lf 123157785346106)) (node (lf 11611185285) (lf 941365585509941392) (lf 141304157438144) (lf 1884388))) (node (node (lf 9961593105864873607174) (lf 12550856883) (lf 1826911) (lf 3539325)) (node (lf 87421443301523) (lf 69823350956091) (lf 8389500973) (lf 102266124582956)) (node (lf 6375596055) (lf 972891882211819716) (lf 8523833435) (lf 139650862661696)) (node (lf 127005875364007) (lf 12544200348022960848916) (lf 3522845) (lf 127005875364007)))) (node (node (node (lf 873787397950718084) (lf 1053944579064422562) (lf 9076798002144061472918) (lf 3211591)) (node (lf 7674638256168252833928) (lf 4228309043) (lf 123710025212121) (lf 1695751)) (node (lf 119307817394313) (lf 140200551866551) (lf 909393) (lf 13893009460)) (node (lf 88521223381137) (lf 5436448837) (lf 141304224653533) (lf 15034024032))) (node (node (lf 1237127) (lf 11879702695) (lf 14832853147) (lf 3490135)) (node (lf 46732801187861) (lf 532505) (lf 15369789603) (lf 100065759117336)) (node (lf 120409073885339) (lf 140750441922720) (lf 2023635) (lf 117659958689846)) (node (lf 12013887651) (lf 909391) (lf 9445881521099734106334) (lf 123159530176596))) (node (node (lf 42334217805837) (lf 12953460909) (lf 139103322218709) (lf 3391859)) (node (lf 117110136348821) (lf 68723570860077) (lf 7449960547) (lf 100066027552796)) (node (lf 121506572230797) (lf 125908377247941) (lf 17114783959) (lf 139650460008506)) (node (lf 15369281669) (lf 6107603027) (lf 3326211) (lf 17047535742))) (node (node (lf 1302663) (lf 12550824083) (lf 69825498701855) (lf 3441023)) (node (lf 118208171548823) (lf 69823216705591) (lf 139104127590573) (lf 11543371820)) (node (lf 14966595743) (lf 972891882211803272) (lf 16980599019) (lf 1695939)) (node (lf 11879620745) (lf 9003002018649834406084) (lf 3195179) (lf 11879620745)))) (node (node (node (lf 10000343173) (lf 97318390292645) (lf 123709622509721) (lf 3195211)) (node (lf 10403094675) (lf 105015642742935) (lf 141302345474265) (lf 14362402902)) (node (lf 972865490711134344) (lf 140200551833759) (lf 1007699) (lf 15302295604)) (node (lf 123708011454621) (lf 14832771277) (lf 1153060609606910172) (lf 17047289982))) (node (node (lf 9731907717) (lf 12819226795) (lf 53332555817045) (lf 3342687)) (node (lf 117108257235091) (lf 94905178124557991190806554) (lf 1099008066820260036) (lf 13423018008)) (node (lf 981871590655615122) (lf 581699) (lf 2056371) (lf 138550679928886)) (node (lf 29140078338053) (lf 1958095) (lf 9445881518900173848766) (lf 123159664394326))) (node (node (lf 95118293049477) (lf 864788446912544912) (lf 139103053717709) (lf 3187075)) (node (lf 7822230220957885309074) (lf 68723839311925) (lf 16040960235) (lf 13423050780)) (node (lf 8117288054694580748428) (lf 8412670172895966150788) (lf 16577650871) (lf 12885549120)) (node (lf 125906229436549) (lf 14295916691) (lf 3547567) (lf 125906229436549))) (node (node (lf 927837191354318982) (lf 4094074917) (lf 123710025162911) (lf 10470088732)) (node (lf 118209782210711) (lf 69823216672799) (lf 1067481769849749676) (lf 123156845821996)) (node (lf 12819095703) (lf 12175328519692063703106) (lf 17114816731) (lf 15033172035)) (node (lf 11812520072) (lf 9003002017000365523092) (lf 3424565) (lf 11812520072))))))
set_option maxRecDepth 524288 in
private def p2366294 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c3c087c9125b07ac25982a50556134440780f906ce233e02288ce925707ac44a492989de23f2493c4e904290f2602e8925002e00fc0e78097044e0f241078392924b070c1068226924708340dc4921809607fa48fc26105aa0a1248dc2b50402013435d48bb8a5214b445d46518aca16b2317c05d032e059a05ac0b5016e062a316c11f02420274081431b86361da42a8870d055a0ad439486bb0eba1dac314c1eb0b9f01340ff4567855a1ca218dc7670b0e1da42a785cf0ec60f54221831b123618a42b3848e8c5314a429686410ce618c4202836109961daa18dc23b0a0609243b4854f0ec6110c1ea85510e1a14ac294852d0d221d842b3862d09da13bc37881d104b2130c03f834b07d618a431786670c92190c336848f10e611bc23987430ede0c6c2dd462d8886147432886530cd618b42c982811205159e3b4854f0ec6110c1ea85510e1a14a4298852d0ebe1d641e185190ace199c31982ad0ed61ca40f582a909a2039c1b08408923b22d4247849102d20f1c1a685f38316184c33085f2923714ac294846f08e616dc3b74919809a0dda48bc415082e0f8424449158ad6188e223858e86ff188c1bf491384d20a42488c46307f5243e228843a90a30aa4153824310a1243615182a703e614a4147490b920617fc2c748d98b062362439c2d510e510062a9828f0a8a0ff21fcc3f90a5e1002484c04d03320484483c88f018e02ec00b4905809a0dca481c44307d924061b288c5099612e41c948ff8a3e0fb2476c55111d923f62c888fb8bfe0fb2410c1e3104123e612d825300fd23de2f1806e91eb034414648f381ae0a32478c4f511cd23be0f582a491db075414548eb81fa0aa2310c62106fd23a607c841491cf0d3c25f42db8aea1e343d982db11ce13d43e948e78aea1f4c2ba878d0f660b6c473834f0f3d239e29d852b097d2396078801691c713d426048e183c60a9246fc355098922fe25988be91bb23240eb81fd098213141d3802306b51fe60c987f8915b03e41544895896622b2149c56b05ee22542c64289851214c414948cb88a2232a46dc6730c6123661378301058d235e1d584e3072523560d0825d0671234e2a888d184d20a2a467c1d703f923360bb809300fd07260ee81c9002d232e1ee83fe9193153c0eb83590989231e07b8412918b11ec1f0840e918703d403f480190021812460c3dd07ed22fe0e384c0917b12d425f48bb83d6134230ec0cf07f915a6049823b00fd159e31486650b16147c2b4856707da0fac1bf80b9069a187432f8610917315942c647f184c20b5414287f10b1922de26f8511048e0904162417d82fa10e424448b587aa101a44fc57105750fbe22183ee90e306640cd87668bb7091411d81fe87df176c14285210a4a163c1f785ff8cd2177632e862a8bb717fc30085db0bba19a431788708b47095c44f459f8b3e14ac2d148ab915601fc0978315058d22ae10588aa91670954199824303fd22c61a884be915f21ac145481f8b86207a30fc61f06fd22b61b2855b09a122ae18982c491530c5403f48a78f960b8c37f48a583aa0a3a451c2ad0e6d0c6618c831b00fd22862bd85810b91203e138880e913f070c0fc489d841a0b2a42dc30310b5226e23985ac910705c416382cb02ea220a44cc25100fd225e2a083fa85b715dc2bc8392859b0b6c16686ee912b16b4449c8130cc52246187831100fd223e0ff81af0401223618082a69117078c154488983ce01fa443c1d10401221613b8275002d220e11f807e9103071c0fe487f89ee130243ec3510966131243dc1eb03f921e62a6828a90ef17bc1b98375069e0f4243ac1e3002d21ce2b5858e90e30fbc28f858e90df07ac366486d8aa21b2a435c1d50d9521a62a783510989219e0f18271055121960e8876890c70c342ac85b890c3005c42fc343068a0dca42ec33b06660c342e44063844e08a41d7806290b70c1403f484f83ce213c18488598a720aaa42bc01710ab078c13882a290a708e4428c17500fd213e18482a2909b09540f381fe8bdf0ee41dd83748bbf177c2f7484b84aa01fa424c1c50515211e135828a908b0dd41b9839d06bd20ce2a78541096e20cc1fe484386ca0dd2420c557082520fe33085ec907b1534146483b84da02f4146481b903618a241cc427017e047241bc1cd0e0120d61a883728ef31de400b4833817e005a418c7450d1a005a417c769034a1f1a416c429034a047a415c0d1084e0472414c54d0aa61ef2413c1d503f920964098640904701bc1bf85e30cc2187a410c2a5055205fc080481f8aea166a323c6490c8d207624886651037199c321481987b6105240bc26d018a0a3240ac44503121242409c6730ce1204625984cc836706cc407c273002d203613381eb054a134426984b9048e1442405c407101319dc31ac65d0c69201e09982ca900b116c22783929007177c30146558a4e163c32a88018ce6198a3ffc0bf07be0fea3fec4490b1d1fee0dd82008ff3068c03f47f78caa149a3fac12f058d17a600c80028bb301bc2ec85e88fe706540d3807e8fe31f8c33447ef8bba18ba3f6c22f045606c410b47eb8cce19921f2c3e50a8d175600185d50ba51fa633386288fcf000c1bf85d30cb618823f2c39108d51f8e2ed85fe8fc30b0411547df8afa15fc1c947dd871e005a3edc35107ed1f6634582af0d21) (ReplayFast.packedGroup 6 0x149413e83ec8733075c1428017015e06ca1bac2a7054a03d444441b381e2046205cc199034a11a201ec03d056a10f405c879b03660b9c27785930cc619cc33882ad0f321e7c3c886bf0d2a1cbc3b88795096615942af81eb125a133417685030b5506ce20182ad0f321e4434a872f0ee212cc0f5855d06ce134205cc43d05ce13bc2c986690cba18ac337860f0bfa199433386430cc619cc3388631007a0ad410c83e90b0e0dd4234893b127210240d983d507da0fac15680af01720a0c1a583ef086a1d04368804d073110d62b28473083b16a428b848e87330cf40a281eb0aba07fc124821d07322474239876f0f661abc3e98199109a0974496811902fe01fa1f7c6c90d4621c43e38739009a12cc261886f023106ce21e82b50b0e0fa41ba803d08d2102420e893b009a10d43b287a30d3e228c0cc81eb0aba21340ff81fd0f8209740eb81b307de01fc0bf82a8886b10842ad83650946119c21a8433081d107615686c70d6e07ac44a86ca88131024366841d03321daa20ec2ad0e7a1f0c07c8421009a047a204c2e709de164c334865d0c56198c339863107aa0fb43e480af0ed61b343eb819908e6013408c80e7080d0dd601e82b5081212743b582b5007a102424e843d05ce13bc2c9804d0d221d843ad84290cd2197431583750eca0f542b383ed03d61574057876903fe048449682390ff10dd6214855b06ca2314251837512020e4c24c83cb0a16251420b4409887a1b4420486c70d9a107436186bd0ab60d9446284a312020e4c27284d103d6250a251c3a5073e0dba204c2e709de164c2b286630ce619c431883d5055a1b2c35b86cd096615740f584cd09a2140c1b085ab08120bb407382aa893b10f417384ef0b2619a432e862b07d20694214849d09460f541f680af0b7b013409044a3887a0b9c2778593034a10a42de85b50cde183c30182190b0e09ec0268121023e027425187e501c600ac0148377073e140426387c08947013421481a5023e048404e80af0efa116c2278155018e0e4c00b82ad0e6e078c46c874d123e06ec0fe449d885216f4251849c8b7b01342f745b5806e00d441644a38852013442f449d887a0b9c27785930cca199c32786630ce619c401e82ad009a20b407c81a5085213bc3a08565093a16ac251851d0e7a0f0442144a385da0924199449d8a061cf42ad836512020e941b9449b86160c2403f449786860d141b7403d807a0ad424e85590946125c35d867d0d860c3424d85bb0a7e0a940f387f3066d126e24d84810672143e12e884a892f16d40d2830d11aa0ce412a850f0932125c49e450f8ab216f42dd83bf0a7e139c15281eb0a1d21d62ac80470082203c49982a7054a03c443a4933863a0c7c03f45b58d221d843ad855904321da43b5875d096607ac496804d085224dc26681ff0ff216d412f84ad879612b2251c5c509461aea316c0f9023d128e34887610eb615643b4876b096607ac49685b30999127601e849d0b8a159a24ec03d056a24cc4a18567093a128c4a38567126a250403980470c5925061dc8940928f128c236839f09460ee419d83cf04aa01344168037128b03dc03f4933856a24cc4a1c2ad0d6d24ce01e8567034a24cc12e8255127a10a434a8941055a1cca4a0c891066d24fe156872e927b12b41de848100fe24d601b8035023d24ce0d2833a8b7f011c04b45bd8b7e14cc2de47e5870e1f92437c1c703ae239201ec58707d224ec23482b5087a00f435d876905ce13bc2c986630ce6181434887610ed61d742aa84b3009a24dc1568729125a07ac1768317063e07f426681ff0e8601fc0dd856904c215ac3f882bd011202bc091815c807b161c1f48219127224ec21e82b505ce00f427785930cd2197431582ad0d6e0c342ac86cb0cfa24ac1f5834b098e075c0d9886f054924ae1ea86c70d9a24ac35f403d8b0e0fa410c8939087a0b9c01e81bb1266131c1a584ef0b2619a432e862b05060fc2263c4c70a5a130a499c1bb016a1f3c0f58799125f01340fe403d807a02d418685590f9e1a9c3d5879903d60134155884d03fe03d412e807e90ef0f5420440b5855a1cea01ec43d05ce24bc156858707d211a40cc893b12661a2439587310e661a2c27785930cc6199433486730cce197431886430c561cf42aa84b3126e00f40e381d7002e02ec43b834b0e5e013408c80e701de03cc03f873701020f5445a8409120611d41b0836306e218541e0865f016a1252499c92f0b0e0fa42348199043224e449d830d0ab20fbc01e852d0a8612dc153803701f203c400b80c7098e008c49a43ef8b0e0fa410c8939127611a41f782a7054a00dc07881af126502d62f880b487df150c29883ef006e12fc016880e92770e0c1c6846687df0aac01c880f018e008408c403d8b0e0fa410c8939007a0e94261403d887a0b9c156858707d211a40cc82191272119c1c8838d071215fc21984c306960fbc05784c106960fa4298852910ee0c3415382a50b8200dc07c80f101ea091403f850f03da005c01e893586aa10ac09048778d1613bc2c986690cba18ac1f583d50e6e1cf449a872f009a10841b2887692730eac280839108cd24de0f4850d099924d612e80470232080444780f31267075c00b492f856a1d9c49786c8926312cc265446d84ba0cea234c46d070a11a2497c2ad0e720c342ac87c70f4e)) (q (ReplayFast.packedGroup 6 0x180c499807f057a0aec48f876f01ea049c0d685ab0a0e141410480630ed50c5616082390ace1a443b080010b0e0c543b382b50d760964499807f0ed2172c0c181d1095212ac21483cf07420e742634315804a1d0c16a856b04c20b0411c82ed0d221d843ac868f0432000422188730cc619bc33486730c1e197412c86050c0618ac03f82bb02f607060e080af02c1009616082390ace1a443b0831500490e6615a86ba8663017400c816702c600a409980e08583219448d875c8383110c48f890307e206b41ec801d000607042e8865f0be908ae2d585170929055e0f5876a8173074426340818ce61fda038c20d0589016e02e862f045602ec06385e6807b160c162402584b201fa00cc1630582089a000c3e90b0e00f403880190de21bcc34186f9000211a4012805b056a1acc05c8081093e097412a815700fe203c07a816b8082047a040c03d00e20064378802500b602020abc6f10df21a0c12e815706e9016e37c868304ba126a012c0010da60ba42c383e908d21be4341843d00b6171425084a5093e1c1c2b2858f0cd219743158399004a126c19941578aba1c0a012c0470b7e04841d6802500cd016e1f4858702d602e419d400182d6055c2048331087a051400086f90d061bcc12e825500b601fc05d80c701ea215a204c16b087a051400083e90b0e119a0abc15702d70ad43594157887a0514000808187d2161c05c833680b7097412a807f01ea046402081f5101e0a8a000c6f90d061bdc34082ed061a0c0424d87070dde02042b2826105aa21cc33186730c0a19c444f82bd0b56194426c823102d610bc03785e30cc217b42fb812d0002082200cc07102ae006412b805a81ff157c07f82a6812f14fc2dd405b80b6025c2c383e908d20ccc2528334812f0c04186858707d2025c3f28469087a11ac334865d0c560e6615a86b1016e08a61f6892b0d95016e2c383e901720ccc13d83e90b0e02e4114809700b6126a114c00d006e001401a80e30231016e180849d061a161c1f480b9012e1f94234827b008e016c235866f0c1e180c3a382610731006615a86bb00e20064114415b8ab2157c3b787650aca0f540acc8fb0b1d006600c823905da055c36d80b705d21a443ac875b0d1e161c1f480970fca11a4038803d04b224cc03f876f062a05fc2b2874308d60984331866f0ce6183c30286710c060aec15e85ab123e049c28384d9035a1dac104855d00c707ac2fc82a90cb6203c2e985e880330ad435d81590e8615ac130858702ae0bb436d80b705d21a443ac868f07d2025c038803d087a056c499876f10e6198c33786730c1e1814338860305760af42d5891f040606b426c8231024e06ec10480630bf200642ea415b808e221c3b4415982ae1a442c383e9012e01c41378313062a01fc15a86bb0d221d6c023876b0aba07ac0fc82a90386073c472415780e205640ab825702b50e7e07c841082b7067c199819f087a0bb415a833b0942127c1e482610ad60b5443986630ce6181415e82bb0246080c204805d02b60e7c0908035093601343c844098ad605741158227015e13b40dd87f087930c043a4868d0d72102424d439f8d8619f424d415780e2055c0c6c2b504521aea0abc15702b21d843ad88050d2201c421e82ed056a1aec12c89330b6a1dbc3a18565031a224c439415782b201c415a86bb02ae08a634887610eb617820c6c5ab0a061dac2ae81eb097213320abc2ed03361d843ad88050d22113c22d843d04521d0c130856b05aa21cc33186730c0a0aec10181570ede156449987df00ba16fc11584a10932137c2db41578eb61d8440282ed031a055a114c19b04de160c10785b5100e0f220abc5650ec21d6c4028691087a055c3a1826105aa21cc33186730c0a19c415e82bb0b56048c1018503045608a40ad805f0386203c00b80f1015a150429e84ea831b13cc3b44159831a095c0c6807107d2161c15a81590cfa02e442e4159831a161c1f484c3127601c41cf8333066a05640ce818f0b9201fc2ac81e7054a14fc40781cf045e089c46b8241086617021cfc58707d2130c186849b033a0e7a0c6c58707d2130c49d80710d220ad435d876b0aba07ac2f7825104b201fc0c680f50552203c2f8c0c7008204622f7c1eb0ed207440fd45b584de16d22f3c20d002d17863b587690aba24b22dac8ab0a660dd418988a8893b0ba416a86d8859304fc1634157900a083c2c18157045501c6038893e831701bc0c585e10cbe17c2038c03d0ace01c425182c90a15105e21489088593161c1f48429017209ec15685b50e5a095c0268121105a027420b804d04ae0b2220bc0e3039e0802208c4110a6e105a235c43d10e612743ab82e9071315942c7409787020e24235405b885202e41e58049012e017402d882d024202740714071894600f4038850b855a1bb2038c56704ae159c2c383e900e2119e05c8332886f19342f3407184ae01c421b82ad0d1510de2c383e90172130c448839f8b920cea038c58707d211a405c893b00e2096c024805d012e0e7c2338437120e0572164c0c7111e005a161c2c90a7e0b0a272c34b07820d841b844c387020e2423344a3855a0ad435b435f86860d7a24bc49706be0dda24ec745100a1b620abc05f02ae2214165443581e6104a204c05d0b7d0fbe1ea83ec87331dc434a888f040206ec1cc879884fb) (ReplayFast.packedGroup 6 0x1cb613b8133058d1c460da82148e0f073446846f984de223237bc0a70205183e29c8543099517ae2f583a50c1d07be24d82a5054e07bc46146f384ce0aa236ec27104e60d0a35ec54f06a21314296854107f91abe23985a88d5b1b5c06985d28d4b1fac2c743d782560f5a34fc6690bba0faa12dc79706ca1efa0b7c3370676096c448416982d205bc248469d8ad60b643fe469b8aba12ec0f684cc8ce70a2c144826d04d619ca34cc55103b60a2a34bc6e30182034c00b469584da174a349c4b309811a3e3d487830d4a208a346c3e10a8d1a0e02f802e8d0315443e8467f8aee15e4315467d85fe0bf447b467381a620c2338c1870929199e06080d30bad1996133828c8cc30d1c1a4854688ef0f0c220848e8863135c2d4414b82960fb21ebc3d7087e11c421842fb8ae211dc17d45078ae20be428385aa83b30764144465f87ae10fc1f642fb85f616b232ec57709e21682312c7610c4901be17982f500dd196e27a84f10c5519662b882ef113518ae38b862a82030a94154817f013a040232bc733002a002c00985d28ca702a42a3464d8ae2226a325c1df11bd192644d87368c73132c268824504510dfe21f844106fd18de03784a106c518c60bd8183087518be1ec83ec8c570054009800b0b6d189600a80130016174230fc26d01820a3230cc3c31045185626284c1074e0d6a309c5550a12132a052c179014a040a307c52b0a7a0fea304c52d112d181e180860584ae0cca01ec20d007a0052301c52b058d17f62c2843a8bf31044209855b02f917de13b8275071917d62a787da8be30eac1d383fe8bd316142f482c684a7094c12d85ef90b601fc09782c28bdb09d416545eb8a5614f41fe44d38a6215141ff44cf899e14d426945e982760e322f3c55d101917962b587f080fb01dc03e40178d46005a2f0c6ad0bc1175e33e85d68ba71a2c2e945d18d2217422dbc6870b6d178e34e87788b6b1a7c2da45a38d56168a2b4c67f0ad1149e35385268a231abc28844dd8d06137226cc69509b10f3e2bc83ce87271a6c1c944a78d32129a1a2c03b068907261dd81c883830eec0e0417d877605f2261c69b09850d8e1d9833f06c50e4e3498392802b00541c9400b80160e4a009c0130725005e3c080168bc31e2c00b45d78d7a005a2e9c72d002d17463ad80168b6f1c4400b45b58efa005a2d1c789002d15a636e80168a4f1e1400b45118f1a005a26ec6f3002d13663b8801689871ddc00b44a78eea005a1c6c38d002d0d161a28016868f0d1c00b43838706005a1a1c343002d0d261a480168007182400144a58c1217aa250c65b0c311276330861e89331984309448b8cbe1852244c60f0bf9119e3338466873719241cd44798c9218da21bc653086d10c6339843088d7196429344678cae149a21bc64b09b910c631c8430873718941cd406f8bca01ba001c5d7000510ce00588dc885f09bc4554417877e22da03ec07d110510261a4883287cf217c42243d18aaa24da1e7c3dd121d0d36026882681db00c4076433d867a0d321dac3b508f10d8e0198362879b0efc2b443c98a9e21f21c7c3bd11990dae2a588ca86d3154c40b435b86860d6a027c035009d0d9e1dc83ce86bb0ee41e8433187720f32080c0370201040e01b810283e300e40f84315877a1222184c34707cd09f61a1835c84530efc2884227877a122a0e4c34506d507061a2836682fb0d141b441438482249a012c3bd02f9006600c8025056a12740e08449016e07240a186b910e619a432e862b0451050e24e8309093a072411385650b1e19bc334860f0cba180c315827d02860a12184c1c9061221cc33786690c1e1974301862b123e050e0a181bb009a07ec0f5879a86131d143a48875040207443a842c191fe163a113c49d0eae21cc33786690c1e1974301862b0286085e026879e83930ab4251872710e619bc334860f0cba180c3158143009a1cba0e0c2ad0dae1b940e886e703d607ea0adc5c50671009600c8025055a0ccc1808303060a0c1c25187330dae01fc3a082e9089202dc02385650b1e19bc334860f0cba180c315814384fa1fec14241238ab60d9426540e186ca241202dc43700dd0066012800107d209ec00c82b509460ccc361805b06120c2c24d805d02c6059c04f814301c20e4400481cf042e089a02dc33110b50066012821900020414156833305da00641de83b90d2e1dcc39983c900b608243d340198666161c00c81c90b0e006419982ed055a0864344872b0e4e016c39c872d082e1cba02dc2d50ad6098422188730cc619bc33486730c1e197430286030c560af415d81230381006619982ad0602216c396805d0c5e016c00c80bb018e056a104c4a708521e420e4c3090616126c02e862f02c602ec0638143070a0e441c687ed002e13f40e48227036a011c2d141f58c1e181a0d6c48d0b910636339860482b716fc49281d10742005c1c784fc804b0b042b386910ec200940c681578126214a012c2c10ace1a443b08025035a1b6c1748449016e0ad40ad86bb04a2096403f80f502ae0aaa0d6c0250582159c34887610eb60ad435d825104b201fc07a85f110aa203c00b82a3017607d408c406384b22262012c2c10ace1a443b087590eb61a3c10c82ed04720c5436d82e9089202dc15a815b0d7600943a182610ad621cc331866f0ce6183c12c86050ce2))) (q (q (ReplayFast.packedGroup 6 0xa0636187ab11d60a044748896844b1eac1cf879107760ee4112439f8b4a161c0b685c908461e421c5c257003105b60b6871707031eac140c38111d505b60b6838b0f460f5447380010ec20ad4361839f0f4e145422180310bba0a041f6439f87720ef40d284aa87170ab415a87330d860e7c210879082db1e843d783bb07721eac0b6879106a2203c1e4438183aa161c1c583810a7214d434c850091cf239c157873291d70eec1df89310f5d23a62ae87ae91cf1ebc472c1eb02d90536277858c829305340a4849091bb0664199414b8292052a1cfc3bb077a0e7a44ec54d0192199227fc3d3080d11b61ef8346885f09a41d543b7819a0a221d5c55311e50dbe07882a88627085416241db8aa2076c489422d839a0a22112c35106dd07c62a687728387071c0e184fe80c711b442d81f0807b2224189807e801f08940fd40098012003c106803d076e24940ab81c300c608b409783aa876f083401e842f058500260078009113a005401e820d085e0eda46cc0c90511192616f803087570eac0b144bd8b0616041144225847608a201ec00f001222740308225007908ce0f28232885f04bc031c00f00c6249218cc56511350896106800f0012227413a806100ba005442d8319097a0edc2c1817b085e0c8c4198247044a13aa2cdc6490e710d4e1a980d507f905962cd83ab0b39021e0b08165010e019246bc2690519235627b85790b41227609b85850bee2272467c57b0cba168427a8656919b154439d48cb86060b0a356c289051609ac356481d80ca04c40b14695826e058a30cc44307e10a460e582908bdb09ac34a42118606084416244358fd21fac40e43b78b0617b211fc3e3086906e644482a5037208fc190423384ea12ec0e189228277011c08c400d801a04ea0b6c3bb077e133a018c4430aca163c33188130d5e236c1ea8473080a19b4323889b046622d40b683b70062124424780830c6d0ec61d8861890b3075c42c47458a9e1d1201ec2750079214643e88508867233c219467385b224522b9c2d70ce510462a4841087af15cc1eb413b8b0a04ea462c55f11d1230e25988e680fb01cc03e48478abe211a446c55f111919762a4865c8ccf032433346138972184a402c2691009072601d81c882fb00ec0be48b784160b12458c09d023d22ae06688a983a60a3a3c2c78510cb05cc081420f841e0b2a2f4c073008e040c08f4367873a0d9a09dc13b04ee004400383910bd2219416545358a6a14a4260404b856a012a42cc355008a0a0c263482183d615743ab40fb84ba2162025c897056e1c3438985a5020a1c7c39087170d0e07ac2ae84b3112a1334410804b04ba095424d822901f60a9426f88450a621302025c71710e2012c13985b6913313c42cd41c180760702027c08f009e07f2189c26f03ce0c4c1524897856a08de158870883e30cd419b8255031d007e004801f0fe600ac10084c5046e12cc0f8489389760794266482180222082446c3e301fa1062444c2a902fe0a920c1c1830831221e2b285a8910b0f7c4418545051d220e0e281d3068d0e961fe83fb074a09f243ec03700720aa212fc1fb011e097a43ac1fb004207fa410c271104121ce13888e0808b01141aa837090bf07ac154404b90be0a940ff804b093521c6022884983ae0802141c3a106b909fe221827f0506164c2ff890281cb062422280e48a2b110c23985650cd2191433b858b091e14543574843838a074c288477384d62122083c473020d147617b864c8217140c28e41098af6210a083c3d5020e042c084877312051fde19587f6820f110c24886410c86236c3f488b5020e0fba3b9c773116921be21e85ac90cb08fc10a485f806a00e40ff40e581ca124242ec47311b6204c45a829b113503ee139849b00fe03ec1534859809608020f6c27103da0aa2160c6010fc61fbc33482c090af11241f7485384e20d1218dc76506361db2047c1fb011e07f2059c0b701661b12425c4470fed0b7617482dd0ed9188e2b28622908f09cc47548458966075c0e3834509a1210e13482c68fbf1f7c24742a390b20a8a419c23f048606e2346c57f0aae1a32413c5510396211a412c0150026002c1c982790cc1207647f858a8557097412a849b00fe03d4155481981f2157c20d881883df15740f7481b81ea047a0b9c12102e6047240bc4b3033b152425f418f833a063a407c1f306e1063e0c7807e901b05840ae83ad00c919ce17386730aa21c2a339c2e705d61c2c36c81d50ce5202e0cc833a812f0c342ac8337066a025c1e648078a9e22c2402c26b04da20c22d6c5ad104a12423fec1810205025e0b98177012d1fee1ea844312151fde40e858e8fe7007c01481fc81cb039432147f181ce061408f4097812e0a9a208c5a10a76130207fc411082a245c2a2818301fd1fb60e688788fcb0a9415482ed01ce202c2d747df90360faa3c5c56d0f151f6e1ea84048f1b0f6c1fb478b8ade208a3c4c0c905191e1606783fd004604723c1c45107f51e062b785a88efb0d4c30e4619878e18623bcc36108151dde2bc84510b3903963f483ec81bf037c00380e488db0674236477587aa0fb420287738fd218ca3b8c0c501b220c23adc1d3038a20c23acc1d30fb91d16147840104da09ac3a24757896613423a6c1d505111d2621383fc8e8b0d641a14711847a1c42038c27500e1) (ReplayFast.packedGroup 6 0x1b542d486411029055601281830aba01dc41a86090aba01dc0f5852d0a6214ac2668889054a091c03f8321008e065c090841704520ef42748155059518260f5855d0fca032c23180790c1215142668889054a091c03f80470c211f96159871b0e3211cc1ea871f03d615743fc88110a061f9241ac1eb0aba03e407f884711ce219c0b583448773013441a42a38f9e0dcc0d483550b4501e6065891080eb0ee403a82a280ef00dc01c807700f205b41dc8320913b03c405d811c81ff03e407f488d817a1ebe066834482fb157c07c80ff10fa04740be80430f5d21f62af80f9011b047408d808d0b910b7616e8622848715ec2a5854682eb15143d788c4822b15242624025822a00943eb407582ea01d41904111838a074c00b40e58aa21f1a012c025022a1f22012c1150ed6090c08a802501ce03e407881110f36109c07287c310fa11cc45a88db0c82205437340e5913a1f0c072887d851203f60e281d30bc5039623988b50c6a19dc1a087d4804b090c08a8025120a109c02687c308e61eec07e80e50dce23ec3ea44198aca212a1a0c651065200c2072c54d0cca1dcc05780bd019a15a42f183d501c903f613380c90f12046429480fc804b099c08a855f08361084433887d054e05f4012834108de1064446852f11060d1c483c0cd051d0d0617687bb0dce062422285ad0aca15c43ea83410ea5009613380c90049090e08a82430ed5241608a879a9203011c0cb811891f70b9401848eb85661b523d9c16d0f660a8a121c11503070acc390402581f2157c43e82a7055223ac01281e3048604640208047068e060c03f48f5829612423bdc1df0396005a326c55311e90d062a68267051a0a2c08886f3035e193219fc33f06821dec239840491f30acc38d4049806a01220e7c45502c104562ae81cf04ce21f40f586f3054a03c408888a9099a091c1148115038a1d6208ac55d03d61bcc08a887a915314b425d88a9069123de1a488f3848e1332428c56508e6212e0c482e510951d0e23988b48c9b1534133887d0af6199405e80cd0cc112c63e881cb03be1782104c44504110eee3b2847303d6157446d881303f2147c2b8840707761d0a0e7c1cf0ece1dbc38681eb0aba0efc3b2864d0e8609842b881f90cea19e423c875d084e1d8c1ea863708ce0d8425884d08c9b073c0f5855d04de0ee443e803d01e2023c4228768877f10843ae41cf839e0acc38e41cf839e0acc39286d503121934385857105de0efc38d84730b5a111416687188c9b07ac2ae83b9022a214443d41cf85661c9416681cf077e1c6c0f5855d08561c6402685a910f607fc305824910a21c2c177864d065e039c0c282a903da0464139888b818e16da428c1eb0aba0ee40788659908a1c7a1dfc4210e25073e0e782cd884e1c4a0e7c1cf0e3611cc0f5855d08561c64026887b03fe16a4320832d092210f41df82cd03a21c7a1dfc26f077223ac43e803d02220efa2d4c47311b6204c45a865901ce0ee438541cf83d6157407c884711ce0ee40f682cd039e16da0fcc47303d6157444d85a905da140c15285430999073e0e78005018e010442881f88c6f11cc3ed43b3876618da167c0cb111507b62ae81ec859b0b3438582cf0dd51936239864d101222d2475c11301f9222e05d80c70bc503f60cb85c8804b0f8c07e80ad004a2232230c45308c218aa0dcc1eb04ce12ec0e281b8804300840168370903303e420d881902fa013441c811d019e1ebc44585a28ff314c42a181eb08661fe2474c02b0989025e186816d012d18762a7861c90a707ac42987570f5e0aa2473c1eb054518761ac861c855707ac15548e583d60aac0ff4891815e0462440c1a1032201fa011c023074921fe07c86f88d07031c34148758a92074443f4863869e131242dc11b024203dc023807e8353078c440405983ae0164017407580ea06a2024c04900fd18460cb812089170d8c245861090a701040f582a3055220943f9885182ae04620b5c04102d604740ab802903f11a7e34f8388812f170c2ba8096904b150c0f584d110ea1eba407c4b311921fe42a347a388be1e8a3fcc1eb0f5e1d5a3d9c1e700fd1ec61f185468f5f09cc42947ab8a9205923d3c00b002600542da47a38026002c00a80168f43004c00a85a286af0d641ab8393002600541a147918026005400585a28ec312dc2a34733806e00ec20a4097812e218a0b6c03700720a8a031c16d00c500f60b6803c801305b4004450f82da143a155c16d05551c5e0b6882481ff05b407f418f82da063a0b7c16d02dd07be0b681ee801705b4005401382da004a361c16d11f1094e0b682528bdf05b42f7401582da005224dc16d0935055e0b681568ce305b449945e782da22421bac16d06e917260b688508b3f05b43fc453582da216a28ac16d0bcd01fe0b6807e85bf1f5416f876a85bb0b7437482df0db5130e42281fa89570fdc01583fa886f12cc4228433009d0256259865d0c710246048809503fd0efe0448166877b17342cf43bb81ce0ee613782a882db1ebc472816c873f099c47643818a0a10da140c3c70ce108261ea80b707d905b6399816d0f62082415687170a9a07c441d84c3044b074c1db42098e660ac4361416d8f5e05b43d985550f560eec1df893082db239c3b0858707720ef42d2816d0b920a040d283810e2e08943d080010411)) (q (ReplayFast.packedGroup 6 0x1836214879883470dd402381a3024118262b284490b1e19a42ee826705da02bc06680bd07de18242af855d0f85182615380f910e616d227fc55d11dd085e03882ef0d720bc435b821905da21ac0bcc26905160a24294852b054e0a9416382c5013a05e40f187110cce0e4409f407185e20bbc17685a5064e13fc30480ff0dda1c1c0e68071042e0a22304c2670b5218241458289036a14a406688e1106118262d485ed839a07140e984dc836b16a40b6826705160a24294852b0192033415382a5058e0b1407a81b5071a04fa2d4c26701e220ec29482a689ff0bbc35c84ff0d65166e15b86ce89d309a443c4027804e0d6a1ccc5a5064e0e640128495056e009415786b710da13a227fc86d0e0d125615b86b488cb119424a44fb84da137227bc54d0ee6199a274c267115d12e60e281d30bad0e6615980250731125627a85a088df15ec2ce446188aa1a52208c46509f616820bdc4f7082100960bd80250e820abc3b74419819a077c14443bd819e10221dbc6a301a209c4136826b002e01043c2431b84da02f414741899076005a0bdc17b0ece0094157873882f705ec0c4831b0aa6106218dc02503120a8e39482ad0e1908ae2a583dd0f0506260bd802503120c6c11582af0aa60344345873f0e6e1cbc1388473084e0fec21e82a28647074c2f042718aa62212115c0d10836154c1ed83fd05120a341b4877303a614e43998342831305ec012822b06360abc0c4403784e200da0c4c0d10a9613a423080ff0e4e06242b883230e6e166c239872f0cf216b4026882b08f210f407384ff07f50c8e2a583db0e5e0134415877d01e617b401b431b804a0b9615982af0e110b8e228865a845700940bd8427041b0abc39741dd896e21a20bdc02502f60edc39a417b8456009418d81dd05c61842038c52b0a6214b41068071059620cc0bd832285c70c6c15781dc849b154438041dd8d161ca439f856508860acc38482e30dae0624172884b03ba188c23786690cda09342ee86470972125414483c1015e0fc41a589190e5d0b8e39f82b30e12110c0648289039a12e4376861f05c614a40188737077a0a8a18dc6090b520abc156870d08321d74210831a8b531ca42d481dc8c1318243068611855a1c3420c85510ed1183615786088c17073446c46098e521b5c159870901920a242fcc1d50e750ede1578762865f20a407ec7731076178c07e83b684570cbc115870d0a9a10663b9883b044a1742115c2af04550f962a68788865f0ab411542d183ae0f92115c0250e521cd4345860908321c24274846101fe1c9c0c484450ae216b423784730e6e093425c822b0dda18443f6422b88c21114115424d817a0f8c079811d009a17e2115c4e901fe11840c487270ae20b44126832f0c16183440986470455106601284188c230edc2f64609804a1ca420c870908c2062422284e901fe1c9c2b885ad08e61cdc2d4c4210e5d13a62a682690ee620f445580bd0ba511862a686d708c2187c25cc1c503a6174a230c54d0dae187c356441985661ca21f2c1c70ba50ef6237823e877712ec13a8242874b0d5426340b1816218ba1a0c83d058a0a2c05e80cd0362174a0ecc0cd03b10cb613b83e485bb09a43c4420f84ee04cc10780128547159415183290fed0a8e2b286510b5a19d419686a4842f02f406685d280eb010c03a41f988a21e8a0eec73f10a21cda0e7c02704f906e6134883c82ab04dc0e740ff85e20bbc393403d874a00b41fe4025807a085c01e802503721c940aa884310f603fa0dcc03d05661dba07fc03d0fad01d61aa81dd0d0500f603a826701fe00d4020804703f215740f583750de6222401e80f100fe06e447b4271809a010401a80d10aa60a3c0e281d508da0e920fcc075073e1f3a07fc07504ce00940aa803701fe145443d81c503a60d1201bc0d10aa6047414788ab006e0714441834307f903fe012807504ce1e6c07f85290abe0724455815506e60f9c1a681a906aa00e41a140ff8f36009403a815501fe07240bec155054503fe07c817d01fe219c3d74155817a03c408e4075804a05540fc855d03d609c41a0807501e20b721a0c89d05bb105c3e3407580ea047a138c1eb0aba1a8c020804704e203c407a801700fe13a443942718aba07b41548273002d07e63e48155804a05540fc86910e1a1db43b588350776198c3ae804d0c120b7436d41f982aa00940c1855d00ee20d41de83410aba032c13880e703d6157447c847305661c8c2b281f90cf211e4203840b07a60d8445d84d107f612e4230434191f211cc20c80e705661c6439188b510120d0220cc1eb0aba239c0f682a902d609cc2f185b70c9217821dec8f908e60acc36a84190e4509c6065811d0236240402085c90a62151436e83fc82ab00940aa86910e1a1dac2ae88350eca11cc3ae804d0c121b6c1de876304e203c42d44609913a16a620b8768877b111410486270bba236c32288b50fe21242138c04d10ce047441c80cf0ba101e62a5807882ab060c0aa82710a960ef2138c15504e2060a20bc1eb0aba211443d4271804a157403b8835077a23e423982b30daa062420b854504e609c413785b70e1612ac2b882ef10dd105e0f5855d0552222415280f1082e010402385b700fe13a625d88f2882f15740f582a901e2196443d43bd804a157403b883503d623e423982b30e32) (ReplayFast.packedGroup 6 0x14d42d180870e5902a61ed841b07f5016e1a88427070d015616b814c803b02bc42b400385ee13bc2b5826311720a4c05486630cde19b40928127025606344098489076a227c10281e10c7618f431f82070006127402d80550896093c1e2839b003a087222dc7cf03aa1f3c413827b08b60a24145854304da23a42d142f385120a2c2a182f2882315e42bb879085bf15ac2b28753060e1f5a15ec0d905110a0e10f82350429086e19d83370616143a0d9c0af0355035605e81b281871774334859e81530af4400858c80e31f5417382e905aa0b7c38186e70ea6067c22c80090152168c06180708153017c06a40a7831e058a043c5850b061e4203ac52b0a7e1e2201fc48d007e152405381af00ea14ec2bc88f10f2101d603a804d0d56066409f879108aa021c2d181c7111e03ec40e850e810f02ec09a8086814f152402686ab0aee13c425a88bd0982071c01681af0176066440f81210232108407880a7015215842a341af85661daa01fc04d06aa031c0eb803f074a0a0c42c837708420722028c051043501d62a481af082201d43d045ab8196059a19ec0330815006e00d833c870315c4103838087c70f8c07984148a6f111c2cf43f786760cd40d0853487330e641dc88c9038e0d121c9c393002a002c0098343068e0fda132c53704c9167e277846d85d6164a218c4b3079217d446481c708d90ca6239840a846308c4365430380a61b1217cc55908610aee2958531060622da105c32907fd063e0c7820b119508c613388a483c30be415d82310b5503be003801101de078405e81188a2b219408e44f783be072c1a344bd8b1e15ac3a844ad838e07ea24bc1d50f8d11963fa807e88b71f3c2a8872085930b243408722889f0d2c1b84431862e0a921ecc26707b10f962f6828a87b3073414543cb891a17321dec1c505eb074c29342658726004c17a420584ca081444f40278752009a1ddc0090b450b962a6883b0ee60eec17280c905dd0eee36c861109d10ede02987b884870eec121432b8a7a15dc2bc832a8487090c13b834487670ecc1fd40d581aa059a1d9c3f70956030c1a1439986a20e1e43483bd0d790d260c9881a86830d6406783f8805b00b41a1432b86ae0fda194c0c301aa175a191c0d9018a175a190c0cd03be0a3a106c20d0e750c262ae885e85eb002c00a866085e723a430a42ef8eb60a22172c26907c90b262a4854d0e3d0a1e14386ee8557033440242878ea6053c3a8421784ce085a123c55d11c9083e2a7820e8473157442942278abe21fa0d7c549035d085e29883b682d7150c4544005800a05aa107c55d101d08362a488ce803f075c00f41f98aba0aaa02cc539104900fe01f805881c3108407041cf8abe206208ac4b3022900ce01983b2836b109c3be41b18a721fe20d7c45511a906ae0d0813a8137032404d41a388ae07e20bec3a9039d05e627b81b882db1f3c314879882a31bac38f8721029f12cc43a413f8a921192094c5490cb61682087c1d5106d01de2af88ac80e304cc0b0844f08b6083c2c1801280a70adc029807701fe0b9415783270fb20e641068429009a1cec2a881d509660d3426281e906aa167c038812081ff0abc35b407780a60abc39e4053873216941f4805300ee0acc343812903d61c4c214804d03fe04fc07880f5082e03fc0268429021d04fe4738157023d04a603b8182821f176c114810f00fe0e1c3f983cb092d03fe02681eb03fe1574266869b0a860d2415287f30472043a04dc0bb111501de02983990b4a0fa41938267013604a42ae81eb00ee0a94154888901e203fc26682470b3e0c8403f8047082e08a425e83910612089c2a3854d0b961e6421484ac82530c9c2d2839901361e6c0e48429009a05f2087c4290b3e046c09080f5009103fe296853b097622ac330409b84ce107c2af80f910fa026c433888c8137099c20f855f01f221f4462807710ce033405e834680df1b94305870080a70c9c15986b504ce014c36787ed0d9a15740f582a50d960754408824704bd014e15986b500a61b342ae826703d60aa407385650b4a1afc28a836106ca1b1c43b86350cee16ac36585031021014e02982f100de0acc38440718d1607a40f2859f1162174a037c2ef00a601bc176826f00e20a942ae818280e3014c0f5818280df0acc38540578e220e442c182c880a70bc4176805300ae03fc35b873f04d215342bd834080af014c038821905de0bb4133805700de16a43ad85a902da099c04d8665107a14a415281af0645026e01480c9038a17843ee838d0af60424162813f00f60852037c6b90d9e06e42bd810900520b1404f81b10bad015e133805300e2086417782ed00ae06d4145854d0ea9015e0bc86b880a701c41788217021e17e417880ff04d20ca41958053119a0a3a029c2f10e561cc4344856505ea0bcc1cc848d015e032406680bd0dae174c22481ab0b1e198c33786691026177c2ee8151029e0fbc02a805700a601bc2ec85d50c7e0f64094809b10460ed42188654821f085c038832905de0bb4133816d0b52043c0d186650a5214ac1528287058a1d6a143c1af04321d6438841a385da16a406482870c121dcc308410f842e0a240d180c9021d18460e985688c1b10a43cd410f85da033405e856903c6215408781fc83470bb4133821706520e64304828f0a521544306816d0345)))) (q (q (q (ReplayFast.packedGroup 6 0xd415b85d7064e0e0c1c687dd0b4a0094028854b091a10940d1839284df112405b82e904de0a1430087e30fde19a447f859084df148429288fc801310c4004424384860022131c89300110986184800884b713fc004414f829e002208ac115001105ae0b58008849f105c00441ed83da00220fcc1f9001109264088008836306c4004405980b20022123c8e70011083e107800881c303840044239848e0022119c2390011089e2618008812b0254004421b886e0022103c233001108163ab8008840721140044123824600220f7c639001107ae40b800883d3183c00441e583de00220f0c25b0011073e461800883931a4c00441bd8c2600220d7c3d1001106a645f8008831b0f24004418383d200220bdc4c90011056e0f28008829b0d94004412b8a1a002208dc5090011043625d8008820b07ac00440f3899e0022076c4cb001100ee259800880731344004403580760ab43438039006a07f40ea86a68163113c1f54097912a0022038c4cd001101862aa800880771a2c01d86a700ab2084004405180a6178a022c55d001100fe2ad8009807e1f2404b876b0012171c0a681a508b61c8435582ad04361cf2004c045016200243dd80970ed6053401f87c90f361f3c0a980df009a21c40e381c9105a03cc2d14045807e1f2404b876b029a0694076807300121eec355818d0e7a126c1a480f50082046c42a80bf0b4500263ea803f0f92053404b876b034a116c39080550ea6002438186070089002601f87c9012e1dac0a681a501da116c390800100c202c408287d700e601ec12480090d5613bc45c866f0cd212242ee80710dce04bc2f7816304060142082c5c5090212a2058c0970ed61aac2874061807e1f240a680970ed6069422d87210d56006438184ef00c219a42ee80710dce04940224071812e1dac0a6845b0e4202dc1568857040e1cf2030c009007e1f240a680970ed606942c688b905be056c3eb405580e2116c3908045029a025c3b5803f0f92069422d87210d560064381856b00aa19bc401879b00c205b2038c45b0e4203b401f87c9029a025c3b586ab0f36143c02683490089002601f87c908b61c8405887d500e200243dd40b1807e1f2404b876b0b8e02c2076c14d007e18343e44009812e116c390800105ce0ba416a87030dce00243a940b1829a025c3b5803f0f92069422d87210d560cec19b850f04ae0c1438182d30ea502661fb833704ba14d2004c03f0f92053404b876b034a08140048166812f116c0c1403f88b61c840f0845b0e4200fc022c2ad0e7900fe058845b0e420acc01f87d500021eec0e781c9021a1f3a01fc45b0e420acc3b586ab0f36013404b803f054203d428781fe807f1aac22d872105661dac3cd812b0f86025c2ac87d708e607240268295020a02c421e884f1102046408f80af07ea1eec01f83ef0eea17741b186450c36123c0b484a507821f3c0768045035202642d1409788b61c84159876b02f6025c3eb417b8d56116c39082b30ed61e6c09587c3039211cc0bd80e7007e1eec06f87ce807f116c39088b50c661fa410486e7007e1f3a0bdc6ab08b61c84159876b02561f0c239804d016210f437c884f0ea622042b88119023e02bc1fa87bb07de189c2ee88130c8a1072095c04d01f206fc427888080bf0c0413782c480130024355805e816302c43e7410d8f36037e21383b88163116c39080b10d560acc3b582b5055a1b3439e879b009a21340d48881023203d4078850f10e2168a058c45b0e4204ac05881af0f9e1e6c0e88257021a037c0a9c04d0401043605887cf03a204ac3dd845b0e4206bc19380af0d5605ec3ea838b021a054c3a9410d88b61c8416a81bc816302c4381812b0f76116c05787210f0e1aac35481af0f9e1e6c086875304c20b4c0de82b5055a1f54366873d0b86013401f87d7109a1b9c2b88881088a06fc3e183d507de11cc31385dd10260f5c04086450a0e0bec127410d8f361f3c09587bb08b61c840d780b10e0602bc24688a1044e1f5432e848d08b61c8435582b5055a1b3439e804d04de0c04086884d0625089e22d872108860b9c11340b18e0604ac3dd80af08b61c840588753035e1f3c14982630faa110c113c4ef0b260ad415686690d9a1cf42ee822707de1f0a149c45b0e420b9c3ea82638a9211ba058c12b0f76116c057872105a61f3c05881bd0faa1524208859c849f1abc26b83b1091d06fe210862c837b116c39082ad0e7a0acc3b582b50d9a1aac22182c10ad61fec0ac87c307a61e6c2af842101f20134030811f109e0e3c20940b188b61c84057812b0f760b4c156873d05661dac15a86cd0f5a1e1c3548395037a1f5422184ef0bca06ec058856b0ff605643eb87c307a61e6c186842101f2210407d84870f6502c622182d3071217fc05841bd8f9e152412740b18cbe15c4169844309de17941c48159016206f40df866b0a460e043f3424f8f9e1e6c27a834f0b3214ec25f415382a6063a103c2270f85081605d80c7077504ae355812b0d9a02fc06785a30f9e071c02d879a83c30ad4366410d84ea078c17c80250602215407a810d0a1e0cca0c6c45b055a1c820a6c6cd0257116c15a8720824f14c429a82bb08c9049618088dc80c3018422d87210d5601344388201109a168c0dd888101e2224448f408780822122030c1e30959017e02e805f00c2) (ReplayFast.packedGroup 6 0x209c2a8883b0832178a03ec269066a0cdc1c0807d02e214ac2c182c311a21dcc14141a786220b4c1c081a70675065619a8337032a0e021a7c5510a8609b413588df0bc50b6e2a887b8839f06540d3807e83131914247413f807607542a8834d0866185201ec0450311008e0688553007a0484011840081b70f7419085f48097099c0228546802b002c32e813f0025002e0258015001615242bb857905b601440e7875c80970b6c06d804b05660754029871880d301a43c5418b80d2062a1a4c06906fd0d16034867c865701a424e420b80d2176204ac0690c41005604a8014838701540828847038106260828248802b002c06d85790aee14ec2a48013002a00b425f4095812a0624005853b033a0d3c3894189801614ec15a82ad033a0ea41a7839d031102560ea80da801715d42bc85770a6613d42ca8013002a002c1a2809483131cbc35f83b10a6614fc1e240db8a76152447185790aee14ec2a48013002a002c036c343098901463128013002a002c028404b8aee15e41ab82db0a7a14ec2a4819d098a232427a859503860754009834509b201b406f804b041501b62bb857906ae14f42a484f50b2a004c00a800b06560ffc26c842701b501ae35982b70de101a63d4878f00d21b0415b875f03120ac438a839f0e6101a603680690e6201ac1568715063715440ea831a80db01a439882ad069a1c52034c06906921d7a035c03b055a1c540ea855102b60f42034c2b70d820df4034806d06f20dec035868f05661c54082834c87cf07540c643e38076201a1ebc03b0a9a23b43a681f1073e14e4136801f061a07ba0acc10d02b605621e9c2510b390f4646f84a687170c9c1c543cd833216aa15ec42105790ec60d083b087931234215435d891a0d72198c48d06610c5624683148767123423440038952000a1d3c4af0005069e0d380028327064c0014195832a000a1b7c47b00050c862268002834b06940014301883e000a17dc42900050be623f8002855311f4001428588b2000a0cdc19b000509ce22e800284b3127c0014253884a000a128c4570005087e2e28002833f067c00142178b8e000a0f6c4230005078603d807305f506263c782b503121b020dec54909ea073a0c4c349055a1cc20acc03f029a00e2088c2b505661aea072c351084e0a1206ec21f04a5009612c825100fd000e001802504ae1f1c0e881fb020a0392012c0dd004a039606e80030e720ab438e822d019a0c8434c87c681bb1b2406e82b10e71037636482b50791015e0e8854f039100de139836e802f09ac0e2828e8007000c1d984970e39000e00186c9002e0ac415b87390ece041412d808f05bd005e1d9871d0a8614c4190879711be1f1a001c3b30e3a015c06680bd002e1f1c25b877b0aa2037406887b701921b8c2248321015e00dc00186ff09de164c33485dd10ae1efc0f0868d039206f400a83a70989017e0ad892e80af1f1c1d9871d0aa2075414785430642237c3cb403780060ecc38e86ff01ba161c16b82eb114e1d3c37187670b020c1c46c872d0221000e1d9871d00061b8c064874d0f8d000e3cb800301ca1bfc06e82eb07661c743e6803701a2109c10b828c806f1efc06e85650f6e11241ea81590d3e02bc1a580370a8609b408884c50f8d00de24b828e800703941d9871d0f9a015c39c8403007e000c4558797009a10840a682bd00be00dc1f340038dfe037417583b30e3a1e943bf86a104d2000a02fc6ff01ba0bac1d9871d00ae1ce43e687a50efe1a840ea88d30007000c3a7405780ae009601283b30e3a1564133810505520a9416a80f10222023a02bc3b30e3a099c06e818901e203d40f683cd0ac615ac2b2874f0f9a0c0417c805700bd0f361d9871d031203c413380e5079a044414743cd8dfe03740f686e305d6062407c87bf07661c7405780d10f6e11241ea892881cb0ecc072871c83db0ecc38e818901e2044446c418987661c743e3855103120f341d9871d017a07b400b43cd84ce213c0d5838705be243408c4349809a08e2110c03b0a8d029e1298349044204bc053432184d609b400b42bd829a0f8a0c4c267064103763e583b30e3a07c41e880dd0f960ecc38e854d019a062206ec3cd07661c743e581f1057a0f4434b81450a9a1f1c476826d003e03721e8c3b30e3a1f2c2a6828d051209b408842bd86d2005c08882bc879b0ecc1e4c71d073e1f1a113c045020a083c1ef8226878b0b7c1604399884e0e62004c42700110eee14982c68773152444c43b387660ad436443b385660eca1dac333058e04bc1c043b38ece1e5c0268239055a1ce21d8c25d0b7d02661ed803f0a8d00d601a8098824f00d4093405b806a016a053c035014d002601a8008873700d427b418f806a063a016c03500590e6601a8398871f00d41fb438b806a0e2a1c6c035076509c601a827082d700d40b541f9806a07e21c3c03511010e0e01a885a847300d411c4233806a08ca031c03500c50e0601a850e82df00d40b741e5806a07921bac0350e890d9601a85f6869300d43614343806a0d0a1a3c03507190c4e01a8860861b00d43ee4309806a0d1a129c03504a50c1601a838285f700d42f74019806a006216fc0350935055e01a815685ab00d433842d3806a179a160c03506e90a8601a83cc852700d429a4285806a102203fc03500fd068e0ad80f280a3)) (q (ReplayFast.packedGroup 6 0x4417f82f705e211cc2d2806300120f54158829b116a18cc46d864100261fa42218083092217cc00a40138eda1d5400986e88013018c004801105ee035c15880ce81af035c36c86e104d2193206bc0d70e961d1c2a983ab084e15141a9880481af10bc14140cf8d8a1ae421786b0813f135c1b1809589420252031c0090036004417b82f105da1694031809f0eda1d540d6807c80c7004414d801b05fa0bfc17b80cf00c61ef2067c4730aca111c06786410c86204c3f588870a26162a067c44708e6020c24780cf11b60cf2067c5650cc614642c5409f888e159423983d500622174313864111e9018e1b485530ee6018c134875b0ee20a22031c553051a0344158832280131c4c00d87230d0a018c38c80090e3d01e612a838680c7159400882fd05fe0bc423983d5020e00c442e84430c4e19044818083092205240c54013835a018a004c01b0e461594008847307d200ec0048807087a13b42c5829b0562198c00988db0ef1002600482b10d6901a601d88c903460d1a00dc01b03760ac400882f700d2153414484e905160aac35c401b8562004417b82ed08e60ab414d80d70bf6189c320806900f2006c08481b9013e036203cc3d500f21114248848f07da052c28d8519015e051c10e81b9050d01a6239801105da0bc417b82b1055a0a6c06b8641019e189c14b82fd05fe1c3c3428345041612640198713065218d423c867701be0f5423b806908d61abc26b83490029037e38f803b0e320e74171880681af11cc46d8813116a101c205801b0a3e0d84357850301e6004c2bd8269021213a40dc82c5039a07140e9809f061a1c42067c083087a061c1e38493030a161c16480790e1a1c2c389871f0daa0ccc2bd803b015a04a41b2837c815b075c46f40838106124200dc70b0e961ae4068836905dd004e38c86b50e26037c38f4011855a004c38982ad00260abc15880110d6a1c343878473009a02b42b7856d0036236c40988b50c6e16bc073836106c6140c079861703060cac1c3844108ee046432180af0fd20fba00dc2ad00260abc15880110d6a006c391870d015a15c4385856d0ade158c026870f08e60a5432084770656054438f82c90c2e08640de83630fb618d433b85af0a2e123c249843d088a061409486d502aa118400f809b00ca097444740ad855a004c15886b5009a0abc008870d0e1e11cc2d2889b10ba19e4313864108f222d431b80e706c20d8c30b80cf087e1104222832b0daa13540cc88b3023208a40d1809a80370f5423985650ca2110c42e86790c4e190423c871307d6123c31b804d09c9004e00980ad0aca1e7420180130382169400d40ad8806004c0e0801108e6169444d885d0cf2189c32084790c6e033c00d80ac819f0f542458014815b110c3ce401b87ae1e62009c2b10022004c1f484730806169400d88db1026217419f86370a3a16bc2b7856d015a0d841b1850307ae185c0798079065611141ca81e9051a0a2c05781d303e60fbc1af83710bba0f040c4401b85620ab4008801307aa11cc3138641003602b444d867908f218dc1b18617093200542218445078a1ba2056c5650ae21b3c41d83d08037189c158801100260f5400d857100f211141f680af051a09b4177407985ca1ac40bc86b880370ac400886410c4e0f5423984030b4a226c33d86750cf207d423c833f116a18dc07580e905320d841b1846707ae185c24c883f002a10fc2208445065604b426d82bf05ca1b2a00ac3ed07d6123c1cb801a80270abc2a887690aa20ac43658011055a013400986350cee0c6416440138a5214b423985a5116a18dc0738361007207bc0c1815b070e046405e80cd0619004600880130aa60b6a009c011055a1c642a7871e80230ab4158829501ae1c6435a80110e26100c02684270a2a033c2db810d07321c7a008c2ad00221c8c15886b5017e0abc3868473002a004c3898057809a109c0904015817e0f7c0038463033201e41e683ff02c2109c1d48135002a09f2009c0bf07be06141c3819104aa060c02b801307f6045c0ff4013887a117c22885ad002615c438582770421015e05f83df0a7e15e42bd867f028217ac08980ac80230ab415886b5055e1c342398403052a159432886750cf21fac3238011017e0f7c02b858b087a0b341fd40578b1214642474011817e0f7c00880070c4622e41c486d509da10f40cc838d07fe05840b38427014a05f41d481ab00ae019206bc0d705620da4362831b0f71035e15883f50cea1fac06c80d701fa1b1206bc16b0d9e12e446886b90ce61ac406b828882d703440b58271065e23240da8798865f0a240ea81c50a4d03662c381f1065e03643a682f585ea0a221fac51d06320f4417780d9065f0cbc36240d981a203640f885d685df06e417743d1896223443aa43c58d9e1f4439180c90e99061e0c383c709250e7638f87190d6a002438940838106123a062c0c501b20c1212fc26d0f61022e045808506e104e613b83bb027201fa113c045020a083c01e8227036222241ef823b004a080c12f437986f20e7c3e9437f83aa0d4401d84c486f31d041bc82b10da10df61c0825d025e0eea1bcc3790fa50dee222846c86f3154418d81d50f3e0d3401d815b11be14421a7c54b04a21662127c28305661c62119c23301e2093a169c2b10e690a0e3dc855103aa1e4c1a7828a82e3) (ReplayFast.packedGroup 6 0x17612787628033006409980bb033606d40ae8161010a017412c809c80bb006409980bb033605740da8089101500660fc85d10032017403e81250ba6024c15685b68127036446b407d861a01f202ec01903f21744186805d00fb01d40f0838080eb08d40c4405d813607e42e8812503ed00660fc85d1014e066c02e8019013501760fc85d1014e0c14186858703360ae400c85b703a201d446c816f034e06e4093818f01ba13f4049805d00f907e615985b705ba0acc2db80d98aa2149a053c3430bc60b3c14280d880330c9c00080a7003107de15685d283eb01040908119081a1ff20cac72900a61cd20c7c18f02ba01740ca8293058507be22185928163177405841e9808e02742f441e5814a0b2c161817f0ded032e065805a83c70d5407041dd8a9e0d441cc80bf07be1d220acc421007e0562041c3790e4a0ab4041417580aa041401d8045041e23240ba40838f3e020c36881dd056e1dba0eec7d302161d02041c7410fa6020c3cf41018aa204020cfc19f00b504d6135876080b7078c0f286b1026a1b540ee86e10dca075402d86de83cb078c09a86d5056207920f1c6db11d6077437085530dca0dfc36f41dd83ba1b540f181e58dae0e7c37241e383ba1b541f482b10d621b9401d8551027e0c6c0ad85690c961b7a0a9c18b02a505be10f81a502dd05660268159057a0c4a0eec2b3026a1b6a0edc0cd008204820ecc5310c05059e2a58166813f027c3e941d1837e201414641cf837e149a0e6c0d1064505ae0aa876880d705ac035416f82de01aa0a9c15300d503be10c80ee80e3086403840a7814e01aa0dfc1d900d50096012806a81bb037403540b9817201aa0ddc20700d5049e093806a83730aec03541b5843220320c7c18f00d506c61ec806a829f053c03541ab845a01aa0d3c1db00d5003610c800c834718140354019803201aa02ec05d00d50656111806a80cf08640334193843214020c8c4f300d5062e12b806a80cb08640324189843208520c3c4f900d50616117806a80fb1f840354057871e01f412e82928047094c0688057030a09c4011418583aa0dd20bec301000505ee18383b482f30e2c035407b80f606441c1417188360f6c3c687ff09560d0a0b5c0bd0459050e1a183fc823f05c441d882702860d641a1409d823e027409040e58a9e15040da80e48287153c068840107360ff2080c26b0521008610f8142801f003c36586bf02161aea007c32702221ad42a68231001e0c9c08886b504ce0414080400f801e1b4419381110d6a008435f4143834e0652085c08d029503a61e0810a8123152c074403d8aa207544314021829a099c082815902860244423808f0042175a007c6cb007a16941938111055e05ac35a86b709ce0754082800e82eb0f6c1ef80810382080c0ee416b86060c9c15782270d6d00f6157803d0d6d059e12885a080530adc35a82af00521c220a9c1d102a5055e3ef83eb0a2e0f0c009862682ab0adc365415183a201aa0a5c1b104b50476157870c802711cc40988db0d5e04742d785210a3e004c20241498386041410d41478886162a0a1c2d5054904b60968387061e095419a4141834a085c19b40718286084c11e8070826b0ad415686b100b21b5a096c33706760c441c0411d88e21e02086c0590e5d03ce25188970d69034e26f80f280f31ed4008873480131c24004871a806b0e3c03c803481830e04100406b80d61bb406080d281fb060c2e740c1821a1c1407e80c0821b01ac37682b10a9a1acc41d85ed0a9a0a2414580cd021903f637a80fd0239036e0f680da80af034402b40c181821bea094c5770771047637583e70e01045e25b82750a8d043613584fa820f018407640c180d61bb40698701018202bc0ea8551051e005c2a1826d09ba02b437a40c180d61bb4060844305620ab435986eb0e0207542a8831b020e19a42ee83f1069613142a184b7120e1372060c0c1021a045c16c811c822f01ac37686d3022e0ac4359411d8dde09a44768700822f043408788d881df0e040fb80ee821b1bac07ec06b0a15030603586ed0182034e15686ea818303f403586ed018211242c986690562177437a86b307de0fc4380804d05f60d3437e834b00760dcc0bd81228183043c36982890182034c26e88270e0104262a882f2820f234c46c86ef0d3a1b4a07ec70109da01ac37682ad0dd6154408781c881d7002c07540f984ce096a035c0f90dea01ac046c105011903e602281050e0206c41524063842e018a035c06b05661bc2035c6eb00d60934133883b07c903ae2a4822081d3114446040d7842e0cea049c333066a06b40e7408d86160b7c1c0892080ef099c04640298e3e020c389400581ae0014210802901f20acc06f8712800b035c03b809301ae03e414e800502e901de08280768127035c07c82468053035c2af80f910ce016407585d10eba03a40158029008203e402c81bf08421da443883a502ae024c1bb87b307420d740c940eb81d6035a074c55f01f2219c02c80e90ba203ae082884681d3016407c8041077e047206fc26704c1036612983f881af1f040418794819f078c0e281fc813f00c43e8405983f208e4023805903c9020e026823281030f7c18440638a960f4a00dc25304a21ffa00ac2fb0b79004e409801306c61abc30b856d0655004e2d3809f0101004615680098036))) (q (q (ReplayFast.packedGroup 6 0x7ac0024109821200120d4c1a90009071e3d58004838b072400241b1840a00120c6c18d0009025e04b8004822b0454002419d833a001204fc09f000906ae1a0800483430b4400241978c2a00120c8c61d000906261ab8004830f209c002417f8406001200fc01f000905f62b9800482ef1d3400241738cba00120b6c8ed000905ae464800482d30644002415989e200120aac4c5000905360e38004828b075c002414186aa001209dc187000904d627a8004826712fc002412f898e0012096c551000904862a48004823f153c002410183aa001207cc10101f1040e24a870c8203013c002854f01af0014022810b01c9013e08f8103002e00140ea818d009d01b600280d10a9e0fa441d80d702020a2420d81df0b69005e00280d10076153c46481d50636005c036404f800a00ec2a788c903aa013c0ad81cd0bae09b4147411f82061ad400280550e25044e0028151031608041088338820f046c0c94103800a08dc1f382b10e5d03fe16986c481fb1c6c015c02b0e2503262ce80d9019103e6010870c81c30774207402b81c210840ac802b01bd03d612081b4817702ec21c816081e3047c09a817b035d03be0c581e08093063c0c480490206046206fc04d01be0482007c2b5001e03ca06fc173070203f203bc0ef02de01dc0d78337066a05dc150405980b206840f440dd85ce07ba012c19902720cdc01281e081ab152c1b584d304ca0ffa067c16908ea22d2007c107001d03260b28716803301840968018816b04cc2db408d84ba0cca00cc11b0355001600c8769000a0082044c14d007e00e4076818309be06d203bc16f03550066002871f016a001438f82b500b21b2a002c0770d96001400c876880ef00143b482b10e761e6404680f8806f0eec097807e804b09741074005804a01dc17083270192093c0b5808901aa1f4422480dd097a19a42ee82af0e76041c0028857015e0a240e983bd006e16a40f380ce800b0abc39d8327000a05aa06ec113064e0324134808902810356089854d064e0324044816b04ce041c45580d501920c9c0b582670a9a22ac044817f019f05f403f8047019e037c29340d5854e21cc06e40c9864e05ac2a980d1055e199439d407782aa05b43268327019205b40448197055e1cec06a807701ea03c40a28047077a096c14f81fc80ef0a9c03b817d01fe04ec0a240d5851e22ac0e2852701e200dc03b81f301fe03520cbc52902da0c9c064828c82db0c9c064826b04da0bd2012c0250226154c0d84025804a044e157873a804b0c9c044810702260094439411382260096193808902fa05ac012816c82270c9c044810704ce05ac15380f1039d0326064816a81ff044c0cb85c881a709dc13a85b6807b034c36780ff0079034e3ce87d101a60d340ad821481a71e743e8804d046607e204dc1e302b100f63e8879d0d9e084c01d855103aa00f426281c9013607ec0fe818b06da034c0c942158aa20c6c05e85e081ff041407f4213856a1c8a06fc0f101bd0846023820e83ff07fc32b420f831e062403f420b8042159a103c6cf01ff0ac439f406f80de03fc35d41ff855a18aa0fcc73f055a1c8a025c5510076012a0fbc54b0eed07860cc833a8153032c05441b9845606e20eec415030206e20e8c3d507d5010e02180c7024105060a0825a828b14a429882c102fe01fa071c14501c505760a283b280cf0514033413d828a04f202dc15d00b5058e0b1805a82bf057c02d416182c2016a0e5c27300b5031e063805a832f065c02d41998332016a064c0c900b504de09b805a826304c402d412f825e016a099c13300b506fe2d283ca835b16940d641bb8b4a0c920dcc5a5062906d62d282288107170404141af8b76020a0d5c5b90105069e10f80828237046c041419b890a020a0c7c31101050626187808282ff0c74041417d863e020a0bdc483010504ae095808282df0c1c04141498b62020a0a0c317010504e62e1808280c3018404141358afe020a096c57d0105047e2ab8082820f156404140ef8b02020a072c029029101f6005807c81af154408f406b8aa601aa062c585065903062a88134817b00ec325401b8a96006a04fc1d7074901be15b806e810b014c127406f85621ca2035c0c50be1015e08186f70ca5015607281dc8053001402a84030381008e154808280430acc0144019803209ec112802103560a240e2852704da20ec1b4883d0a5a14a416487b909de110c01185930cc6236c3cc82bd009a1f0404f812d035e0e1c07781190666039c2d9887706c2041a011c27b044a008414481c50a4e20ec164852b04da20f40d5801905d60b5c02d87510332015c0bd81ac8043089405e8527038a017c3cc4019864e20bc09c80210046020c3dc806b0aca0064112806f015e02f4064852700b607143b984490b1e19a42ee88570f821e642108085009a0302037c327105e00543cc406b84f60c9c41787d1059207c40a080d710760e04293817f0082033408c4019827201ac17582d700b61d4446c81c503a60062035c1bf00d601bc29382d903761d4209cc0590e760ab438f40fd81fa0e1a093c2110271049625b81cb10d104363e280110e7d0376078852681b3115402d40bb88a6016a03ec34f09ea13c403e40a7855a043204dc59b0ed9024e1b7817c81130edc3b440858a5e14a417c88c680fb0944129854b0725) (ReplayFast.packedGroup 6 0x29443b815f06c2022c1b883a306b900660798017800a1cba003c023001203cc15681f90e26004c1c3802109de1c6c00187190886018401d804d002e18cc321864f019e001c1bd82810cd217740e883ef069602bc08c80e710ee0d8401980ed06e2092c07440078076004c1c380030e32005c319804d0042018400c8007018e0514056809f028207d401780490a56020c1d78106803301341c3802109de1c6c22180190bba19a42c9814702fa158c0b780d3011a00da00cc1d107de0d2c057811901ce029443b816100b60d841d6808b00c9005e026802109de1c6c22187e90fd610d40e88593028e14dc057834b02fa158c08c816f014a0794199801700320b1a011c2ad005603ca010c18b02a2068c10882008033138c0db8074802f027c0978133029a02d40ec401380c204ac027401189de0372004c0090026000c02e8017032a0044029876500461d72009c009001b008415140098012006c07980250e12029c004800301e6009439a872b0e1200b439b81bd001a00c40ac81fe801b0134090803b015a06f439580030e6a053c21680130c4e08240cc80d91166006403980fb04ba068400683328027013423983d511b618dc3a183610026039c23b84410c8619143f480b107de06cc1ae403188e60f5400581210b42072421e834b02ad00b600280a6804b004415680fc803704840b681f102ee0404136801f06860452009c01306c6141404a400d801a06ea00cc06500fe04c40b140098006002402e806f00a61ca40088765000a1d72004c009003204b4001803b027e074c080818302b605541c3834303b602f4066808700820f241c080f70231006600b84ed000603fc103812d007604040aa834b0aca051c33485dd0c3202bc0bb4017825a04040e240098006002401680f3000a029c07980050e250026004801901e6054c00b4019827605a40ff4017800605440c58019017100261c28391002e064c00b80f3035a006c00482ad02a61cba00dc00307c205440c580ef03f6021c100815d0306006c02383870a5601fc3188338802f03cc0018025002e00b60048079021a0b9c01888a2802f0e4400b8027814e1c4a012c0f3070a054c001818b0172021c1ad40238076022200dc0030076054404481968033009c0c240178076048c04b8245007606d4091400381ae012c00b800300d602ec00c81c100c2002c08f803b02d606c4076815b0236020407580230312072409a801b0e2d008e001806100d600ec0b58019017607040d8815b010203ac076800b023e11441a380ab079e05242ce401980060184035800b0096047c01d841b07b6064400c80d104be03040a14019809601ac01d800300c2006405d841b07b6064408f800b0132038400d802308be1c5c0ac811b09d600ec0d480708047047c072878c803709d413b84d880330f6c20d811f08a205ec01180a90ffe00d41e74003800601ac00c80db00720704025825104a606ac00d811f007600fc01281c5035200b40ce403f87220d1c034815b029a01ea01cc04b00d6006c12982510016047c01d803f07b60264054817104ea059c012836f087600d620980f70279009609a815900a100660358003001606fc0e381f702520142001c06b0096016409c801904a60694001807c8033016400c806b02720184070800b0096047c01d801700aa05ac01a80250382071c01c806701da0cc412283b10236083c03f8717033606ba00cc0590096106c1ed819100d6100c036813900c20384005811f00aa00d401281c70662019c1d8820f01e2006438b405980d6012c02c825104a6036c10b81a500fa0e9c049809103d20d9a02cc05900d6012c02a80c502b202fc02580170016047c01d803f0132018c13c814d013503160258055023e00ec0e281a9033a00b403180bf8e5e00443ca4063809602fc20d803f00c5026e131815b00f706d411d81fa80c708fc03d81b880b301ac0058063018a0384025803b00aa05ac01a81c100b204d40ac85970662026c03383b10526032c10680110f4d032e01d816b01c201ac005800d06ca01a407a82c48137002c065819901aa026c0c44059807605ac005804b023e06a42d0819d08a20fcc1a1818900b209dc09340c5809600ec20d803f07b6008c0c880c481c3053c03540c5809600ec20d803f04860382027c1830399008e08f83dd018a013c0c883468007008c190800281af035c025406b809601ac06bc02901770154025c0bb01f2012c05d811f01ae044207cc00b02e9036e128811f03aa036c0f681bd02b20e4a072c173031102ee05d810101e502ee0c686bf00d6063405d82b50e2502ee08a803b02d607c41b4834280d701ac02582ad00aa1cba04dc3dd026e02ec2fe406b8946012a027c585022d012e02780f9023e012c02280e48097047c0ea818d024a02f40878081009601ac2708192800b026c002404b8096001203ec07d000900a60148004824b0494002417582ea001202ac05500090306060800482a30544002410b821600120a9c1530009053e0a78004817302e400240e581ca001205ec0bd0009052e0a58004822f045c00240eb81d600120eac3e3000904a609480048017002c00240db81b60012034c0690009074e18d8004839f08cc002413f827e0012056c0ad0009021e04380048387070c00241bd837a00120e6c249000900ee01d80048393)) (q (ReplayFast.packedGroup 4 0x5fc047400382160006002801b001a00040028007024203cc0d280030e5e0ab43894003800600ec05682fb009a005404e80e2800f085c005812103961672002c007000a0044007803d00060004079820b055a06940d38735022602dc224859f0cd2177442b8008800b00f40018011010a159c008893f0aca004400782e90006000407982ad02a6001417d873509de1cdc009844907aa23f2009c003015e037c05940118e261c8c384800f023a000c38c844900020c9c079815301861c340d280030e32005400e80fc801f003c008820b0e250046007802701e5003e006800101e6067c17d804d013a010c189814d00bd002600b873680030024000806f025a00ec0808155000604fc0e9815b068602f40844009801a00060008007825a00ec0808155025a05b40bb818704da007c1a140018012000400387090e5e00440074007855a001a008c0110272002c0908061025201dc06440078012000409c800701e61c4c008c013070e04840308003007602b4002804d0022046407180a1014603aa008c1390016048402b818f030206ba003c00b0242059400581210252167406c862a8003000c00480070e6a1cfc38480f300321cdc39783d500260e1c0bc83270002110c026801109de198c334827f11b6177413781d107de0d2c057811901ce) (ReplayFast.packedGroup 1 0x10006099c0b640038002000c014804d039d000e00181110205000e0018001008a052c0e1810505be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2366294 : (runProg 6 (evenMask 217) (s2366294,get4 s2366294 0) p2366294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h28 h52 h56 h58 h60 h64 h84 h94
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R u60 (R u52 (R u28 Z3061 28) 52) 60)
  have u44 := (R u60 (R u52 (R u28 Z3072 28) 52) 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2366294 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R u84 Z1022 84) u92 92) u116 116),Z2169,Z3569⟩,⟨Z334,(R u28 Z1300 28),Z2418,Z3901⟩,⟨Z541,Z1580,(R Z2803 u120 120),(R Z4011 u50 50)⟩,⟨(R u71 Z749 71),(R u101 Z1889 101),(R u121 Z3144 121),Z4090⟩⟩,⟨⟨(R u65 Z64 65),Z1105,Z2258,Z3665⟩,⟨(R u65 Z421 65),Z1387,Z2475,Z3925⟩,⟨(R Z598 u92 92),Z1603,(R u57 Z2925 57),(R Z4029 u51 51)⟩,⟨Z801,(R u101 Z1934 101),(R Z3209 u94 94),Z4115⟩⟩,⟨⟨(R u84 Z181 84),(R u71 Z1171 71),Z2340,Z3758⟩,⟨Z472,Z1487,(R Z2589 u116 116),Z3949⟩,⟨(R Z649 u69 69),(R u37 (R u1 Z1677 1) 37),(R u121 Z2942 121),Z4049⟩,⟨(R (R Z887 u20 20) u50 50),Z2011,Z3263,(R Z4141 u50 50)⟩⟩,⟨⟨Z293,(R u57 Z1242 57),Z2373,Z3868⟩,⟨Z490,Z1514,(R u101 Z2734 101),Z3971⟩,⟨(R Z701 u94 94),Z1765,(R Z3050 u124 124),Z4069⟩,⟨Z915,(R u121 Z2102 121),Z3382,Z915⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1046 u5 5),(R (R Z2194 u44 44) u59 59),Z3613⟩,⟨(R u71 Z363 71),(R (R Z1335 u92 92) u94 94),Z2432,Z3905⟩,⟨(R u28 Z552 28),Z1584,Z2843,Z4017⟩,⟨Z774,(R u101 Z1895 101),Z3178,(R Z4094 u51 51)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1124 u94 94),Z2267,Z3708⟩,⟨(R u65 Z428 65),(R Z1391 u92 92),Z2484,(R Z3929 u51 51)⟩,⟨Z606,(R u28 Z1607 28),(R u121 Z2930 121),Z4035⟩,⟨Z808,(R u101 Z1938 101),(R (R Z3232 u59 59) u64 64),(R Z4120 u50 50)⟩⟩,⟨⟨Z185,Z1182,Z2348,Z3763⟩,⟨Z478,(R Z1497 u94 94),Z2639,Z3953⟩,⟨Z664,(R u101 (R u65 Z1704 65) 101),(R u121 Z2977 121),Z4055⟩,⟨Z897,Z2052,(R (R Z3311 u120 120) u124 124),(R Z4148 u51 51)⟩⟩,⟨⟨(R u7 Z306 7),(R u121 Z1268 121),Z2378,Z3876⟩,⟨Z509,Z1519,(R u101 Z2742 101),Z3978⟩,⟨(R u7 Z710 7),Z1814,(R u57 Z3111 57),(R Z4073 u50 50)⟩,⟨(R u84 Z950 84),Z2117,Z3390,(R u84 Z950 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1064,Z2218,Z3632⟩,⟨(R u71 Z367 71),(R Z1339 u94 94),(R (R Z2458 u44 44) u64 64),Z3910⟩,⟨Z576,Z1589,(R Z2856 u120 120),Z4021⟩,⟨Z790,(R u101 Z1901 101),(R Z3183 u58 58),(R Z4104 u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1145 7),Z2299,Z3716⟩,⟨Z450,(R u60 (R u28 Z1404 28) 60),Z2488,Z3939⟩,⟨Z629,Z1652,(R u121 Z2934 121),Z4039⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1962 7) 37),Z3245,Z4129⟩⟩,⟨⟨Z247,(R u84 Z1209 84),Z2361,Z3829⟩,⟨Z482,Z1503,(R Z2644 u116 116),Z3959⟩,⟨Z678,Z1752,(R u121 Z2981 121),(R Z4059 u50 50)⟩,⟨(R u84 Z903 84),(R Z2061 u120 120),Z3317,(R Z4156 u50 50)⟩⟩,⟨⟨(R u71 Z319 71),(R u121 Z1276 121),Z2385,Z3880⟩,⟨Z522,Z1560,Z2784,Z4002⟩,⟨(R u71 Z733 71),(R Z1867 u116 116),(R u57 Z3118 57),(R Z4080 u36 36)⟩,⟨Z969,(R (R Z2143 u44 44) u58 58),Z3469,Z969⟩⟩⟩,⟨⟨⟨Z35,Z1076,Z2222,Z3645⟩,⟨Z387,(R u28 Z1344 28),Z2463,Z3919⟩,⟨(R Z593 u92 92),Z1594,(R u56 (R u52 Z2871 52) 56),Z4025⟩,⟨Z796,(R u37 Z1912 37),Z3205,(R (R Z4108 u36 36) u50 50)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1163 71),(R u101 Z2317 101),Z3733⟩,⟨Z460,Z1447,(R u121 Z2525 121),Z3944⟩,⟨Z637,(R Z1657 u92 92),(R u121 Z2938 121),Z4043⟩,⟨Z859,(R u101 (R u71 Z1988 71) 101),Z3259,(R Z4134 u50 50)⟩⟩,⟨⟨Z284,(R u84 Z1220 84),Z2368,Z3840⟩,⟨Z486,Z1510,(R u37 Z2716 37),Z3964⟩,⟨Z693,Z1758,(R u121 Z3038 121),Z4065⟩,⟨Z907,(R u57 Z2074 57),Z3328,Z907⟩⟩,⟨⟨(R u71 Z328 71),Z1282,Z2404,Z3885⟩,⟨Z529,Z1568,Z2798,Z4007⟩,⟨(R u71 Z742 71),(R u37 Z1873 37),(R u121 Z3137 121),Z4086⟩,⟨(R (R u84 Z1017 84) u92 92),Z2165,Z3521,(R (R u84 Z1017 84) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1023,Z2170,Z3570⟩,⟨(R u7 Z343 7),(R u28 Z1302 28),Z2420,Z3902⟩,⟨Z545,Z1581,Z2806,(R Z4012 u51 51)⟩,⟨(R u71 Z751 71),(R u101 Z1890 101),(R u121 Z3149 121),(R Z4091 u50 50)⟩⟩,⟨⟨(R u65 Z65 65),Z1108,Z2260,Z3670⟩,⟨(R u65 Z422 65),(R Z1388 u92 92),Z2476,Z3926⟩,⟨Z599,Z1604,(R u57 Z2926 57),Z4032⟩,⟨Z802,(R u101 Z1935 101),(R Z3210 u94 94),Z4117⟩⟩,⟨⟨Z182,(R u71 Z1172 71),Z2341,Z3759⟩,⟨Z473,(R Z1494 u94 94),(R Z2590 u116 116),Z3950⟩,⟨(R Z651 u69 69),(R u101 (R u65 Z1692 65) 101),(R u121 Z2943 121),Z4050⟩,⟨(R u84 Z891 84),(R u56 Z2025 56),Z3294,(R Z4142 u51 51)⟩⟩,⟨⟨(R Z295 u69 69),(R u57 Z1248 57),Z2374,Z3873⟩,⟨Z491,Z1515,(R u101 Z2736 101),Z3973⟩,⟨(R Z702 u94 94),(R (R Z1788 u36 36) u51 51),Z3105,Z4070⟩,⟨(R u84 Z945 84),(R u121 Z2106 121),Z3384,(R u84 Z945 84)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1051,(R (R Z2195 u44 44) u59 59),Z3614⟩,⟨(R u71 Z364 71),(R (R Z1336 u92 92) u94 94),Z2434,Z3906⟩,⟨(R u28 Z558 28),Z1585,Z2845,Z4018⟩,⟨Z779,(R u101 Z1896 101),(R (R Z3179 u58 58) u64 64),Z4100⟩⟩,⟨⟨(R u65 Z70 65),(R Z1126 u94 94),(R Z2270 u124 124),Z3710⟩,⟨(R u65 Z430 65),(R Z1392 u92 92),Z2485,(R Z3930 u51 51)⟩,⟨Z609,(R u28 Z1612 28),(R u121 Z2931 121),Z4036⟩,⟨Z811,(R u101 Z1939 101),(R (R Z3233 u59 59) u64 64),(R Z4121 u50 50)⟩⟩,⟨⟨(R u84 Z186 84),(R u56 Z1186 56),Z2349,Z3806⟩,⟨Z479,(R Z1498 u94 94),(R Z2641 u116 116),(R Z3954 u50 50)⟩,⟨Z668,Z1712,(R u121 Z2978 121),Z4056⟩,⟨Z899,Z2055,(R (R Z3312 u120 120) u124 124),Z4151⟩⟩,⟨⟨(R u7 Z315 7),(R u121 Z1270 121),Z2380,Z3877⟩,⟨Z512,Z1520,Z2748,Z3999⟩,⟨(R u7 Z720 7),Z1817,(R u57 Z3112 57),(R Z4074 u51 51)⟩,⟨(R u84 Z952 84),(R (R Z2138 u44 44) u58 58),Z3430,(R u84 Z952 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1070 u69 69),Z2219,Z3633⟩,⟨(R u71 Z368 71),(R (R Z1340 u92 92) u94 94),(R (R Z2460 u44 44) u64 64),Z3914⟩,⟨Z579,Z1590,(R u56 (R u52 Z2860 52) 56),(R Z4022 u36 36)⟩,⟨Z791,(R u101 (R Z1904 u69 69) 101),(R (R Z3184 u58 58) u64 64),(R Z4105 u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1149 7),(R u101 Z2304 101),Z3718⟩,⟨Z452,(R u60 (R u28 Z1407 28) 60),(R u121 Z2516 121),Z3941⟩,⟨Z631,(R (R Z1653 u92 92) u94 94),(R u121 Z2935 121),Z4040⟩,⟨(R u65 Z845 65),(R u37 (R u7 Z1971 7) 37),Z3246,Z4131⟩⟩,⟨⟨Z261,Z1210,Z2362,Z3830⟩,⟨Z483,Z1505,(R Z2645 u116 116),Z3961⟩,⟨Z679,Z1753,(R u121 Z2982 121),(R Z4060 u51 51)⟩,⟨(R u84 Z904 84),Z2064,Z3321,(R Z4157 u50 50)⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1277 121),Z2388,Z3881⟩,⟨Z523,Z1562,Z2786,Z4004⟩,⟨(R u71 Z736 71),(R Z1868 u116 116),(R u57 Z3124 57),Z4082⟩,⟨(R u84 Z999 84),Z2154,Z3470,(R u84 Z999 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1100,Z2253,Z3651⟩,⟨(R u1 Z404 1),(R u28 Z1347 28),Z2465,Z3920⟩,⟨(R Z595 u92 92),Z1595,(R u56 (R u52 Z2878 52) 56),Z4026⟩,⟨Z797,Z1931,(R Z3206 u94 94),(R (R Z4109 u36 36) u51 51)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1165 71),Z2325,Z3752⟩,⟨Z467,Z1469,(R u121 Z2529 121),Z3945⟩,⟨Z644,(R (R Z1658 u92 92) u94 94),(R u121 Z2939 121),(R Z4044 u50 50)⟩,⟨Z864,(R u101 (R u71 Z1997 71) 101),Z3260,(R Z4135 u51 51)⟩⟩,⟨⟨Z285,Z1222,Z2370,Z3854⟩,⟨Z487,Z1511,(R u37 Z2719 37),Z3965⟩,⟨Z696,Z1760,(R u121 Z3039 121),Z4066⟩,⟨Z908,(R u121 Z2093 121),Z3333,Z908⟩⟩,⟨⟨(R u71 Z330 71),Z1288,Z2409,Z3886⟩,⟨Z531,Z1569,Z2799,Z4008⟩,⟨(R u71 Z745 71),(R u37 Z1879 37),(R u121 Z3138 121),Z4087⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z2166,Z3527,(R (R (R u84 Z1018 84) u92 92) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1028,(R (R Z2191 u44 44) u59 59),Z3589⟩,⟨(R u71 Z361 71),(R Z1313 u58 58),Z2424,Z3903⟩,⟨Z546,Z1582,(R u56 Z2808 56),Z4015⟩,⟨Z758,(R u101 Z1891 101),(R u121 Z3150 121),(R Z4092 u50 50)⟩⟩,⟨⟨(R u65 Z66 65),Z1121,Z2262,Z3677⟩,⟨(R u65 Z424 65),(R Z1389 u92 92),Z2477,(R Z3927 u50 50)⟩,⟨Z602,Z1605,(R u57 Z2928 57),Z4033⟩,⟨Z803,(R u101 Z1936 101),Z3211,Z4118⟩⟩,⟨⟨(R u84 Z183 84),(R u71 Z1174 71),Z2342,Z3760⟩,⟨Z476,(R Z1495 u94 94),(R Z2591 u116 116),Z3951⟩,⟨Z652,(R u101 (R u65 Z1698 65) 101),(R u121 Z2944 121),Z4052⟩,⟨(R u84 Z892 84),(R u56 Z2027 56),Z3300,Z4145⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1253 57),Z2375,Z3874⟩,⟨Z492,Z1516,(R u101 Z2738 101),(R Z3974 u50 50)⟩,⟨(R Z703 u94 94),Z1799,(R u57 Z3106 57),Z4071⟩,⟨(R u84 Z947 84),(R u121 Z2109 121),Z3385,(R u84 Z947 84)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1054,Z2203,Z3618⟩,⟨(R u71 Z365 71),(R (R Z1337 u92 92) u94 94),Z2435,Z3908⟩,⟨Z573,Z1586,Z2850,Z4019⟩,⟨Z785,(R u101 Z1898 101),(R (R Z3180 u58 58) u64 64),Z4102⟩⟩,⟨⟨(R u65 Z71 65),(R Z1127 u94 94),Z2276,Z3712⟩,⟨Z436,(R u60 (R u28 Z1398 28) 60),Z2486,Z3936⟩,⟨(R Z621 u5 5),(R u28 Z1618 28),(R u121 Z2932 121),Z4037⟩,⟨(R u1 Z817 1),(R u101 Z1940 101),(R (R Z3234 u59 59) u64 64),(R Z4122 u51 51)⟩⟩,⟨⟨(R u84 Z187 84),(R u56 Z1197 56),Z2356,Z3823⟩,⟨Z480,Z1501,(R Z2642 u116 116),(R Z3955 u51 51)⟩,⟨Z671,(R (R Z1735 u36 36) u50 50),(R u121 Z2979 121),Z4057⟩,⟨(R u84 Z901 84),(R Z2058 u120 120),(R (R Z3315 u120 120) u124 124),Z4152⟩⟩,⟨⟨(R u7 Z316 7),(R u121 Z1271 121),Z2381,Z3878⟩,⟨Z514,Z1553,Z2753,Z4000⟩,⟨(R u7 Z722 7),Z1848,(R u57 Z3116 57),Z4077⟩,⟨Z958,(R (R Z2140 u44 44) u58 58),Z3443,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1072 u69 69),Z2220,Z3642⟩,⟨(R u71 Z370 71),Z1341,(R (R Z2461 u44 44) u64 64),(R Z3916 u36 36)⟩,⟨Z581,Z1591,(R u56 Z2862 56),Z4023⟩,⟨Z794,Z1905,Z3192,(R Z4106 u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1158 71),(R u101 Z2307 101),Z3719⟩,⟨Z456,(R u60 (R u28 Z1410 28) 60),(R u121 Z2519 121),Z3942⟩,⟨Z632,(R (R Z1654 u92 92) u94 94),(R u121 Z2936 121),Z4041⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1973 7) 37),Z3257,Z4132⟩⟩,⟨⟨Z264,(R u84 Z1213 84),Z2365,Z3833⟩,⟨Z484,Z1507,Z2700,Z3962⟩,⟨Z685,Z1754,(R u121 Z3036 121),Z4063⟩,⟨(R u84 Z905 84),(R u57 Z2067 57),Z3322,(R Z4160 u51 51)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1279 121),Z2389,Z3882⟩,⟨Z525,Z1563,Z2796,(R Z4005 u36 36)⟩,⟨(R u71 Z739 71),(R Z1869 u116 116),(R u121 Z3132 121),Z4083⟩,⟨(R u84 Z1002 84),Z2156,Z3488,(R u84 Z1002 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1102,Z2254,Z3661⟩,⟨(R u65 Z415 65),Z1378,Z2472,Z3922⟩,⟨(R Z596 u92 92),Z1597,(R (R u56 Z2883 56) u64 64),Z4027⟩,⟨Z798,(R u101 Z1932 101),(R Z3207 u94 94),(R Z4112 u36 36)⟩⟩,⟨⟨Z178,(R u71 Z1167 71),Z2329,Z3754⟩,⟨Z469,Z1470,(R u121 Z2532 121),Z3947⟩,⟨(R Z646 u69 69),(R u37 (R u1 Z1666 1) 37),(R u121 Z2940 121),(R Z4045 u51 51)⟩,⟨Z869,(R u101 (R u71 Z1999 71) 101),Z3261,Z4138⟩⟩,⟨⟨Z287,(R u84 Z1225 84),Z2371,Z3861⟩,⟨Z488,Z1512,Z2722,Z3967⟩,⟨(R Z699 u94 94),Z1761,(R u121 Z3040 121),(R Z4067 u36 36)⟩,⟨Z909,(R u121 Z2096 121),Z3337,Z909⟩⟩,⟨⟨(R u71 Z331 71),(R u28 Z1291 28),Z2411,Z3896⟩,⟨Z535,Z1571,(R Z2800 u120 120),Z4009⟩,⟨(R u71 Z746 71),(R u37 Z1880 37),(R u121 Z3142 121),Z4088⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z2167,Z3534,(R (R (R u84 Z1020 84) u92 92) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1032,(R (R Z2193 u44 44) u59 59),Z3596⟩,⟨(R u71 Z362 71),Z1334,Z2427,Z3904⟩,⟨(R u28 Z549 28),Z1583,(R u56 Z2815 56),Z4016⟩,⟨Z773,(R u101 Z1892 101),Z3158,(R Z4093 u51 51)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1123 u94 94),Z2264,Z3707⟩,⟨(R u65 Z427 65),(R Z1390 u92 92),Z2483,(R Z3928 u50 50)⟩,⟨Z605,Z1606,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4034⟩,⟨Z804,(R u101 Z1937 101),Z3226,Z4119⟩⟩,⟨⟨(R u84 Z184 84),(R u71 Z1175 71),Z2345,Z3762⟩,⟨Z477,(R Z1496 u94 94),(R Z2593 u116 116),Z3952⟩,⟨Z663,(R u101 (R u65 Z1703 65) 101),(R u121 Z2945 121),(R Z4053 u36 36)⟩,⟨(R u84 Z894 84),(R u56 Z2031 56),Z3306,(R Z4147 u50 50)⟩⟩,⟨⟨(R Z298 u69 69),(R u121 Z1265 121),Z2376,Z3875⟩,⟨Z493,Z1518,(R u101 Z2740 101),(R Z3975 u51 51)⟩,⟨(R Z704 u94 94),Z1813,(R u57 Z3110 57),Z4072⟩,⟨(R u84 Z948 84),Z2112,Z3386,(R u84 Z948 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1058,Z2217,Z3620⟩,⟨(R u71 Z366 71),(R Z1338 u92 92),(R (R Z2456 u44 44) u64 64),Z3909⟩,⟨Z574,Z1588,(R Z2855 u120 120),Z4020⟩,⟨Z787,(R u101 Z1899 101),(R (R Z3181 u58 58) u64 64),(R Z4103 u36 36)⟩⟩,⟨⟨Z87,(R Z1128 u94 94),(R u37 Z2291 37),Z3713⟩,⟨Z440,(R u60 (R u28 Z1401 28) 60),Z2487,Z3938⟩,⟨Z628,(R Z1630 u64 64),(R u121 Z2933 121),(R Z4038 u36 36)⟩,⟨(R u65 Z840 65),(R u101 Z1941 101),(R (R Z3236 u59 59) u64 64),(R Z4123 u51 51)⟩⟩,⟨⟨Z189,(R u56 Z1198 56),Z2359,Z3827⟩,⟨Z481,Z1502,(R Z2643 u116 116),Z3958⟩,⟨Z675,Z1750,(R u121 Z2980 121),Z4058⟩,⟨(R u84 Z902 84),(R Z2060 u120 120),(R (R Z3316 u120 120) u124 124),(R (R Z4153 u50 50) u51 51)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 Z1274 121),Z2382,Z3879⟩,⟨Z520,Z1557,(R u56 Z2768 56),Z4001⟩,⟨(R u7 Z723 7),(R Z1865 u116 116),(R u57 Z3117 57),Z4078⟩,⟨Z961,(R Z2142 u58 58),Z3458,Z961⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1075 u69 69),Z2221,Z3644⟩,⟨Z386,(R u28 Z1342 28),Z2462,Z3918⟩,⟨Z590,Z1592,(R u56 (R u52 Z2865 52) 56),Z4024⟩,⟨Z795,(R u37 Z1906 37),Z3198,(R Z4107 u36 36)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1161 71),(R u101 Z2311 101),Z3722⟩,⟨Z459,(R u60 (R u28 Z1413 28) 60),(R u121 Z2523 121),Z3943⟩,⟨Z635,(R (R Z1655 u92 92) u94 94),(R u121 Z2937 121),Z4042⟩,⟨(R u65 Z854 65),(R u37 (R u7 Z1974 7) 37),Z3258,Z4133⟩⟩,⟨⟨Z267,(R u84 Z1219 84),Z2367,Z3835⟩,⟨Z485,Z1509,(R u37 Z2712 37),Z3963⟩,⟨Z687,Z1755,(R u121 Z3037 121),Z4064⟩,⟨(R u84 Z906 84),(R u57 Z2070 57),Z3327,(R Z4161 u51 51)⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z1280 121),Z2392,Z3883⟩,⟨Z526,Z1566,Z2797,Z4006⟩,⟨(R u71 Z740 71),(R Z1870 u116 116),(R u121 Z3136 121),Z4084⟩,⟨(R u84 Z1008 84),Z2164,Z3519,(R u84 Z1008 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1103,Z2256,Z3663⟩,⟨(R u65 Z418 65),Z1384,Z2473,Z3924⟩,⟨(R Z597 u92 92),Z1598,(R u57 Z2924 57),(R Z4028 u50 50)⟩,⟨Z800,(R u101 Z1933 101),(R Z3208 u94 94),(R Z4113 u36 36)⟩⟩,⟨⟨(R u84 Z179 84),(R u71 Z1169 71),Z2330,Z3757⟩,⟨Z470,Z1473,(R Z2588 u116 116),(R Z3948 u36 36)⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1672 1) 37),(R u121 Z2941 121),Z4048⟩,⟨Z881,(R u101 (R u71 Z2000 71) 101),Z3262,Z4140⟩⟩,⟨⟨Z290,(R Z1232 u120 120),Z2372,Z3866⟩,⟨Z489,Z1513,(R u101 Z2729 101),(R Z3968 u36 36)⟩,⟨Z700,Z1763,(R u121 Z3041 121),Z4068⟩,⟨Z910,(R u121 Z2100 121),Z3339,Z910⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u28 Z1299 28),Z2415,Z3898⟩,⟨Z538,Z1572,(R Z2802 u120 120),Z4010⟩,⟨(R u71 Z748 71),(R u37 (R Z1888 u5 5) 37),(R u121 Z3143 121),Z4089⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z2168,Z3566,(R (R (R u84 Z1021 84) u92 92) u116 116)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2366294 ok2366294)
