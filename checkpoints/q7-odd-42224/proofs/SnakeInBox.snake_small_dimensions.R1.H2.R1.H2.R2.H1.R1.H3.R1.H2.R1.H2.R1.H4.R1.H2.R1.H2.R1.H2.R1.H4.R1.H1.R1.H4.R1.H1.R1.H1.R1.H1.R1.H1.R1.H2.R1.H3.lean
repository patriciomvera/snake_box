import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2449839 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326257) (lf 155653) (lf 155653)) (lf 87045020344130017658339344) (lf 549471593488007194) (lf 12913153249393756520478)) (node (node (lf 385055) (lf 94568469331996) (lf 385055) (lf 385055)) (lf 125906229436549) (lf 1613893) (lf 4353927054535982366758)) (node (node (lf 117108525670533) (lf 105565599039546) (lf 117108525670533) (lf 117108525670533)) (lf 129204361732267) (lf 1925339) (lf 140203773485287)) (node (lf 120407060603027) (lf 97318524526761) (lf 123709622509781) (lf 140754602934462))) (node (node (node (lf 4630683653) (lf 3260747) (lf 4630683653) (lf 4630683653)) (lf 123705863905425) (lf 69823350956087) (lf 53332690051105)) (node (node (lf 14026940557) (lf 100066832859176) (lf 14026940557) (lf 14026940557)) (lf 10847144907794660253730) (lf 117111747289221) (lf 7047258153)) (node (node (lf 87421443301523) (lf 1572928) (lf 87421443301523) (lf 87421443301523)) (lf 216197523944275980) (lf 15906480325) (lf 549504032302579762)) (node (lf 121506840682651) (lf 3959840803) (lf 4501428942933745877018) (lf 3260675))) (node (node (node (lf 40134926016521) (lf 3318163) (lf 40134926016521) (lf 40134926016521)) (lf 1351717) (lf 140200686117051) (lf 8302034753247350751392)) (node (node (lf 10403111059) (lf 109962706092076) (lf 10403111059) (lf 10403111059)) (lf 26940786663461) (lf 44535120453701) (lf 7449960491)) (node (node (lf 18143619768329) (lf 138552693194836) (lf 18143619768329) (lf 18143619768329)) (lf 1062944631225090188) (lf 123159329734800) (lf 7986798647)) (node (lf 4228112411) (lf 531458844581576742) (lf 68725987057693) (lf 3293455))) (node (node (node (lf 1155085) (lf 92369177608216) (lf 1155085) (lf 1155085)) (lf 55528894275589) (lf 1581121) (lf 59930430971941)) (node (node (lf 46732801122309) (lf 125356405981236) (lf 46732801122309) (lf 46732801122309)) (lf 97318121808009) (lf 128106595147913) (lf 130307900350637)) (node (node (lf 119309428007061) (lf 139653278580836) (lf 119309428007061) (lf 119309428007061)) (lf 12819226795) (lf 50583239688212) (lf 8389492828)) (node (lf 1318945) (lf 106115288719529) (lf 121510330736797) (lf 3244321)))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (lf 106113677910173) (lf 12752216234) (lf 140202833862875)) (node (node (lf 1433759) (lf 105563585773596) (lf 1433759) (lf 1433759)) (lf 8412526040113757855876) (lf 46734143692805) (lf 130857454854310)) (node (node (lf 7822230220957683957892) (lf 123157785346106) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 102816082649251) (lf 6241787981) (lf 131407344877742)) (node (lf 120409073868947) (lf 97318390276241) (lf 123709622509721) (lf 141304359002305))) (node (node (node (lf 11074084997) (lf 3211601) (lf 11074084997) (lf 11074084997)) (lf 8265006124671624741008) (lf 34638576148511) (lf 53332622934048)) (node (node (lf 11879587985) (lf 116559507521576) (lf 11879587985) (lf 11879587985)) (lf 100616656707747) (lf 1026932878649892996) (lf 128108608659625)) (node (node (lf 118208171548823) (lf 117661166649416) (lf 118208171548823) (lf 118208171548823)) (lf 486415151055273996) (lf 15906480269) (lf 1876181)) (node (lf 121506840682645) (lf 3557179428) (lf 122060556427418) (lf 3350935))) (node (node (node (lf 9740205152083120300036) (lf 3178861) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 29140078338083) (lf 140200686117039) (lf 9445746396616225063072)) (node (node (lf 46730922074131) (lf 125355869110316) (lf 46730922074131) (lf 46730922074131)) (lf 216195324652584968) (lf 57729259970569) (lf 16040943787)) (node (node (lf 17593863946248) (lf 126458199326806) (lf 17593863946248) (lf 17593863946248)) (lf 3288719399) (lf 6107619411) (lf 8389615707)) (node (lf 6375858207) (lf 105015777091751) (lf 105180088500219139439820828) (lf 3227925))) (node (node (node (lf 9887797121270329483268) (lf 102264782405656) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 99517145063587) (lf 35738289045536) (lf 486445941139456036)) (node (node (lf 86321931657363) (lf 139650057355316) (lf 86321931657363) (lf 86321931657363)) (lf 8560081976655523119240) (lf 128107132035209) (lf 139104127393965)) (node (node (lf 7969714099905612644488) (lf 2064508) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16040583343) (lf 47834326425623) (lf 2089087)) (node (lf 53328528793625) (lf 106115288703129) (lf 9298167940976811344028) (lf 3309861)))) (node (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (lf 123708011454623) (lf 104466155389082) (lf 140202699612375)) (node (node (lf 3288473609) (lf 123155772080156) (lf 3288473609) (lf 3288473609)) (lf 56627600613411) (lf 11953868503918762827780) (lf 1908841)) (node (node (lf 30238650343447) (lf 138550948364346) (lf 30238650343447) (lf 30238650343447)) (lf 1053944578930204834) (lf 7315497029) (lf 974931)) (node (lf 51129505521691) (lf 864788446912512144) (lf 119311307448473) (lf 141304291885248))) (node (node (node (lf 13221601413) (lf 3277139) (lf 13221601413) (lf 13221601413)) (lf 6644080675) (lf 69823216672815) (lf 123710025212113)) (node (node (lf 1204243) (lf 126455112319016) (lf 1204243) (lf 1204243)) (lf 127005875314855) (lf 179226167279687) (lf 128108541542568)) (node (node (lf 118209782145171) (lf 1638472) (lf 118209782145171) (lf 118209782145171)) (lf 95119232770189) (lf 53331750395921) (lf 1040503)) (node (lf 990879889489084556) (lf 3557064724) (lf 53332555816989) (lf 3326217))) (node (node (node (lf 110511187370117) (lf 3244399) (lf 110511187370117) (lf 110511187370117)) (lf 24741763391493) (lf 140200551866551) (lf 7181492323)) (node (node (lf 29139004497941) (lf 139649520484396) (lf 29139004497941) (lf 29139004497941)) (lf 468400752277356552) (lf 468418346611163144) (lf 59930565189677)) (node (node (lf 119307280507029) (lf 125359358771296) (lf 119307280507029) (lf 119307280507029)) (lf 7449468971) (lf 51132995625029) (lf 8523833403)) (node (lf 12819112095) (lf 104465954168998) (lf 139103322218715) (lf 3227927))) (node (node (node (lf 112710479126669) (lf 117657945423896) (lf 112710479126669) (lf 112710479126669)) (lf 99517413531813) (lf 141300197744825) (lf 1062977070777794724)) (node (node (lf 117108525670547) (lf 116560447045686) (lf 117108525670547) (lf 117108525670547)) (lf 1400875) (lf 8560262138234951729288) (lf 1135037413930401964)) (node (lf 7969822190145161560200) (lf 35737416622125) (lf 531472590289027094) (lf 572024230805094494)) (node (lf 53328528777241) (lf 864792845495992472) (lf 53332690034775) (lf 3309863)))) (node (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (lf 106113677893777) (lf 35738356244511) (lf 1144037465621479582)) (node (node (lf 5436219409) (lf 138548935098396) (lf 5436219409) (lf 5436219409)) (lf 30239724199971) (lf 112713432342661) (lf 7047274569)) (node (node (lf 47832447049751) (lf 117660629778496) (lf 47832447049751) (lf 47832447049751)) (lf 59926672416811) (lf 14832771277) (lf 1007667)) (node (lf 414348759850500108) (lf 3557187603) (lf 6376104027) (lf 3187075))) (node (node (node (lf 1122313) (lf 3342685) (lf 1122313) (lf 1122313)) (lf 11208532131) (lf 96114251522628260181950494) (lf 123710025179297)) (node (node (lf 1812127763) (lf 98967589650476) (lf 1812127763) (lf 1812127763)) (lf 819750800968704162) (lf 14362935495) (lf 7315742819)) (node (node (lf 963870386419851410) (lf 123159530176596) (lf 963870386419851410) (lf 963870386419851410)) (lf 130303739076749) (lf 123709085556937) (lf 8523800679)) (node (lf 2214846487) (lf 34638307680279) (lf 68725987057749) (lf 3162383))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (lf 55528088969221) (lf 140200551833759) (lf 1876069)) (node (node (lf 46732801155093) (lf 109963242962996) (lf 46732801155093) (lf 46732801155093)) (lf 101716705222823) (lf 128107132035271) (lf 59930162339885)) (node (node (lf 119307280507017) (lf 139653010145376) (lf 119307280507017) (lf 119307280507017)) (lf 11879702695) (lf 50583239802948) (lf 68727664902236)) (node (lf 12819095703) (lf 104465886920854) (lf 123709890928797) (lf 3244315))) (node (node (node (lf 112711552966797) (lf 1245208) (lf 112711552966797) (lf 112711552966797)) (lf 125906229469349) (lf 1153027620231119008) (lf 61029808136231)) (node (node (lf 99516071190661) (lf 126456051843126) (lf 99516071190661) (lf 99516071190661)) (lf 10994736881380318609451) (lf 876635) (lf 69826438324271)) (node (lf 87421711769747) (lf 35737416605713) (lf 122060287959190) (lf 572022031244836926)) (node (lf 35736342700049) (lf 1531963) (lf 53332690001951) (lf 3178801))))) (node (node (node (node (node (lf 286725) (lf 3211583) (lf 286725) (lf 286725)) (lf 87046200935750735069642768) (lf 4501284809600976371738) (lf 12913288357932669026334)) (node (node (lf 148437157003280) (lf 98966515908636) (lf 148437157003280) (lf 148437157003280)) (lf 8412526040113757855906) (lf 46734412161093) (lf 131407277777095)) (node (node (lf 117110136348821) (lf 109963645616186) (lf 117110136348821) (lf 117110136348821)) (lf 102815948431523) (lf 15705260236) (lf 140203773485231)) (node (lf 120409073885339) (lf 106114751783085) (lf 119311441764553) (lf 1153061708313116862))) (node (node (node (lf 4630814725) (lf 3293515) (lf 4630814725) (lf 4630814725)) (lf 123708011454617) (lf 69823350956079) (lf 53332689952801)) (node (node (lf 10805715081) (lf 102265856147496) (lf 10805715081) (lf 10805715081)) (lf 10847144912193109426215) (lf 125907840311429) (lf 57731139051561)) (node (node (lf 100615582834835) (lf 138551351017536) (lf 100615582834835) (lf 100615582834835)) (lf 486415151055323172) (lf 13758931085) (lf 2072805)) (node (lf 86322065875085) (lf 3959840787) (lf 14967087323) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 3342687) (lf 40134926082057) (lf 40134926082057)) (lf 24741763391523) (lf 106115691372719) (lf 9445746397716005191840)) (node (node (lf 84672462880915) (lf 116559775957036) (lf 84672462880915) (lf 84672462880915)) (lf 26940786663433) (lf 40136939708425) (lf 7181459499)) (node (node (lf 18143619751945) (lf 139652204838996) (lf 18143619751945) (lf 18143619751945)) (lf 1062946280693858444) (lf 5839167571) (lf 7986667575)) (node (lf 6375596059) (lf 531458844581576726) (lf 68725718556749) (lf 3326223))) (node (node (node (lf 24740957888517) (lf 94568200896536) (lf 24740957888517) (lf 24740957888517)) (lf 88255274378863047984037892) (lf 35738356162593) (lf 57731139018789)) (node (node (lf 83417800140907063963435012) (lf 126455917625396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 128104984289445) (lf 114912455598217) (lf 139104127639725)) (node (node (lf 119309428072601) (lf 1884262) (lf 119309428072601) (lf 119309428072601)) (lf 16040452267) (lf 14832836821) (lf 17249050861)) (node (lf 18144022470681) (lf 106115288719513) (lf 139103053717661) (lf 3326241)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (lf 123705863954589) (lf 12752216218) (lf 140202833862871)) (node (node (lf 11678236816) (lf 109961632350236) (lf 11678236816) (lf 11678236816)) (lf 1368103) (lf 55530236715013) (lf 1071984270166769830)) (node (node (lf 1237015) (lf 125356808634426) (lf 1237015) (lf 1237015)) (lf 129205167055019) (lf 7315529805) (lf 139654017630382)) (node (lf 981871590655615122) (lf 106114751766673) (lf 119311441666201) (lf 141304358772929))) (node (node (node (lf 13221568645) (lf 3244369) (lf 13221568645) (lf 13221568645)) (lf 1335331) (lf 69823216705591) (lf 53332622835744)) (node (node (lf 14027071633) (lf 117659019165736) (lf 14027071633) (lf 14027071633)) (lf 127004935774371) (lf 1026937276964839556) (lf 128108608430249)) (node (node (lf 118209782161559) (lf 123158724870216) (lf 118209782161559) (lf 118209782161559)) (lf 97318390292645) (lf 8707854109071898083468) (lf 1876149)) (node (lf 121506572181645) (lf 3557179412) (lf 1810525) (lf 3178761))) (node (node (node (lf 84122371432581) (lf 3244397) (lf 84122371432581) (lf 84122371432581)) (lf 55528357404707) (lf 140200686117023) (lf 6913040483)) (node (node (lf 29139004465171) (lf 126455380754476) (lf 29139004465171) (lf 29139004465171)) (lf 468400752277372964) (lf 468418346611163204) (lf 130857723322538)) (node (node (lf 17593863929864) (lf 1753174) (lf 17593863929864) (lf 17593863929864)) (lf 4228259887) (lf 5839151123) (lf 8389615675)) (node (lf 3468267126628559306774) (lf 105015777091735) (lf 105181121531399715726917660) (lf 3277077))) (node (node (node (lf 86321394720901) (lf 105563317338136) (lf 86321394720901) (lf 86321394720901)) (lf 125905424130211) (lf 4362469408) (lf 468429893160960036)) (node (node (lf 99516071190675) (lf 102266795671606) (lf 99516071190675) (lf 99516071190675)) (lf 8560118005452542083208) (lf 8560262142083443769540) (lf 1135037413930598604)) (node (node (lf 7969822190145161576596) (lf 2080894) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8781505959783715651750) (lf 52232641372183) (lf 69827243663455)) (node (lf 53330676293663) (lf 101716973658265) (lf 9298154428528259072156) (lf 3211559)))) (node (node (node (node (lf 872488965) (lf 3211591) (lf 872488965) (lf 872488965)) (lf 88521223381137) (lf 1564735) (lf 122610245099679)) (node (node (lf 5435957257) (lf 125354795368476) (lf 5435957257) (lf 5435957257)) (lf 30239724216359) (lf 11953940561512800755716) (lf 7047274597)) (node (node (lf 47832447000599) (lf 139650460008506) (lf 47832447000599) (lf 47832447000599)) (lf 1053944579064422562) (lf 7315628109) (lf 974899)) (node (lf 18143888187405) (lf 3691421747) (lf 123709622395033) (lf 141304291655872))) (node (node (node (lf 11074183301) (lf 3195229) (lf 11074183301) (lf 11074183301)) (lf 2886000675) (lf 69823216672799) (lf 141302345490653)) (node (node (lf 1543675923) (lf 1376296) (lf 1543675923) (lf 1543675923)) (lf 100617059360931) (lf 179227241021511) (lf 128108407095464)) (node (node (lf 118209782210711) (lf 138551887888456) (lf 118209782210711) (lf 118209782210711)) (lf 130303739125925) (lf 53331750363153) (lf 974951)) (node (lf 990878240020267148) (lf 12148056213) (lf 68725718605909) (lf 3178765))) (node (node (node (lf 110512261111941) (lf 3285391) (lf 110512261111941) (lf 110512261111941)) (lf 55528357437477) (lf 140200551866543) (lf 6913024035)) (node (node (lf 46731190542357) (lf 100067638165556) (lf 46731190542357) (lf 46731190542357)) (lf 97318121824421) (lf 468418346611146760) (lf 68726792478765)) (node (node (lf 88520954929289) (lf 126458870415456) (lf 88520954929289) (lf 88520954929289)) (lf 4228243495) (lf 51132995624981) (lf 8255266875)) (node (lf 10671579287) (lf 104465954168982) (lf 123709890977949) (lf 3277079))) (node (node (node (lf 95118293049477) (lf 123155503644696) (lf 95118293049477) (lf 95118293049477)) (lf 95119098552453) (lf 141300197744817) (lf 1892455)) (node (node (lf 86321931657349) (lf 117659958689846) (lf 86321931657349) (lf 86321931657349)) (lf 32438613270563) (lf 8560262142083443769480) (lf 1135037413527748780)) (node (lf 1269787) (lf 35737416622121) (lf 531476438915268630) (lf 572024230805094462)) (node (lf 35736342732817) (lf 833265998702641304) (lf 69825498701915) (lf 3195179)))) (node (node (node (node (lf 1409392645) (lf 3162443) (lf 1409392645) (lf 1409392645)) (lf 123705863938193) (lf 69823350956091) (lf 1144036915530088606)) (node (node (lf 9731940489) (lf 139648446742556) (lf 9731940489) (lf 9731940489)) (lf 56628540137507) (lf 125908377215173) (lf 7047274537)) (node (node (lf 10256632915856673923090) (lf 123158187999296) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 59926403964965) (lf 15906513101) (lf 811091)) (node (lf 414347110381682700) (lf 3959873587) (lf 6241869907) (lf 3195139))) (node (node (node (lf 22541666164741) (lf 3162463) (lf 22541666164741) (lf 22541666164741)) (lf 11476967587) (lf 106115691405495) (lf 141302345474265)) (node (node (lf 3422740499) (lf 100067101294636) (lf 3422740499) (lf 3422740499)) (lf 1035923583082487970) (lf 15436677319) (lf 7315742763)) (node (node (lf 1253401) (lf 125358553464916) (lf 1253401) (lf 1253401)) (lf 792728653582860428) (lf 123709085524113) (lf 8523800663)) (node (lf 4228128799) (lf 30239992635415) (lf 53332555767837) (lf 3211535))) (node (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (lf 29140078338053) (lf 9371810785588751483038) (lf 59930162520133)) (node (node (lf 29139004465157) (lf 116560312827956) (lf 29139004465157) (lf 29139004465157)) (lf 97318121824393) (lf 114912455614601) (lf 68726792233005)) (node (node (lf 119309428007063) (lf 126459138850916) (lf 119309428007063) (lf 119309428007063)) (lf 12819243183) (lf 50583239802900) (lf 8389607532)) (node (lf 14966579351) (lf 106115288719541) (lf 139103322218701) (lf 3277083))) (node (node (node (lf 918828891648401540) (lf 138548666662936) (lf 918828891648401540) (lf 918828891648401540)) (lf 125905424130181) (lf 1153027620231053472) (lf 4353927054535982596166)) (node (node (lf 117108257235077) (lf 1490998) (lf 117108257235077) (lf 117108257235077)) (lf 10994736881380318601250) (lf 181426532859980) (lf 69826438291503)) (node (lf 102815008792731) (lf 35737416572945) (lf 118761685827734) (lf 140203773386943)) (node (lf 53328528744465) (lf 549473243359494186) (lf 69825498701855) (lf 3211569))))) (node (node (node (node (node (lf 286739) (lf 3244351) (lf 286739) (lf 286739)) (lf 87046201075363972919820304) (lf 105015911211163) (lf 12913288357382577635358)) (node (node (lf 1302673) (lf 100066027552796) (lf 1302673) (lf 1302673)) (lf 8412526037914533249156) (lf 55530505183301) (lf 131407143297191)) (node (node (lf 7822122132367603810436) (lf 116560715481146) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 129204227498147) (lf 1679437) (lf 140203773452463)) (node (lf 102815008776339) (lf 106114751783081) (lf 119311441764505) (lf 140203706269886))) (node (node (node (lf 9463472261) (lf 3342667) (lf 9463472261) (lf 9463472261)) (lf 123708011454609) (lf 69823350956063) (lf 53332555735073)) (node (node (lf 11879456905) (lf 105564391079976) (lf 11879456905) (lf 11879456905)) (lf 10847144912193109418018) (lf 125908377182341) (lf 7047028777)) (node (node (lf 118207768879251) (lf 139650862661696) (lf 118207768879251) (lf 118207768879251)) (lf 486415151055323148) (lf 15906611405) (lf 2072789)) (node (lf 121506572230805) (lf 1482805) (lf 14832853147) (lf 3293443))) (node (node (node (lf 9740061028098951421956) (lf 3195235) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 29139809902627) (lf 106115691372703) (lf 9445746397716005126304)) (node (node (lf 1220629) (lf 117659287601196) (lf 1220629) (lf 1220629)) (lf 26940786647049) (lf 44535120453641) (lf 16040960235)) (node (node (lf 17593863946260) (lf 123159664394326) (lf 17593863946260) (lf 17593863946260)) (lf 1433647) (lf 6107603027) (lf 8523849851)) (node (lf 4228112407) (lf 531454995955236886) (lf 68725718556701) (lf 3178773))) (node (node (node (lf 42334217805837) (lf 98966247473176) (lf 42334217805837) (lf 42334217805837)) (lf 88255274414894044026257412) (lf 4362584112) (lf 59930162274341)) (node (node (lf 83418980732527781374738436) (lf 1474612) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 6789194545579406164104) (lf 128107668906181) (lf 139104127590573)) (node (node (lf 119309428007049) (lf 138553901154406) (lf 119309428007049) (lf 119309428007049)) (lf 12819226791) (lf 990910679573102740) (lf 16980484317)) (node (lf 35736342749213) (lf 101717107875993) (lf 139103053652125) (lf 3178789)))) (node (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (lf 106113677910169) (lf 104466155389082) (lf 123710025162911)) (node (node (lf 1187857) (lf 116558702215196) (lf 1187857) (lf 1187857)) (lf 25841275035683) (lf 55531042086981) (lf 127558852591782)) (node (node (lf 30238247673875) (lf 126456320278586) (lf 30238247673875) (lf 30238247673875)) (lf 129205167022243) (lf 5436448781) (lf 1007735)) (node (lf 981886983952621714) (lf 106114751733905) (lf 123709622493385) (lf 141304224555201))) (node (node (node (lf 10000375941) (lf 3342673) (lf 10000375941) (lf 10000375941)) (lf 2617548835) (lf 69823216705583) (lf 53332488618016)) (node (node (lf 14027202705) (lf 123156577386536) (lf 14027202705) (lf 14027202705)) (lf 100617059377319) (lf 1630279) (lf 128108474212521)) (node (node (lf 100615985488019) (lf 125357748158536) (lf 100615985488019) (lf 100615985488019)) (lf 97318390292621) (lf 1712209) (lf 1745077)) (node (lf 720662262378037388) (lf 29140413874196) (lf 53332555817045) (lf 3211529))) (node (node (node (lf 92918464454789) (lf 3309933) (lf 92918464454789) (lf 92918464454789)) (lf 55528894275619) (lf 105015911309487) (lf 7181475939)) (node (node (lf 46731190509587) (lf 1409068) (lf 46731190509587) (lf 46731190509587)) (lf 468396903785332744) (lf 360328107062231048) (lf 1941613)) (node (node (lf 88520954929301) (lf 138552827412566) (lf 88520954929301) (lf 88520954929301)) (lf 7449485359) (lf 12470404365078758055954) (lf 8523833451)) (node (lf 10805829787) (lf 105015642742935) (lf 105181121517887267174711324) (lf 3326229))) (node (node (node (lf 95117487743109) (lf 109961363914776) (lf 95117487743109) (lf 95117487743109)) (lf 99517413499043) (lf 106115691389105) (lf 486444291670442020)) (node (node (lf 117108257235091) (lf 105565330604086) (lf 117108257235091) (lf 117108257235091)) (lf 8560118009301034123400) (lf 7969930299079227113608) (lf 1135037413930598572)) (node (node (lf 7969822186296669536392) (lf 139654889193596) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1450033) (lf 531476438915366982) (lf 69827243663423)) (node (lf 18143888220177) (lf 106115288604825) (lf 9298167940976408625308) (lf 3227943)))) (node (node (node (node (lf 1409359877) (lf 3227975) (lf 1409359877) (lf 1409359877)) (lf 106113677893785) (lf 35738356244535) (lf 140202699612319)) (node (node (lf 3288604689) (lf 126454307012636) (lf 3288604689) (lf 3288604689)) (lf 56628003282983) (lf 11953940565911115702276) (lf 57731273498697)) (node (node (lf 30238650327059) (lf 109964048269376) (lf 30238650327059) (lf 30238650327059)) (lf 1417261) (lf 7315496973) (lf 1007715)) (node (lf 144131132739452940) (lf 3959857203) (lf 1008925627905638600) (lf 141304157438144))) (node (node (node (lf 13221798021) (lf 3244381) (lf 13221798021) (lf 13221798021)) (lf 3422904355) (lf 96111964126363120197550110) (lf 123710025212065)) (node (node (lf 1812111379) (lf 138549740404776) (lf 1812111379) (lf 1812111379)) (lf 127005875298467) (lf 179227241136199) (lf 1925227)) (node (node (lf 819742003801809042) (lf 139651399532616) (lf 819742003801809042) (lf 819742003801809042)) (lf 130303739125901) (lf 1513254010118275088) (lf 974935)) (node (lf 990879889489035404) (lf 101167217803412) (lf 68725718605853) (lf 3195149))) (node (node (node (lf 92919001391241) (lf 3309935) (lf 92919001391241) (lf 92919001391241)) (lf 29139809902597) (lf 140200551866527) (lf 7181459491)) (node (node (lf 29138736029701) (lf 102266661453876) (lf 29138736029701) (lf 29138736029701)) (lf 101716168335525) (lf 128106595147973) (lf 68726792429645)) (node (node (lf 101715631349911) (lf 1835104) (lf 101715631349911) (lf 101715631349911)) (lf 7449468967) (lf 46734814781461) (lf 2072701)) (node (lf 12819095707) (lf 101167352037526) (lf 121510733455517) (lf 3326231))) (node (node (node (lf 112710479093893) (lf 125354526933016) (lf 112710479093893) (lf 112710479093893)) (lf 125905692598437) (lf 869299194036617376) (lf 61029942616135)) (node (node (lf 99516339658901) (lf 123157516910646) (lf 99516339658901) (lf 99516339658901)) (lf 32438747488291) (lf 8560262142083443753096) (lf 1957999)) (node (lf 10404368998033204142098) (lf 35737416605737) (lf 122060287959238) (lf 572024230804963390)) (node (lf 53328528777233) (lf 864792845495894168) (lf 53332690034719) (lf 3244331)))) (node (node (node (node (lf 2483134469) (lf 3195211) (lf 2483134469) (lf 2483134469)) (lf 123708011454621) (lf 35738356211759) (lf 1843297)) (node (node (lf 10805715085) (lf 94569274638376) (lf 10805715085) (lf 10805715085)) (lf 56628540203047) (lf 117111478853765) (lf 57731273269289)) (node (node (lf 10256777031044749778962) (lf 125357211287616) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 26941055082509) (lf 14027432077) (lf 811059)) (node (lf 88521223397525) (lf 3691405347) (lf 6241869851) (lf 3227907))) (node (node (node (lf 40134925950981) (lf 3211615) (lf 40134925950981) (lf 40134925950981)) (lf 11476983971) (lf 106115691405487) (lf 123709890896033)) (node (node (lf 10134659219) (lf 102266124582956) (lf 10134659219) (lf 10134659219)) (lf 1035927981531652258) (lf 15436792007) (lf 7449960547)) (node (node (lf 18143619768341) (lf 126458065109076) (lf 18143619768341) (lf 18143619768341)) (lf 1062946280693907620) (lf 123159329734856) (lf 8523800631)) (node (lf 6375612447) (lf 34638307581975) (lf 68725987057741) (lf 3244303))) (node (node (node (lf 900803498022609028) (lf 3219847) (lf 900803498022609028) (lf 900803498022609028)) (lf 55528894341157) (lf 9371810785588483047582) (lf 59930162520101)) (node (node (lf 46731190509573) (lf 117659824472116) (lf 46731190509573) (lf 46731190509573)) (lf 101716168335497) (lf 128107668906183) (lf 13429720636300764741676)) (node (node (lf 101715094446217) (lf 1867876) (lf 101715094446217) (lf 101715094446217)) (lf 16040468655) (lf 46734747664404) (lf 8389607516)) (node (lf 14966841503) (lf 101717107974313) (lf 123709890863261) (lf 3326235))) (node (node (node (lf 253969) (lf 139648178307096) (lf 253969) (lf 253969)) (lf 99517413499013) (lf 9445602264933327044768) (lf 4353927054535982596134)) (node (node (lf 117110136316053) (lf 138550679928886) (lf 117110136316053) (lf 117110136316053)) (lf 96218878664867) (lf 1794253) (lf 1648378493627318318)) (node (lf 120407194837147) (lf 11215841098488869093392) (lf 999917878962077846) (lf 140754603065566)) (node (lf 53330676293657) (lf 549473243359494170) (lf 69825364451415) (lf 3244337))))) (node (node (node (node (node (lf 141839281831940) (lf 3277119) (lf 141839281831940) (lf 141839281831940)) (lf 88521357631641) (lf 104466155389082) (lf 123710025195735)) (node (node (lf 1433745) (lf 102265050841116) (lf 1433745) (lf 1433745)) (lf 8412526040113556504708) (lf 55531042054213) (lf 130857454854342)) (node (node (lf 7822230218758660702340) (lf 117660227125306) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 129205167038635) (lf 5436448837) (lf 139654017663206)) (node (lf 120409073901723) (lf 106114751766697) (lf 123709622509769) (lf 141304359002337))) (node (node (node (lf 10000343173) (lf 3178833) (lf 10000343173) (lf 10000343173)) (lf 8265006124671624773776) (lf 34638576148527) (lf 53332622934096)) (node (node (lf 14026940553) (lf 109962437656616) (lf 14026940553) (lf 14026940553)) (lf 96218610196643) (lf 1026937276964864197) (lf 128108608659657)) (node (node (lf 100615985504407) (lf 116561655005256) (lf 100615985504407) (lf 100615985504407)) (lf 486413501586505740) (lf 14832738445) (lf 2072757)) (node (lf 121506572230797) (lf 29140480991253) (lf 14967070875) (lf 3326211))) (node (node (node (lf 9740205143287027277828) (lf 3309923) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 55528088969251) (lf 140200686117047) (lf 9445746397715736690848)) (node (node (lf 29138736029715) (lf 123156845821996) (lf 29138736029715) (lf 29138736029715)) (lf 57727649128457) (lf 44535120437257) (lf 15906726059)) (node (node (lf 13745371906056) (lf 125358687682646) (lf 13745371906056) (lf 13745371906056)) (lf 3288719403) (lf 5704933395) (lf 8389615723)) (node (lf 6375596055) (lf 531458844581478422) (lf 68725718491165) (lf 3195157))) (node (node (node (lf 9887797112474236461060) (lf 100065759117336) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 95119098552483) (lf 4362584096) (lf 486445941139456068)) (node (node (lf 83418980840614172431630340) (lf 138550545711156) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 8560118009301034123428) (lf 128107668971721) (lf 130307497500845)) (node (node (lf 6789122479188201341064) (lf 139653412798566) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 16040452263) (lf 1761367) (lf 140754468831452)) (node (lf 35736342749209) (lf 106115288703145) (lf 9298167940976811344076) (lf 3260709)))) (node (node (node (node (lf 10872832132) (lf 3227973) (lf 10872832132) (lf 10872832132)) (lf 123705863954585) (lf 12550750362) (lf 140202833862815)) (node (node (lf 2214731785) (lf 117658213859356) (lf 2214731785) (lf 2214731785)) (lf 30239321546787) (lf 55531042021381) (lf 130857387475110)) (node (node (lf 47830433718291) (lf 1523770) (lf 47830433718291) (lf 47830433718291)) (lf 1053937981860438178) (lf 6241755205) (lf 974947)) (node (lf 1286173) (lf 797232803100295312) (lf 123709622493337) (lf 141304291885280))) (node (node (node (lf 11074117765) (lf 3227987) (lf 11074117765) (lf 11074117765)) (lf 2885984291) (lf 69823216705567) (lf 123710025212121)) (node (node (lf 7674638256168252833928) (lf 125355600674856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 127005338443943) (lf 56630687899719) (lf 128108541542600)) (node (node (lf 118208171532435) (lf 126457259802696) (lf 118208171532435) (lf 118208171532435)) (lf 130304007577771) (lf 53331750395977) (lf 138553767657652)) (node (lf 990879889489084564) (lf 29140413874196) (lf 68725987057755) (lf 3227913))) (node (node (node (lf 92919001325701) (lf 3211631) (lf 92919001325701) (lf 92919001325701)) (lf 29140078370853) (lf 105015911309471) (lf 6778806307)) (node (node (lf 46732801122323) (lf 138550008840236) (lf 46732801122323) (lf 46732801122323)) (lf 468400752277372936) (lf 468414498119122952) (lf 68726792478821)) (node (node (lf 101715094462613) (lf 139652339056726) (lf 101715094462613) (lf 101715094462613)) (lf 4228243499) (lf 1744981) (lf 8523833435)) (node (lf 10805829783) (lf 855785096552431766) (lf 123709890978005) (lf 3211543))) (node (node (node (lf 95118293082253) (lf 116558433779736) (lf 95118293082253) (lf 95118293082253)) (lf 125905692565667) (lf 106115691389089) (lf 486445941139210276)) (node (node (lf 99516339626131) (lf 109963377180726) (lf 99516339626131) (lf 99516339626131)) (lf 8560118009301034107016) (lf 8560226109437932765320) (lf 1067481769849749676)) (node (lf 7969822190145161576584) (lf 26941189365801) (lf 531476438915366934) (lf 69826438225983)) (node (lf 35736342732825) (lf 864792845495992488) (lf 1826911) (lf 3260711)))) (node (node (node (node (lf 2483101701) (lf 3260743) (lf 2483101701) (lf 2483101701)) (lf 123705863938201) (lf 35738356244527) (lf 1008928926708973726)) (node (node (lf 5436088337) (lf 1277980) (lf 5436088337) (lf 5436088337)) (lf 56628540153895) (lf 125907840344261) (lf 57731273498665)) (node (node (lf 47832446984211) (lf 116561118134336) (lf 47832446984211) (lf 47832446984211)) (lf 26941055131685) (lf 3984911095072614285324) (lf 1007699)) (node (lf 414348759850500116) (lf 3557187619) (lf 1794139) (lf 3162371))) (node (node (node (lf 7231862348606289805445) (lf 3277149) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3615787041520735256611) (lf 96114251527134608856825886) (lf 123710025179345)) (node (node (lf 5570207763) (lf 139649252048936) (lf 5570207763) (lf 5570207763)) (lf 127005875364007) (lf 127008023060679) (lf 7449976939)) (node (node (lf 963857191877664914) (lf 117661971955796) (lf 963857191877664914) (lf 963857191877664914)) (lf 97318390243469) (lf 1513262256791060496) (lf 974903)) (node (lf 2214846491) (lf 1499191) (lf 53332555767885) (lf 3326221))) (node (node (node (lf 110511187435657) (lf 3342703) (lf 110511187435657) (lf 110511187435657)) (lf 55528894308389) (lf 140200551833775) (lf 13060772241828668530722)) (node (node (lf 46730922074117) (lf 105565196386356) (lf 46730922074117) (lf 46730922074117)) (lf 92919941079177) (lf 110514274869385) (lf 68726792429613)) (node (node (lf 119307817394327) (lf 138553498501216) (lf 119307817394327) (lf 119307817394327)) (lf 7449600047) (lf 51132995510293) (lf 68727732019293)) (node (lf 14966579355) (lf 855785096552431766) (lf 139103053766813) (lf 3195163))) (node (node (node (lf 112711552835717) (lf 126454038577176) (lf 112711552835717) (lf 112711552835717)) (lf 99517145063557) (lf 1153027620231119024) (lf 61029808365639)) (node (node (lf 117108525703317) (lf 125356540198966) (lf 117108525703317) (lf 117108525703317)) (lf 10994736874783114616866) (lf 876621) (lf 69826438324327)) (node (lf 10404369013426501148690) (lf 26941055115281) (lf 999917878962077846) (lf 572024230268092478)) (node (lf 53330676293661) (lf 864792845361676440) (lf 69825498701911) (lf 3309867)))) (node (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (lf 106113677861009) (lf 35738356211743) (lf 53332690051153)) (node (node (lf 11879456909) (lf 98967321215016) (lf 11879456909) (lf 11879456909)) (lf 10846928735012546469922) (lf 125907571875973) (lf 7047258185)) (node (node (lf 10256777044239291965458) (lf 126456722931776) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 59926672416805) (lf 14832738501) (lf 679987)) (node (lf 88521223397517) (lf 3691405331) (lf 6376087579) (lf 3252619))) (node (node (node (lf 22541666230281) (lf 3277151) (lf 22541666230281) (lf 22541666230281)) (lf 93469629776035) (lf 106115691405471) (lf 9445746397716005191888)) (node (node (lf 10403094675) (lf 105564659515436) (lf 10403094675) (lf 10403094675)) (lf 1384489) (lf 1646665) (lf 8255299691)) (node (node (lf 13745439023113) (lf 1736788) (lf 13745439023113) (lf 13745439023113)) (lf 1062946280693907596) (lf 114912656949392) (lf 7986798679)) (node (lf 2080595991) (lf 279253416822489110) (lf 53332555702301) (lf 3260687))) (node (node (node (lf 900812294115631236) (lf 85772107743256) (lf 900812294115631236) (lf 900812294115631236)) (lf 55528357404677) (lf 9371806279240076607646) (lf 55531981545509)) (node (node (lf 46732801187861) (lf 123157382692916) (lf 46732801187861) (lf 46732801187861)) (lf 128105521160359) (lf 119310502125705) (lf 13429788191944845393964)) (node (node (lf 119307280490633) (lf 138553766936676) (lf 119307280490633) (lf 119307280490633)) (lf 11745452199) (lf 414377900465750036) (lf 68727664902236)) (node (lf 8191210140627843104918) (lf 101717107974297) (lf 139103322218653) (lf 3178785))) (node (node (node (lf 385041) (lf 92369446043676) (lf 385041) (lf 385041)) (lf 125905692565637) (lf 1153027619828400288) (lf 4353900032388126785574)) (node (node (lf 99516339626117) (lf 139650191573046) (lf 99516339626117) (lf 99516339626117)) (lf 102816082665643) (lf 1925325) (lf 1648386740300103726)) (node (lf 102814874558611) (lf 11215908654132681342992) (lf 122060220711062) (lf 140754603065534)) (node (lf 53330676293649) (lf 549473243359428634) (lf 69825364418591) (lf 3309873))))))
set_option maxRecDepth 524288 in
private def p2449839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e065a9896a96ff104c37a877296fb07640454b7b821615ba5bcc51f0a3213aa5bbc4450886022a5bac78b0c16191c29d8b6696e7097412788ae96e30e4c4d04b6f96de1a9434c88b096df229c34d892e93c70e344f1445988ae11640454b6d825605ba5b3ca1b0f012c862d58b670492096c3ae876116a21b6c0678b2096d71cdc47d4b698eba1c5c2ac4b678b562d6a5b2c5430ae12d8e36b895c96c314042f34b5f80aa022a5aec2af0e0a1a225adca5507512d6652a89a096af00e416645ed80720b222f4c5ed09fa17a25aac71307552d4e3a2875c96a329541d54b4f82162d362f7857896971b241874b49860e140a5a3c26706060cea5a2c303047d2d0e02c82ec8be315242f8856c96831d143ba4b3d80de2cf259fca5314be2cf610981b49677216c3cb8006901f21644074b398226051a59bc10b0ae12cd608681468f5f21643d749e987c227a2599c0df16632c141d54b2f8e962cb62e0875c96570f9c1da4b29904a13ea593c28b07b12c961c983c4964714cc26849eb87aa0f4c1b289ea89bf15e426f857e96431d243a38984963f03640a54b1d81e62c6e074800e9633016c2784b178ca2194c4c24b158b72156a589c03916052c4638b855a961f0e4c1d44b0d822204344c74b0b84ae27e2584c28b07a92b762438adc960f0eb4582c71f0ab52c0e14582ce9603044c3a183c295ff12bc33f4afd87162bee1c1808a95f307c431647bb8f76020a57bc0c507552bd61ba846a95e702fc0c64af183ae0632577c07906812bb629a8083104e216c3dc4aeb8dd22aca574c2b107a12b9e0fb846a95cb150c2ad4ae381a62b22570c13107a92b7e39b88fe903f207c27d4add8c96199a56dc12b0af52b660fe8144955f03045574ad781be2b562dd8ace95a719ac38d855c95a3121c4eb4acf890e1582566c12b07a52b2e20983d0959307c4563c04302952b1610a81b4958704ac1f283d2958301e40da4abf81b2157255ec52903692aee0a982e49573048c0074ab785520f4255ac25105a1208641b87a389f61e8c4104ab380f20d0a558c293084e0f02557c1d303192ab6021814695571d7c38a866895530c1c1a04aa7872a26824d6c20f13592a9609583d4954712dc353868c95431d0414b83c0953f1aa41734a9d8cd21c543ad4a9b8d2e0a5c1654a99852e1a741664a9781b20ec2144c43b08150a0e141800b05112a5605f8a938b4a062a548c21f071a0fb423e4a8f810610e4403c7bf10a6201a546c0a901151f1600380e50f2e216c3e24a8b84fe09bc0074a89824e022a543c2b10d192a16028849d09e12a0e054835d01151e663cc881b09f52a060958a0294ff0e541d44a7d8c9619a253dc3c30782045c14e829b131d29e642e879a94ef12f435584b894eb1d143ad43af872a0eba539c091011e11a2538c6b70d7a199a537c1d70b4e1862536c5430add29ae2678093099529a61098a67840e022a532c0d90ef30eac38f855c8eef1de4386877694c71d441fd4a618e261c643ba4a5f80de294a52ec7150cd5296e39e842b078529661c082e494af1bdc3b84a558e321d72529ca4114a3022c527c17b089e102a520c2ff1481293617f8a30949712dc2bf4a4982fe030a523c303080d291637485029487207427d4a41889a102251fc44f011528f6355891e947711140454a3988a611540454a378f0e182c3c04a3588562492519c40b146305ec0454a2f84ce0b92516c303081d28ae229896a945305fc00747a98faa13ec3d4882493e710f44f94a278bee1dd2512c1cd1447102c2078a0f83a2283a510c3810115287e22883d286530ab422683ce85f70c8419486bb05f5287607b889694371124225808a94330bb411c82ee942f10ec1e94a15855a022a509c303067928462c9821702dd283e1b0808a941b09ac1754a0b88b20f4a504c2b105d5281e3e9881790a6205a502c77f12d5280e25b857a94031d1436b875a93ff1d2c3ae49fd85520f524fdc9d105dd27e61c983ac93ef1cdc4fac393078127564ea811c93e710fc04549e9855a27a24f8c00f13df0aa41e749ed86b627ae0e8808a93d3110c1e749e78b2224fa4f2c385055a0bb24f1c38501152786135800e93bf110420549dd82de276e2c9895493b311043c049d78a8615724eac7cf0faf21743eb49d3870e09c41f382e493a323341c38920939f1644076816c939b16ec2b047f390ba1fca4e5c64b0d2619aa4e4c0ed001d271e1118954938b1e1c48d49c38b26088c0b747ef8e4e1cb44a0429f853e1f4c42987ee9383075c0c549bf88561dd24dec08309f61eec4ddc85d103926e62dd81f70c5126de3548688936b074c060813493670a5c33e49b18bba174c28149af8b8a1d724d6c221011526ae3a0867d0e3a0f124d4c06f0685269e40c87c381061ea43e149a5841a087c04549a38b8218a24d0c24f0751267e12e83a8857b08f415e499d84220894045499b890215724ccc2570751265e1ca83aa932b0d0c19f823b0625264e0fe84669323094c334498f800e020c3cd885d0f7526361ca839312061144477498b800e1e7e3cf879c93130e4c1d54987891a261600384fb0f3a216440f49838e961d6a4c0c405067d25fe10d820b011525f610e847a92f709a413b800e92f3175c4bbc5e50a0525d608c85f9083e25ce2b7871f078525c62d885f10c5125be4ae869312c5) (ReplayFast.packedGroup 6 0x1c3ce88590fb21e9c40488250e9616cc2e18bbb09f610a43618bdd82ea10025edc0cf131d2f6607480f3178b003c5d5c303081117ae5e285eb17560cc42044bab975606c22f5c06f167a0cfc07480f30bd52f4e19a8408949b06c4526833a979701e42814bc5868601bc1a1833d00e60bfc181808b001e05ec074812101852f0e2dc89fe97831b9c370850297771d2c1c983c307f60ff44cb83a9045e02e40df80e10f3f05d4003879f0fb12ede29d8640903b13ec37e881d10ba213a5d8c06f167a2eb4062824113f12eb60d8840506752c86133800e834f2c840d388cc97530e341c284790412022a0d3c1a717812e0609983d294771494293833e92fb037c5a841a98d4224720d3c1a7035224845c08383071628ec2d5897d043a0f8c23c863b0c66022c09381df034a05aa5c0c21d0b562e044d84b9d80de2dda557caaf02d52e0622385ab17012e4602d817096eb218412b8874835324840d385ab03522f0a57dc05716ed26c623a83e312fb2f4443c486b81b22c1a0d4c1a90716294a2f4c25712b906a63aa854f08762ea42f385250b560e945598241035211d41f085e9018a2c1a2f4c1a90bce149c292833f156608ec28c8bb715f617a414245eb8606003a2f4c343005217aa238c6c50efd069e59081a71199088e0c5840a835711044b541a78b56088c23885e910d62efc2d5897d034e2f4443641a7831e16ac4ff8869173a036435a8b070ab6158412087170a86120c3ac8907175a1b34451838703560cf41a18301060a01bc0d38073179525f62d5897d10da03645ba89b1060e2e445dd833a92fb2dd44d88bc517621e2c4be486b844616ac4358bd181b22d42111c471126224842f485ab13fe243c2d58b330446225a5d6cb070ab6095412285470a8a26124e1c5ff0bfa26f2111c9c307160e0c3aa854f0446022c4f98bd093871d542a7822309b606ac3aa854f04462ec44e18bac978b26c41838b91067d270e4e189f2976316ac36687590e2e1d142ac848713621b844b04a47971615622f4cb210bd223320d4c21903522eda519cbb10105130631384c10ad917a62d589ff121e24843aa854f0bd2291c5e2838b070628ca523c921148e1d542a785e903560e945e98bb7043201bc23a8ba9035a0fcc2f3817f168e14945598bd584e6003a523c9210eaa153c2f481ab04462f4c5238ba900de179c0d6851902fe17ac0258525001e0c0c19f4bd397a627ca5e5c00f011604bc0614bbd810608045d8c7b910b61f7a57dc1ad068605fc54549c380de26040d644719642248457d8471119a16ac5df89c317962dd61c58383011627cc0bd840d060e26c24e1c21d0b560e944e183f308fe11d43c58b7517852e7e043808508bd2dd610e89f300de16ac0d581ad080a260419d86cd04821d64583874501b221f24e1c5ab0a9e1d545e185d3043a270c4f98bbc938714ec02c85ea88e311c446644db8f162e7a238c7550a9e088c2388ba716ea2b7a238cbc1179611c41c383830716136c3aa854f04462f52274c1290c1a15da26dc5930eaa153c111841308e611b44f9808b143623ec0ee81d90c8e270c26d84e9072616ac4ff8bb112260f043a2877305162f5e37a868a88e311c447d8393112e037c1d54bc18b562efe599889688e32f2c2388bbd93622ee61838408975b16ac4b589b10e8a0c1c3ac840d0d9a069c19f457d896e15f2238c5ab13fe0e943aa854f08e22e3e4f9890e88e3164c111853b00ae02bc2f5806f00da168c3238471138605c405e810895f72c844908bc1119a1d542a785e9178a2ef45c7820915f61d542a785e9171e06a45e28bbd178a16ac4ff87550a9e2edc4874b8f978a2ef42d589ff0eaa153c2f48b8f070628cc4874b8f978a2ef42d589ff0eaa153c2f483a508ea06ac1f98bb9175a1ab45c74bbd8eaa153c2f483a504320e2c0378bbd177d2f162d58bc517a71d542a785e9010e08641c5806f035606b42d285e709fe14944c0899497832c845e088cc979b042c5e3c03902d12f063aa854f1242088c5e38bc1179a0e0c5e94bd597a2022a5e9c5ab13fe1d542a785e90116243c5e8c17b081a0c0c1968b1d03592f3e21b8807900e020a3dfc8530f7d2f363aa854f12422f1c5e08223148e2f2e2d58bc2979315ac33f4bc7978216ac5e2c9f3178727fc4874bc18eaa153c2f482230716015c0378bbf815e14642f385a5035a1d542a781ab0bd12ef610c805907e611d25ddc241160d2ee63aa854f0bd216ac4ff81ab176e21a447580d913f2156c2b082410e2e12043ac86cd0cca19c44854bb78bd22eb40d0820901160bfc20641ab8b5603140d58b070ab6090438b83430d9a1d6256fc73115bd2ed612b88c8948f17a45d680e9034a03cc523800e975b2ea45d68bb38a4a179a5d8c9ff11d6228c4868baf87262a825c7c8eb171e242a5d6c5e91752179c29381ad1757293419f4ba98b4a102a5d3c7350e6e23ca5d2c909122617dc4834ba380de06b22f5c0af0a4e01bc2f54ba181b2217a5cfc44108f52e764d8888696eb161c5ba4b9b87da11fa5ccc393133125f6220830712fa10341c1838b14612e5e25b8574972b150c2ac4b9380e609cc1a04b91834e103a5c7c3930ec22da433283a8971b196c3904b8b8e3615543354b89825615e25c3c3d307a2049c50a4b85855a0f42111c215044617a25c1c0330211)) (q (ReplayFast.packedGroup 6 0x319e633855b106f31ec41b4c998596005c1674c9781de325607f800e98c71c9c6314c9388363052648c0430599323e2d68628991b194c33f45f58bea18a23c6c7890f1a25624e2c9c51249322e4b5878712a9322628485070ac1321e372895c990b00ec0a5484796521e643d3880b0742211c2494c838926275a640c5110ac131fe01d802305a131ee2ad850f0ab920de3d188370b951fae3f5883d18f60a9263ec78d12a931ee3a8842b16021dd4633860098f315143904c7786da0b2a63ac1e70832119a639c7b90bd6202c3e98493000200ec08f814698e30dcc20b846498df2484636c78912d531ae474878911ad31a641e8600885f1d4462e842f0289319e2a285990ab5318e3918c6311c931962fb811e98c703641ca85e9075916862a285ad0be61682630c5430a8e317e203811e885f1d440e3842e98bb06ec0de877498b30e8462c4c5b8ea217ec2174c59848e193c5c5872098af09f41da4c5588361dd2629c41308e931462a285ad0ab510be2178774989f1e643d94c4d88fe11e42228afc976b093c5da4c4b895a1bd43434c498bf6047a623c423084a1e92622c5350f32209a621c7510836289a620c1fd03de224261fc0d30b76156a61ec365057530ee3a88a269873033c0708984986f0d743844c35890e19aa619c5ad0b6e2ca2618c1ff048a09545ed4c2f8a6614bc6124a278e76289a616c7a5102a12ca615c741052e1a5c614c64b0cfd309e351848715a530962f985fb1379308e01d82cc9843151c2ad4c1f8dd21b8c2814c1d81b20eaa60dc08310aa1bf260cc5ef0c85305e36080070fee0bda4eac0b913aa05d260ac37508c930461498c1098272c043df84130bde1e02608c28f1619303e2448560981b0a3c12182cc934f269c25a4c0b810a0e3a604c25305a1301e39e83c0980b1c043434c038b8207dc0cb4c0192a21a844564bff83a6030409c4bfd8e8a2d0423384650eba06f42cc8601012a210e3e1884297f71c043654a21871228825afc0ed024606140b3832916bd2fe621d83e308ea2bf409383d297ef0e1c1f6847497eb1bac1a14bf38aca2fc605f840a97df11442084bed83060a225f1c3970732262a521c17b089e103242ec4510811216e02680ae90b30e0c1c5884490a7193439047bd8be617dc59487a30f7a1e9c423c64f0e4106160908185018521164f9808b02f61032420c7610eb616d42e38747103d20ee0b881670b0a04e2419c393078506260c4800e90132cec4c587e5103e1b5413147bf8e861efa3d3c8090f4d200640488008fc720243f147dd90121f723eac8090fa91f3640487cc8f6f20243db47b190121ec227dc84109f5020e4208082800f210400347a190a61e823f3c8530fcd153642c854c8fdb21643f647d190b21f423e4c8590f91205642c88148f8321743e0483190ba290a3cdc85d0f3520be42e8832901b217440647c790ba1f1a3dac85d0f691ee642d87b89047216c41d4657908e195a3e0c8450cad1536417854c8f7b20c42a644fb904613ea041c7c101051ee63dc80828f4b1ef404140078f4a001a3d0c7a1000d1e9e3d3800694f71cfc53d4b8787ca2e1a4bac74312e92a162c88a8497a71b8c5544bad8d2629f252dc39b14b527961f089e4969711443c242bd86be0af254ac363169506960d28a9496ab192c33e4b1996221d7253cc78b0c16190a0bcc17912fb17144be417982f2225a43ec4b70d0d1efe2a181130add1b0e25b8b188bd71efc0414407800e29e43e743318f162552189c73112d505e61988921074a153c0d385eb080e0c4c23a83e10d8611ec3c5887d0e8a243c1ca89970eb60ea406280d90d9a09045ba81b5035e2acc19e806f00e605e2403c399072e09544c54435900e10d243ec913137621f2189c443088a2ddc03781b1036a02fc083818d001600cc28083128d87101c19885eb1242069c36149b181b22d52361c6c3175a24242dc89b0975b27fc4cb85b901b221ca361c54f074a111c5bb8bd300de1b340d881b5068602fc0198106880f0cc42f58921034e153c1d2843b080d0cc62f583310d86219c47589bb81b2265a361c3310d85209627d89bb10791e6e3cd8006866317ac49081a70a9e0e945d6847507e620945f1827304ce0cc4007817f08190c4e189833a97b301341724bd397b2260c4844bad975a27ca5d8c6cd067917ae49081a70bd60f8c23a843b088611145bb806f167a06c4074818d0a0226543668be88bd7069c5d885eb0d8623ea17ec297059905e60bc82fd01151b0e0c786c3121d17ae5e985ea951722cc180c6a112b905e60be81790a06003c545830506790bf618082fd0a0606040074bd98b7227fc5f2891297a72f645e981b497d716e43ac4bb19242069c2098bb1072a1d2c5f5899697632ec44874beb818a06bc0b983fc97d3260c487478f8c3a1e3a5d8c9f3176223ea4f6c5b9160d02a605489ec97cf1c743344be58e8a1d62526c13107a5101e5dc882517c601e419885030306101a412c82517a629325d6c06f175a2f8e0da81b1006605fc0834797800e098c3cb885b0fc9206e27d881b10b6212436e4be18bde1dd25efc71d07592eee1c4808a949b29340da81b10676060c0bf86c7020e140c013851b015d209619e8343060601cc3ecc00f0f3b05fc20546c38e960e4c39b83ab13fe154c3908997019e03841c983a90462) (ReplayFast.packedGroup 6 0xeaa6bdcbe70751356e10c820916ee356a6bccd630ccd35de367881e9aeb2f8c3904d25890e34926b9c425137935c61d88807075535be013803305d535b60f889a29ad702cc08d4d698136017a6b3c7d1023535962bc83d506ca077422d4d638e2a1d626b0c27d001d357e2fb85f9151d357615a83d89ab72bf423b4d5981f2003a6abc7b90f66019a6a5c74d1a9535562a1856c9aa729841e04d5189162f8a6a7c2cf007205ba6a6c0bb0235352e3a789bc9a932f8c1d64577821615da6a3c71b0cf535163a787709a87044c5808d418e3e15ba564c0d1159130e62d685b7187134fe3d388109a7b08641c6847e9a4b03646924d3b8a1626f24e4c0fb1391344e2578d129a7309e45954d37883e34d60f58466821305bc0b6821302110d9e1b283670efd34ce3cd8813096134be1af8d2e9a6309841d64bc58f3a2f12697c23d061d34b63a889109a570e4c21083c29a4b095c5ef8d249a5312c4693c815103d349612b866a9a470a544de4d2181a20eaa68fc7190ee534761f18b771a370f441e982b715112b7e3688ade9a330f7c1ea4d178a92152c4c2430d861a08fa68ac39d073e1e6a689c69d1a261c745504d138e820a5c33f4d118eb21d1c3a48b289a1f1cec2fb877098971cec2b68c4b0ee1264636b89909a1b121c35187dd8cce1c6c2ac417587f60ff435d81750fba2ca2684c5b30eb9325664a88849a0f1af439044278852109c3d24005800a243a65acbe3188e1192002c005127e32d443c4d058b8a2d4a63fc0c513ad31d62dc875c800b001462cc6a119bd2e362a3855c95bf19344c84005800a243a53cc3f50769001643c893f000a32d2410c47908fe0e2c50d4005800a21e236ec1b9038e18a20dbc419036e119a2a8c7f3109e1bf21d1c5c11119081601d8146800b24fc66b82050746001466f442f8e5623da146c5470e41001608789830e961b5c36786d5000a032406b828d17190bd61aa834d05950a3636b86d50d9e1d2c2dc85b30aae031406b80c91062207c409882118b2262a087c74b135d00164c186d50d9e00142ad85450e220bd440f828d137a10bc683400593061b54367874b0b7216cc67784610dba207c63a8005021e31fc4c5803f16690016002824715a6309c2a88a79108d208639a873315be12d4667882114f106de0db83fc99e30d3440e410f99de33c4230810f1a0e31fc68489bc99e31c3c38887310e6e33c46824d0b9262252c551caa312c52ac61cd8ab09a130e6c2138c109a0f31fc65ec39b022232f2682cc7514f21c841cd8c7f91f631d6667896a98e71c6c33f43a399ae1d2c1d1875c85eb00fc2b0814b0cca0254168428d85ea032406b898b0742091c327828c85eb156c2b08cef0e3e1c6c2a3866513160a3614682f5046d0e8e66b8d05074624821ffc81f0c9e262a1d1cce318e231d42e185b30b7217143a589bd0f4a17ac35c86bb0d9e1f6c1d180c901ae262c0ba83a108010e8e63987a50bd61f6c683855d0e420e841d1898b02ea00ec63f83ff08c6052a683c71f0a8e2f72682c98319ad340e256857e9a0316e45a94cff877a0b3a67ec9bd03ce10942334cfb86e6108c2324205840a243a67cc00f00e606d267bc7f30f7533d615a868899e70d5c4de4cf1890e2ab4563855d03723182102c20510f1335666a847499df123c12c8ad299cb0e6c6724ced8266022a102c205196a24fa675c2450f35081666b8205127d33861cd8aa09977106c5a042058e9632ec4c1875d0b8a16e428985b319c20814230889712aa2ca43c5896b0dba031406480d7035e1e9c0b983a105e61002102c2050192035c66f80c512aa2ca43c587a715be3162674c42b0ee533962158402998b020c3ff837e909b13ec4264adf8e622b7c44d88d1066e06d25c6c0c5112e23340da833711f61cdc1cd8c591316207c2a28b8d0ab1081623089550f1625ac418881f0e6210bc087807f007e052c04a8cc5059e081466f4cbb99ca248236ec4fb109a207c4188b290e6210bc087807f007e052c0a38095198a0b3c16882050dba0c6c12887a7074632ea673c09502951fae2a285588fc720a429a42059996262c1d185470e42192c3f5410f906220f459487e3085e1cc44de8205085a2b1c0a2814b0eea00ec300854313ae043c42346f98df21dca672c74b18e21d6c3ae85130b66338463a89bd19c70dec0fc846a99c31b3c66fc72b12b931ce64e87130e221cd439b873307f6157420c87b918e6269c41380430a6e134219bc06f07b62ddc19b48218086133a2e4c8210b91337622383d299b7325c4484337876a0cdc23a4cd9827e0b3253cc737174e2b7c47a8a7911dd329e3278ca6933703144cd4cd798c622ca66ac9a916ed2ad6669898b00762ad2669c243051e0b2a608c3c118220f0a668c2930781333e22383db08f133360fc87a4999700ec12c82d0999301cc01b4cc78e56257a662c2d1045a0b3a631cc6312d110be398842e99870dd44674cc183e2051265fc073001d32f621483c2997702e42004cb987b6111c1e84c6398c624fa65bc72711c929e62c38a78996b26ec4724cb38e6a29b2649cc93117132c62b78caf82160f4a656c73711a5318e631890e995710cc21887ba99532f8c40f4ca7848e19a2652c3970732095464f4ca3859632862098b26993f262c6234c9d807e07e40a54c6398c621e264dc1f708cd))) (q (q (ReplayFast.packedGroup 6 0x3b762f081b49db328b45a2833911661cb475583031d820a2c11c833b06da239476c895c9db71cdc1604ed98d42095c165433986722eaa5a2c2ab16893b5e7208dd69dab28845a34a2d945a2eaa769c25707613b2e19f833b0d9a09043344bbb8bd23b2a516c339145a07547698bbb168d3b4e39683391d560c0c7608ed30bd322cc2f488e49da70ce475583031d82104c76586cd067e0db442c8ed188ca2482767c5e10a553b3647289f911f53b2e75d8a7d92ba29f44b14ec98eb21c543a2866912c13b1e4728ec5961e23ea320c5d90c813b0e4ad88e3161623e226cc4d90d1212f2760c26f17820d0275fc745144d3af61c98b0086730c0c755807900de140c4f98a39081e0754529845d1c060da419c86ca9d6f0d6c75b4ebb9166257475cc69712c53ade42c845c9d6b257435189309d671c343ad4eb180822c8a603c42b180d2d8627f8b609d5f11ac23383b107520dec6238ead81b62f8a755c18314593aa65f383ac9d4f03642ad4ea581ae33ba751c0c918413a8622084089d3f10f42064d299a5219ea18dc39508020ea418d875a9d3b096c5f14df5890e37d274dc5b90ac13a6603983429d2f1dd41ab87709d2b07ec749c03f02910a06140827d11ee22ec36b87589d23020c42a4e8f887a0c2c2044e8d85fe0cea745c18308153a2636384089d0f0864742c06b03692df623f847906b602945be4e8392c2108447b4e818daa16f43b04e7f8e8a37e453a875d0daa16bc4de4e7d84aa09144c54e7b8bee15b46d884b3008e1ec440c4e7987c60f4a519ca33040539de1368d609ceb29845504b4584ce2d12604c6a3181139ce1c98741052e0f12695c73d1a550d8620781dd06c139c60c181b29cd30fb402a81668de7034c73446ed8dda13fc37945a98e2216a271fc73b1c7d25ce3a189729a871d0c6a14daf8e8236ba5afc3e516bd351e39f8d469c5309ec7144e2d87c238b272ac58b150134861f08e549a131d246844bd9872a348256ec38917b11a5634a8adc8b431d3c2d04a25983e23324e2c08514491e363c689c4830b03b40c24e6f836a06bc0398a289cdb1194235841703fe1e92735c23d057539a62e2855a86c30d8422e4e6785fe10222d1c5a30c3539963e18c329cc7042c0f0816a9cc30c1c2074e5f802a1f12719c3ab0752036c675448b89160984335432b803e03920d0c06d001200d4014832b0666102c057852b0342062a6a3cd470ae138a6356849f1c6638a43384e5d8562395a1a3c38d068d396e21d83d097b309cc5ec44dd8afe13742bc4d298bee17cc6944e59820203c40074e578d521a3272ac9e5055a0e1472a802905cd3956043805d13c9394e5bb8b81011539461568e4f889a0f425d4cba908ed30a634a8c289c9b04c42bf4e4b8a6607fc3164e498a6618aa723c17f03652bfe34a864b15fd39166fc8d8e9c8714cc2694e41890a122c4c24e3f8bee289c38b856c9c7b0f540ec83d09c7729bc2bf4e398e8a1dc2713c89301fe389a71bc5e10baa140a71ac2ad08ae0f4205ec0bd07a531ce63985709c67014c24f84ee9c630ac41ea4e2f8492262a70dc0c11c3538b621d83d307a20ab4712838d0116074c1444e2b8e72108c37d8772825b04b45054e298a361502713c00f01de224a712c52708e9388e23a836b0a4d388621d84769c3f1cf465587bb1c3b17ec3ba434780b20bba117c1ff08c60fec1178347131d386e0e981369c331a2426e868e9c2f03dc2c885649c2b18243c04e13856a0f52708c16b004e05ba707c02b095538362e28ae49a4b1a8c6924285801200341424e0b85ce02941754bbb86b62eea704c7451659278613d89e09c0f12bc39d85f70cf61c543b84e058e6210843ba41cd839a2a322d4c71717c216a2701c36106ca08fa700c24f114137fe06f8ae49bfb2c443ac4dfb84ae0e6406383ac9bf31d1c367875a9bef1b5c12e8d7a9beb157438d86669be70e4c4cf4df18b6217cc31443ff8c9a0ffa6f7c38d070a2ddc04583d7824e0f5a6f6c123139d37ae09585850af537a61268261019620226f3c5c101a22d426c8c5b51b2135de1d883a90196036c38c839714aa262c3ad85b50b8e35da6f2c25d0dae378e1d48de18e321d6a6efc6cd1bbb16ac3b34ddb8b6217cc3134bdf890203145ef866a9bb314446ebcb3b101612426eac70508921dfa599c5bb166528261f28a089ba703ec0074dd181222a3a6e7c3e5024e05ba6e6c0c50761372e1a5862d0c5202640e487a49b931fb43d24dc78196262a6e2c41d0f49370e1a683490cf93706027800e9b7f0ac41f283d09b7b1c744cc4dbb81960eaa6dcc3a90e3a19aa6dbc24d131536d612b866e8a4f082410c808a80f706bc0d6852700f52e6e10a8b9a9b67006424a4db18126023c315417d82fa16a26d7caa1052e1c7433e4dad849235f26d5c37d1b531d1c369875a9b4f07f42354da5872630726d1c4af0ae5076e149828f131d04d60ed81349b4316e43144d9f8d9e091c4c24d9d828e366e06480d70f3533fe67f81489b3334541e24d9788421cf44fa42c187260b042324d95842a03dc0b54d938b5e36463a4875c9b1f1d743ad85131b1b16bc40f42c187820b041d44d8b8b3220726c4c6a304ae121c52eca5d18e9361e232846b1a6e10746c2c1ff1379360e1bd8d8183fe11aa6bfc3b1075203545f14d7d8f761e943cd8be3018e) (ReplayFast.packedGroup 6 0x60c2814f4f88a20f627a6c72312d13d2e29a86269e9316ac4ff4f47893a003a5cbc587172d3d16392893e9e7f3cfc7a1c7131e83307449f4f3f8e523ca279ec49d0ac93cee39989629e731a944984f378e6a252a79ac17b0c2d3cce0e281489e630d2c6be4f2f8516104c1e74f2d849e0dd41684f2b8456003a5b9cb73176a227209ac1350ae93ca61d287130bd20ea26d6c25b1b593c9e6e584669e4b06b40da85a503193c8e537857889471b9c13f84a30ce13c866fc824d10112b6606c8ad8804f09cc174802b004e1592543c6ab096e2a1a78fc0c70f4d34964ae89311a4a24fa3c9c7930ecd3c7624d85649e371c8c49d45098c5214243154f19928238dc44c4f178836119a78ac487157d3c4e145810b079d3c463d3881897ef08545fb4f0f818e03543d34f0d898619ea785c38702f13c26257856c9e0f08b44c74f0580e606ca781c1db078900960d6802500bd3c061f18eff842a11d2756c5f714d93aa612b8ea89b933ab41d842a59b920a9277ece7d103d3bee2d58b529df317dc4dc4ef78c9e08da15cc23d05713bd60858572900f201c54b4ef3849e0ec2778c5df0ecd3bbe04c89bc9ddb011c3d787a49b03311c1bc8d809dd700f41684ee980422f8a772c17f0f3a0f2c0614ee18d6e270a6d3c3751b4d3b560ff87c29da316e4764c48716d13b1e14b83be9d3309cc74c4b2b84e22caa760c5690cfd3ade24587c49d57121c3374e2384ae0b326e3cdc7103d358e05983c4980f0de44de4bbb90620dc41bc87ba968f0dd4127832294870e7c08683c493db0e6c60343c78bae140a19ccd3d13e62ea20d2c15d1dc63b644f68b4506060ce40d2840908262d1c45988fb12422394136833b068208fc1b680a90a4a0a2c1e38a42968f0c0c19c815d168a3aac7608a8a94fb2384350889e948721e407a81b482bb05742098baa91ff07140a2470b9276036443a461b801600340a7810682bb0ce4181870b14863b5442e81a509fe14ac3aa88ff1d563b04383815d14fa09b419d834106da1b34292851b0f2224844ae893f12c625ac39c874517d6255430d81e108d129f65dd86cd067e0db47684845876203845f1415d88760572385c1a509fe3aac18183391d821c2c42c8ea1168e0cec51d826d0e0e05744f98219036a031447d88b312ba2c2c472415d86060ce442c833b04da08e40d2833f0a3628ec47f800b001a388c1b588450a4e02bc0da815d020d1c2e0d2830306721c2c53e8d6301523adc1338ed5068205ec7644eb78e1622ca6b1cb47116529f63858303067210340bd8a7c8e17358c3858baa9ac70c0c19c833b048209b4763470b857e0694755830306723b041b680a90e16358c1a08525036a25744b188fb01ea17a454d4d6386da3aac18183391d82358a385ceab06060ce4760870a9ac70904770470b86da104c15f8ebb1242258c47d8879052e0f1a0d2ceab06060ce47608503175606941a0833f0d9609041b6835b1ac63adc385885d1dc3258c47d8a9b12b93ade0d28303081e05ec76c8eb69ac70c0c207817b067229f676a88b2834b3b8475586cd06720c0c207817b1daa3b0445981a5060229f4136833b047e34361b6828b059529f6755830306723b0418088e51dc629f20d2ceab17560c0c19c8241067602a4281840f02f63b542308ee5015a08fc76085e90a5623fc49f86cd08261d54686885d079225ac3c883b50e8a1cc40d28ee912aa2f843224d0d86060ce4755840f02f63b5423082411dca023411f828b17560cec1b68ec10bd214ac4ae88b30d9a104c47f88fb1a1a03d443c86a1078d3436054836d116624fc4ae8461036a0ed42d583f502760c046864d1181ea0ed230dc6450c9217bc30d8b410b0e250c4b3869512690f1e23483bf02820b3a1dfc3c70e260efa686cd63059e32643338d0d091a011c3d88d109dd31d5430e85b916c206d4773c0c51bf93b9619d823f06b20e42771cb451d560c0c19c8ec1074a17a476c8ec49dc327b44904ed9968a22cc1818eab06723b044ae8ed906060ad411f88ff1d560ce4760824110ba14ac49f896b0e8a0c046de83b10cd6155c3ae4ed986060ad411f826d11c933d63598cf49d9b0ad46ae814f07a127b64f6843b175527b64f6830310b20ce419d826d04823b324f6c303067223fc2958859067609b44f68461018a06d449f81a711c93b2e45486a1127527b6181885906720cec136824111fe14ac10e8215127e23944aa887901b227b275bc30306720cfc755850317562fec75b4ec98a4a06c26dac543022615c25efc71d0e1e0f025a7cb4f0ee928b6067879a8a573aac2958c1f12d114ae5ef896906060ce419f88590682099c136824111fe3aac760822b0812104c054835b1166239449f8391060202940568a2d10ba25ac398852b0a061ad436586f50ee61c6438a874f075a19a433580e1019e14444c24a2d91ca23ec1f7873713f2031406c8a2d10f12f7e755830306723b044ae4a2d82ce042c419452b8bca14ac5ef81b491ff1c944b48eab06060ce47608a2d168a22cc3968ee117563b6411f8241067e1b3418084130ce623944ae88ff0ed21d143988ec916821dcc17a8ecb1b6a16643268edb8a1e207247fc8e50602104c4b588ff10ba248476d88fa91ff3a8421d89f311fe086476489f9018a16ac0da4ee186062eac1b6885908263b4276fc72512d1)) (q (ReplayFast.packedGroup 6 0x7fc1a98a8e85f70fe43398cfb1aae161407b85631f463e7c1ba824f134211ac1cb81e103d607fc0da806119ee0bea7d1c0f7167d3e7e46788c50e8a3e765a98a751f2317dc6878f858b5e16f47bdc6b71f0d355e2ca894102561d145a98f6b0b5616bc2de8cb5118636a457a86211f0d32d60d28b1d1ef233e25edcbdb1aae22da5edcbdb19ea16147bb8aa706ea093c4818cb50d4a3baa7bbc8c5188622f27bac8d511b616146c4cc4311b9355e45488a30b0a310c4554cf5920a0e543a8841b1e2e29fc4cb83fd08ca09541894b47804a3d1228ac18f19f60dd4127846b08ca0ec40f581ff082610241788b470642145400d8d5699871c9445445a1926a25b46c485b916d21d842d0875c99270e543a8841b1e2e29fc4cb846504aa3dda5edc8d1154e244a18bc317113e324c46a431797b6228c44e83950ea2106c53f83fb062e11925edcf7b19f632d478b8a7f18b62f6c4cb4cb59efe22f2012c02512d516863a3874916b2120c40d40258a9e165409585a11f3a330c2d0854f0b2a04ac7b5802502ca32d22d0c54f0b2a04ac7ce8f750e46153c2ca812b0b4235742098f6911aa1d443b986f519e93da6117846508ce228c1ca87511f0929f61ea83d302ce0adc7c845a19eea1c8c2a78595025619cc7b48e4d018612b40b985a11f3e236446a8a7d11c21d4420d84870eea1dcc2658a710a5e3e863118cf108d13e7e11788a3072a1d4420d83fc845f08bc7bdc25501c20ec27b4c00f0e46159c339801116d633ec7b44f758a9e16540958f6b1f3a1c8c0958f7b034a0a0c7ba4f7b82563b947b8c1671ef63dca772cee51ee2003a613c48704ae309a7b8c7230a9e3dcc0358f71036a09042d58f5312623e5c4ae4f9d82c203a40798f9b9c26003a661cd0111ce22d44888cfb18b63c5c53f8c31132d32d62a78595025632d40d28d5d082634042328cc3116932d62a78f790b2a04ac68088e7001e3dcc008808d00d606d40d685a50bce147c28c8037015e09041b68cb507513e4e008800e96d7227c451839516d53da675a822f11c2236446a84870ea2106c62d877508ca119c04a86231ed108be75a822f0e3a0e54481890b04ae30d2117c3ab07523e4c067875108363c5c11784649f33179403a81b4984f19ac7cb8c27187319343278c389f2f121c5238ace9f2b12242ac4bdb83fe09145ed40258a9e16540958f8107aa0f4c0b382b7056a009422d844f1ef2022c025c04b001d3e4e46a899912152dae44f88a3001e1d4420d801116d60eaa7c8c45b004b02140ea80249ef7012c04d8f7b001d3e3e50486ab1f1b1cb42ca4f8b9372226277cc8ab11523be443f4f899a0222a27c3ce97103a1dc27c2c99714fe3e0e06780e1045d3e060ab8f669eff093c1ba8cfb08ca11ac21281ff0f4a3df65f183a89ef705fc0d64f79824629227bbc0cf045d3dd615a823f1aba0c3420289789ee3084c7b84f739eda29427b8c04b00d63dbe0da80370bca129a7b6c2b7089a0f624bcc979035d3dae0b18f67842627aa726c131018629bc7264f4384820b441ba8e7711a13cde0988f23018539b6014803509dd33ae4e7816d01f62f5e4fe800e804f1ccc0138962976b04ac1f283d4804f1cdc47d8bd71e6e04ac56e802711652dae067846508ce08bc1d44313816a08ba013c73711f62f5c0138313088e3cdc0958e7890532c544af468395fa2332038c5e500e206d2013c02716d63cdc341858910f11a0e49086831e6e2dac39a87330e1a1c4c5eb85850b1624fc5da895712561a941d58ceb0eb61d7440988290a26155c25a84cb14d614da5dacb6b0d062f5c79b85851e8624fa341cf3716d61cdc3918bd7176a16142c58682976b1c8c1898f3716d61c4c5eb8585075603141d48257176a254449d80df019e33ac44b8e7d1cda3d9c4854f69934e132a341c8f711e21a0c4774f6582c22cfa794c5e516792dae5eb8f2916d60c4c79b860b17113ca67b282bf1e513d9e2288bb908162cfc0c189769ecb3d7c4aa87231e873d0c4b44bc588a22f145298f6381e6012c7b0c21302d13d7e394893e9ebb0f9415883ce9eb7269c2684a0b824e282a7acc06f1e493d5e28f85e68d07095c3414f558256285a664c04f01e633225fdc30717f53d0e3868c749e831c145174e6d8e1a1c4c63881b70f760dec7364f3f81e6003a79dc459170d28361548a0c9d6709ec03580369c6317bc3c14ceb8e260eac1d4801f019e33aa68dc4591a35328602b8ca0845f07ac1174e1180ae022a650c21302e12f5e013887895bb0f947184a77809e38440b680a900660b92387c46519420b22341c70f0d0526c614584ad17ad1a0e3518c3488af033c73e4027804e3cea099c7870ef9009e5b58f430e520c4c3418f3f056226c43898f370c16160454385790aea04c40998a771ea625a422b89b11e7e1c4c1d580d111263acc0138b63119129de79f831305621a0c3948f3713621c4c344869112d2257422bcdf7075623340688457112d28be3478a770d111a0e38987251e811906380868e88af182c2c08575056215e40988133004e1e1422b8459079625fc1c48add0c82003c0538a2e804f17643828683011625fc1c48641004e029c007826705d13c862dc8968936326c449f8edf1e7e0afc38687130e520eac06a80c707521d6c3ae895516c616bc790895c9ea7257434f89309ea3) (ReplayFast.packedGroup 6 0x25e43b283050d961bd43bb830d8836243a141c4bb02ba3abc1e487230afe0a0c537830d12f13abe1ec823d08111866012858b09762dbc2c286190e4615fc5ed85ef03ee18a42dd88db1276095c7574e3d9c7a326c20d88d51f22241271ec8831f2222325edc883111a222c61388928c330584012858b097639340b18bdb149e15fc5378619197f175c0d74bdb82c6058471e8cbf062f162c2c2831717b6236a71ece3d1e4a0f6404482ba9c7b3c940ea81ac9a770f6420488d186be0aea012c02511a20ac468c812312f60ac468c815902563e3a468c92111a234ec4488959004a1c9c4ab87450eba171439689389a7738f446880251f9a22dc4a7889b03ee25c4393896d0b82268c235875d0ec218b42fc837b06e61d1c69d4fcd9c7a234401287271f9a042c39683a29faf17dc65943a39d5a2d4c68083a29d5b253475689409f9b00944688727004a0f7c1e984130e5a3dc27e5c8ab1886228a71ec8d1004a0f7c09583d3082638f44ac8c9b113538f6012812b07be384c2c5858511a238f444889391eeb1c9c68289569c7b1c9c71e4f7188ce07dc770cf9d111938f61ef812b07a6104c68c828b12c20ed439582411c7a22d445488a71da222ba71ec72b1d6a0b3401c8d5982ce07842334a7d88ca119c1ba81f7110125860758d5891a3248401287271c7a0ad44688959115a255c53e8745128a1cb449c89611212106c6388b5308ca29d45a087730b860dec77049618e4e255c07a83df076a3de4395800f12a209f450088c691a338f415a828b004a1c9c7b888b712da3f2c7c6859112863f3407a83df076a3de43958241001e258413e86a11eea23427e5c72712da16142c58943126a1cac76889609ee338f40128a7d1f9612fc2c8872707be3dc467b8fcf0826106c1e98ba5120e24147eac10b19653f3e3a28ebf18ea24da7b8c2b505161c9c07a83df0ce60ed47bc872b04823dc408583cd08120bc47e78fd3926e3f46680894c9f9f17dc2b78cb30ae61c7c2a5800f127612cc77b80111e213f2e53e8f8d00493dde67b8f771402251c621890a94fb38f415a802507be3e0407a812b0b1629f47b8c3df1f0203d47b84e3d804a1c9c1ef8d1907a204ac2098e3d12b2255c3a287730dea1cb470c85949c7b00943938d190256042c3398fcb116e253c4b6872d128616542a18b650b7212fc58a84ad172a12cc01088190f6238f47e6cbc3122538f668c812307be38f41e880f5027611341da808b0d1a023434880471e853f2e01283df07a2104c68c812b0e4e1cb42ca8fcb0dea38627e5c7730eee1d142fb894c9d6f16ec6ff40259242255401288e512d60ac41f28eb71f8b07dc565cacb08cd3ade7e38fc50b2a153c75b4fc985622b2c5134eb785623f1c25c8e5707ca04ec1ea83d102b2104c7a9846506da0b9412083a907621c6438e83970732289c4948eb7128d3f1e1f282b100b61aac176836d159611926e0cdc102cd3f161f282b1154938ce60d8dbb1c663a5c3d24fc383ea3922719cc1b0e321c5c1d58e330ade1f3c6b54fc181761f3c3e9882f0bd63a5c3a2874f0b993efe38f854b07560ea412a82450f893ef6391891c907320e442b85cd09f21bf2012c921004a25527ddcfb708d6119c7dcc37b188d3ede0f281f30f4936ee73e8dc898370e646dd44578e9a306a012c673076e04ec01284bf0b16164422b88e9113e237446d85f70a863ecc65984b3102620643ea8d4d1f4a07ac0ff8cfb18593e9631485090b5a20c26a6c74d1a1e289c35e84251a9a1c8222bc0250b22162c25f8673076e04ec22b8fa511362ccc4a14fa5908a3be467d8a07126e22342fb81f708d61424315837b15d9281e4228b33140e223a77ec0cf0a223bf41d44f658bee33ec5a98a751f4a38e222bc02512d6164449f88450b1612fc33983b70276115c4558a078bee3ecc65984b3140e02ea422c4251a6902ee6b5811b01760eaa22bc58b097e19cc67d884508ae11ac2338f1706f610944838c2d1f65115e0f581ff185a3ecc48387a514fe115c4cb484599f6162c25f86731f6a11ac233837b082610946168f651f6621127daccfb097e07ac0ff8c2d12963ece2fb8d54908b23143d2824f108a26827b2c58b129617dc6598629021616ac7b283d29f631ba43c94fa78bee289c71f8b950c4e1d343a784b30a0e349a5a3c399023500961db8025168e3e9c7d7c8e91f5b239c70488829f4f3e9c45b8935113625b40fb89a30b822b9c23381c91c960dcc5978a8e9f4f3e7c7d38fab916a382443f4fa78ce633ec7d38fa99c1225a27d3c88d113216143a28b5314ea223c6878fa58b5e16f435b881c9f3f2ccc7cecd01113137266e483a89f232ccc44d887f1926221a5a3c025168e23927c2c37515cd3dee2dd8ad51f2e033406e824713153c6e3d28c4706e611a25a3c96b168e1c9478d4f7586ea0b2a78dc8a9111a07dc75782571e352d1e599888b10fe1a9461382fb8e46224a012c025168e0bec7bd8f7511d13dee339896b19ea161467b874516a629d42d785bd1aae2e947bd8e389aaf106c78b8621168133de4a68c43122133d667a88a885f72d1c012867305f623a447388db0e8a16147ce88dc8ac73e1453a42fb968e009433982fb116e22a445a85850e8a2d4c53a8f9111550bee1fc83b705f624d44a186a50ac63e8c4688375049e2bd423282cb03d6)))) (q (q (q (ReplayFast.packedGroup 6 0x4ec7c28881062a17dc67d88451ace38245a98a750b7a16bc7de88949acf17dc44c8e33126523464468e0912810a0e1008025076e04ec14188e911c6227c473869b11a223742fb8ebf084a3bac46d859111b212bc2b68eb10ae6152c6b38c469dd716e41e448d191ce161468088da8507080401283b702760a0c45b88b1116a21143a28d01115216142c888ab114e17dc68784af0dee15cc2fccd8f052b1f4405d42838402063c01283b702760a0c4688eeb12ce253c4a1869b1f7e164449a84af0ada15c475885f901761f4c2f58373052a11941ab86809dd70094100828311a2063c1db813b1cda16445b7813b076e00940c788d11cda16447758fd912923d944b24fd9862a063c09d8efd14ea2d4c67d88450b5616f46ab85af1f7a3e8c5d24fbd9c721bdc40d89bd04ae0dec7bfcdb105a13bf64a68f8312653bae77e892f11960dd41278eeb1efd3bf64228cfb1dfa2d4c2d785bd0b4223144608f838bee3fa277ec94d119e17dc7df8fd89cdb24f44a089370e8a2d4c2fb8fbf108a343c2de85af0ade1bdc6c2c831196b1f3c05d48d191a225b44a78c750b722d4438c87470e922e5477e876091a3153c1db813b1a0225944a68cf71d5a17dc7d98a5f1f9a233c1e4815d0b562c7459f4283840204ac2c28283128625045a98cf519f621142d585bd0b5e3dac2d08cb5118516866d48d8515e90a0e2c582010b42080468080250b162dbc14188d112221d4420d8395132e3c5c53f8f8308c923462c58933184e257c4b284bb0b0a04ac0ae8f6b163a3934007807304fe06d40d68b611cda060c28183d9176623445774e6d882616ac3f08d3b8bde15fa651cd4b0e411f8672586290c4e1dd43bb81eb0a5e1bec6a54283825634044678375182a093c6514201804a0edc09d828311ae2494452891b123e1a6c10088890fc224642fb8eb7122e164448a84af1c0e3f0c2b9856d0df61c5c2a58a27038a17ac3e9811a8fc3222448d85850b16245c48a8ad71f79080614188a511ae009448f869b027639b448c82010e4a245a100c91b124a17dc0c788a5123e0edc2a18cb31f66042c10087e1117e34ec4808751072a352668786770e4134ee452891f02ba1c8c69d891d0826095c4e58a610aae0eb23f0c91b0b5a16dc34d824f0e46247456f89cb103e123c2ab8d4884032b9431486270dba35ac04b87d10fc20802736c91b114a235c2c2858b122e24544c0cc271f79178e10381ac85070094141812b024605440ab8fed11be25644568fe7115a254c34d84bd0276063c7f08fe51212231c529815d00de2cf400781ad0bc6175c2f285030b2a1b8c5e98bb904fe260435880ad1cd9220609d8fdf0a9e16445b788809fdb25ac141812b02161c944a585f71fd732cc49f4283850625527f3c8911f77306c6dd8cfb1f753f961ba8c15049e2bd467d842505a2023c5194fe18ea20e5478b8c71036e28cc20d809508c90a0e141896a99e73abc69d431798862352141c283004a0c5c7f088b110fe22ac77c81f70bee16445b788a71f86381c422846712e2142437b8cf29fc30c5c1418025076e04ec7f3854f0b222dbc7c285f71fc210942118fe511c623644418e07095e3f0c0fb86f70be21f0c2848b289fcb17dc7f0842502763fac7f28ae69fd717dc09d889511163fa62578fbf0ad93f862fb8a271c7e1ddc3a6874f1fb607dc7dcc895095e222a7c2c8dd111e29f60fb8c1b15ce119c6dd8fb8910329f42128f851fc222041ba824f13422b9c72fc3b105a20e5c1cc8e5e910317dc44088c11c673f0c7194f85911e3e144624fe7876e165425f8fdd0bee3f8c46d888d03ee11ac4228fe586f638ca7f1c3b71fbe3f7471e8fb31fc6281c4714fe38bee32cc1db8fcd08262eac69d4fcd8a8617dc51387770e9a1d3c37d8fcd1fb53f7e7ef888d1f0a230a7efcfdd0bee32cc7ef8fe191723e144414fdf9666225452f88809fbb23744478b33126d0c5e39283169fb711a4284897706e612bc40e431785060c5c7e580251862310c4874fcd83d607fc7c74c3191ba24dc4a489070ea229fc62d8f17132e38ac61843178506165425f8025076e04ec18b815d1d5e104c7e688b1113e22a4455889d0bee150c7ecca5f0add3f3628a8f91880a289c2fb85430e9a1d3c659897703d607fc67d8f8f9a9617ac63d87d31ad5145628a88da862f0c5c4594a5f908a02ec3e987d11b02297a792c37908d5297e422877708ce1bec0ff85ea862f293c1418595097e009418b8979057638441e7841314be252a5d1cb1d02cd297e58e85f7144e059c3a6874f03c225da4bcc44d079e0d7c204497788d21424315837b1889101660a88c4862f0094141816102c60c5c69d8413129617dc3bb86f512ee101452f81ac92ef103c0c18c1f0d9625dc59f461982fe2e8c0454317804a34ec20983168a2b145446143c9884a17dc5728cb30c5235ac0ff87d1188d0c5e60a88cc85070a0c1ea802507a60d94735858b09760c5c22d81dd0afd0c5e2c584bb07910a0e0b18161004a162c2c28317113e22a4599887f0c320a0c451841b0e463da230cc585062e22a42c5889f166621fc0b08025097639340b1800f16d612ec5278d3b089a022c0358e3b03590c5e012858b0976161430c83171c7a3abc2098a7d06060f2671d840e862f18640b18161004a162c25d8283062e15fc2f78a6f035e) (ReplayFast.packedGroup 6 0x96012895485f7119c232809506e228ca100c49f1d6638a20a8cbd714cd009649082fb04020094091815107ca0d923f0cc4312090d964bd83b4804b0bec1b28201004a3d0c02d859107ca1f8439388d1116f26e47ce47e181ea3dac0b3436585f63e34012c20107ca00942c2858b07a612ec1b28d3b082622dc49e8927111a1f842e08727128122de45b87750e8a279e3938964916f1c9c5a08933113216ec3f0436581ea0d923f1c56d0e2e1c6c3ba8f2f0cfd0bee17d89208f931d347c786dd037216dc7d287e30c551ea602780f317ae299c0b343298dee343a17dc2fb04020afc012813b16be279c194810b02560cac2fb894d12921d143ad8b530a26188423584671c56104c3d4808d170d1ea62fd8083184a1ffc6d5432b9c5e063c19588e311b2368c46e432b865625942b1c74516a6158c71c432b8f5215bc2b9871f0e2e152c257877112661bdc6c783a907561f2419547a9929a24a43a28b531c7238ac42285bd0b5e1bdc4de81ff1c910ca65af82fb0402009425d88b70b2a046c2fb8b17129a03dc5a986211e2e119c48384131ef2285208dc2bf076e04ec3d48a3f1c5e046c4b28e091129046e1f28329076e04ec6b9811b108a381c05d87d113de03141d587190e3e343c2b686f7095e363c49949ef87ca356420989ef001e013c0b381e10c5611ac04c8c468f533e2c4898d8919ee211453a8b531c7202ec28985af0dee1ea251fc3e501ee2f5c1948f79147e28561f28bd713de28541038dc0916f22dc7c04b5f85f62d7c09589e71abd38be77788e3125e252444a81f7183611ac2b7884508ce3f0c38f8423188e020c1d583a90ffe036c717837c9ddf381c2b785730e2e15247dc87750ee238ac0fb84250dee11ac31585091ddd381e494888f03ee3f0c42284670846381a7eacf8b174a17dc72688dc9f17244c7c587750836240c6d189069f171c5c3a8856f120d2d7e17d89e716bd295e21180991a96295c4de4b178bee17cc1f28f8112922374494888f0d3207dc60d84670826108c3b783cf051619f438e8651075630bc06d862d0b7e2c5a726c39507560ea4189c01f072a106c3a883fd1e2e0c4c2324b5f85f608047268f811abd27c620989f082370edc09d80b116be06140f0808b011a18ac2848467084a108c70387c3188e20b43e885350236368a703c509111e352c3e18df10ee21bdc5944d7391b2220c46e84af0d3207dc70386f70df638fc2f88fc30a1235ca6acc3e51ab20f94194804f00aa022c22789f09f03161444681f708ce104c5614e4d804a12ec10088b71abf1c942ca4bd780aa084c0b348b787ca27f458e836485f70bec45b858b12b23f442fb8fd517ad25667ce8b3312b12f5e100805b0b160f945eb8d5f1f02059a6afc3e5163a357c4f74bd780b60f941948bd7163a29a40b34bd793de104c5a08968916f153c01284bb0b2a04ac69d88b692b3239c4a7c5bb16a522de10083e50a9e165409589fd05f6009425d8bd712b2393445b85b90b76253c44c4bd782562b0c7c5841303c23dac5a08fdf0c51256609583e517ae256420d89111c12221a7c5c12b07ca0ca456183d5089e022c20982a900aa2d040b388e7163a3e7a4accb411f150bee17d89590b163fee0858ff89faf3f5c4a44ff99e8632cc4a54ff79666225a6c4cd8911a9256617d895904013e061098207142a357e2098d5f1e8717dc4a54a15942a0f3a6afc7750ea2243a4acc58b00b6153c1f283d5055225645d1cfdd0bee26e444b49599f022e8a17dc54f004a08044ac83e51e8603142ca812b07a6104c25d8d5f1fe6156c2ae85bb090e0bea7fac3ab08ce18845304ff38e2e2f842bf4f838ee638ac37b8c249e8708041f2854f0b2a04ac1e983d50552104c01284bb1c9a003c0278d589abf2364599888a98ab238c599889492b3153c2ca812b07ca25645ebc0e912cf03cc5eb49598a9e165425d8364929f003c1f2804f02ce0784109820701160ab41e789258826119a489c90d0ea2315245bc62903c237021b2c12b07ca0f547c08e4d05523702100cf8304020d94396894286cb00947c188b7124a256410083b70a9e0d944a785950a8612fc393896d0b722c545ca80c50042244c44d81f7165e268c233846b06960dec6af491392da259c45b869b07be04ec3ae87610e961d1c3a4851112261e647bc82830f560ed47a1841314e6011a7c1cf8304023fcc39689169fe73e0c48d82011fe31c9c7d5cd0112453e0e4aa8fab04023e0c7f7c72d11513e0e7d5854f1f063e267c488b49fdb12bc7d94fe98dee30ba7d5c201004a3eac3938fe90bee33ec422872d127a250471c8b530dee16f42d78d8313793fa61008fab06ca1cb449b4365840200941b24fe796a62d047d7c62108cd3eae10080251f063eac2fb83df076e04ec7d98cb302163ebc20983d29fbf16ec44c4faf9d7e3f344b24fab9f0608040128d01129a0d961ef812b0b1634641e984bb06ca39ac2bf8a6f03ba103c22d4f838e4e080261ec3d5187a0f4a7b2c52f0c4d3c9e6808964850710241e8835f1cd50806012813b04020a0c46b8925114a246c48f89231c12340448b85850b2224647c189149c67189c62e8d67812e2ef2141c28312a92206232846706f628ca141c201004a0edc1418faf110222dc4b6889b03ee17045738c1b1b763c9a440cfab1f3e23442c88b6f0b0a)) (q (ReplayFast.packedGroup 6 0xca46e08ca11cdb24dc6d18940994337047e885f71f6629b468088b7095e042c499816b194227aa72fc8dd11ce3bac75f4e298ce613547148e6d115138a66808fd1052a22d2194c2bb004a0ca47148727004a23546218dc111b938a639388db1b8223742fb8a6d1372042c441897982d6081c051432985760ca467a83a50ce600941db813b1b823f2c14a8c3086530aec0128dc1065213560c783a512e23f72194c02505760e943aa84d51152223428a8a4f148214ac0458213065205c226ac02505761352051c16d02d625e4051808a89ab370426a887f1156293c2fb8fb3196612bc08588a702da25e470844d59b820e943aa83b702761a6c14a8fdd09aa05ac0b88123007238a479688c49c53294c295804a9b8304ac52bc16d02d6028c4f542bb857624821e5c0c50796265c45143cb818a33d407b899714fa221a15dc3cb05760f7c0128a5711b6235420d8c4311ba04ac2bc87250bde2d044734a5787960aec0128a571b82228c45a8da3083622ac09585790bde2d026e0cdc119e9381e67b8b531aae368c4834dc18e5230945a98d57121d36ae12b8a7e94af0f2c15d872519e90f2e1ef88e5079622ca4b8c1f70bee11ac42284670c5614244b88a569b471d142fb8b530b7a16bc7158e39108a1bdc4de81ff08d635ce04c862a87970f2c0628cfb108a0eac1d88397073209543cd8d830f752b9e0fb846707620eac1cc8ae706f639f46234d3b94de103a5a6c13b031e03dc58e815d1abe230a1e5c2bb02762d34085812b079634ec53e888f0bee35ae7df856e9ab3127401b4d3b9ab2063c34d8673076e04ec7368d5f1a462ee469d4d5f86ea093c72f89a09ab3102c204818307be1c9428a8b491e52294a5a6cb4d14fa225a647cb4108ce07dc44c4b4d857619cc64784d7831e19cc01283b702762d3453384d7177239b469dcd3b1df63e8a69dc18f12823c647d144d788263f9c0c7813b09ae3bf25a6c69b178e2d346914bc786ea093c57a8bc705a1348e4228cfb0d36233c462874516a61d6c2fb85130b5e3ef25a6cb4d0e1f0dd41278af50e1e2f1e0f08bc6969b211467d869b119e1d145a9875b0a2616bc5a68fbc94cf299c26b8cf2991f293c1ef80250e4a1454641c15d1482022c10981690653186402542bb92420aec1ef832917c323940628b6b932e243a593c719075a095c391890a86530f7c15d814f018a19cc194889f1a022ccc45a887f01e603a4007815d1d5e212642484130eea3ebc598432987be0aec0a7854f004a04ec5938b6b0652220c7ee8b4d13712dae1ef814f018a19cc01283b7027603cc074800f02ba22e41ba8eaf16d6104c46e8fed1f212dce68088e696d71a6c6288eaf082615ec23484ad03d607fc27087150e2e1d3433f8c7b1a452c9e7fb813b076e0a5468082bb029e0314339802501e603a45b58b27163a05747578405882610125b5c0c5163a05745afcef3119d2c9e3398cf30826003c0ae8b1789c2212638c83ad0e462dca15dc2bb12411f2638b84e197c215e226bc44f089a022c7088f6085770aec2fb854316f60aec1ef813b09ae0ca62fb85670a9e19cc7d989b9095e3f8c43f42959f6617dc65985431f9a109421183c9052a16dc2d684e11b623e3c19489bc89c316b42db869b095e17dc16882cf04ae095433c87710e9a30cc40f87d5101e35ac64144d785760f7c62185f719663ecc33983b70276135c44f88d5162e3f3226bcfb3095e310c2fb8cb30a8619cc01283b70276297c26b88a7113a228c6798a4f1482104c7088a270eee05a437d81e10f9218ac04c846889af04ec1db8fb30bee32cc0128fcd0d36104c14a84d702d2137e0f0846a89af00e459382ce852b10941bd8295188d0aee15d894a89ab07841098af51e2e2314529890685770aec1ef88e4893f17cc64742bb9fee009426a8b5f004a127c4248b6b0256321c339812b0072340415d802514ce0f641458adb09ae34ec26f84e10626184e32586930cfd0c4e189890a89bf19c45e0861309bd34ee69d872316e6138269dc8cf116a2a9c4884c8783ba15e2612c95f1097095c5c342bb8112113c1ec8eaf05752126012867314ce127c0288b6b1e6e04ac4248e10893f2dac012867314ce3cdc09583df02d2081c109808b093e212600782b31c060f6224fc08b03c23cdc6808f1718f20f64145835906be127c45189110d362bd433f88bd0c9601cc6438342893f078424f8c250022002c5b98849115e1a4c42548498d362bd442488c8893f127c01b819f144531e60f08924984b01cc19d4b6b804a19cc5338f37025609045b58051184a003c11c83d9089e09045c34c2580a204ac708800f05660f642268b8794fe243a5b5c67314ce3cdc095816903c2081c109808b1e2e2dac00782b307b211344874b6b806a13d42968b4d0c552d7e2568ada89c329fc5af88a30d2e242a26ac0250ce6299c26a84e115b50c4e189899696bf29fc16688a289ab00943398a671e6e04ac0b481e1040e084c04584d5001e0acc49283d889ab078426a484b8ce621242338af5082633cc5b548498c9634045d6867b13961bdc24686df109621245f187990e9e31e226ac57b09aa2e1c01b807316bd2e1e33986b104fe2d7e4598af511992c5e2098cf294cf12ec56d4a3f9062213c37f4a158a9602cc2b84025804a25aa133c26714420b924f7c4af1261) (ReplayFast.packedGroup 6 0x13840078b531d9a104c7d78c8e87970f2477083cb16e6236a1e5c40512822c7453a8b53034a33ec42285130b5e0f2a202c0c51a022c742958b5e862f3c9c49e40bb880a0c5c04d813b1b1202ec07b8fbb112d1016392831701360acc2028ba311b63eec446451598aa24f2202c0f301d2158c20285151db22c72202c75501e603a42b184050bee3ecc256800f1d9a0ad4209868f0dea1dda202cb1d0a5610147664563927a3f5c007815d021608bc2098eae862f1c9418b44e191c63eec44a43178256026c06282b3004a0c5c26a8e3d01e603a400785631aba104c3e488d50ea213823e4c997164e13822b1c32911c50c5e3aa809b062e236c7dd888d163a14ac28a431785660c5c62a88e51f76297a18bc12b0eaa026c06282b3004a03cc074800f0a563abc209822f1caa2c5c46c87c90aba121c39188e0845f3054465409b813608bc39388b51a023fba117c09b056608bc45585f7062e158c45a43178e4a026c11788ab1f96227c2fb82b3116200941db813b11523be47d9854314da042c5278f6d062e229c2598e11102620640b487d503c2221a18bc5f714da0c342db85ad0e4622bc243869f13ae033c07083ff0cd609343cd884519690c362a184c1172908be04d889f1c9a228c11788b51a0238245a988a910fe16ac3948b3f115e379444e422f913e009418b887f1666330a04dc09b004a08bc1ef8dc10e4e33dc680872d1f9e106c482422f813608bc1868c9a845f026c1db813b045e362445b8cf7108a1c3c5a985bd1aae2e944838fbf1b063f042b748b7813608bc6c4813b0e4a02ee26a83b7108a33ec6c18c93174a241c2f58a6d0fa602ea443cd4d1f4908be04d82b3004a04ac117870f09aa15e42f7888711aa32ec4734887825615e42f7857b095a33ec42289131502221c3948c251aae240c4858e7f1d6a3ac2443cb530fc33934488470f9a02244464988e6845f1c9411745a191063934443422f813608bc26accf511b508be04d812b004a08bc46a875108361382117c09b004a04ac159832914061c8c11743299926243204dc02501360f7c6e087270652063c0fb84d50bee22dc4d187ee89ab063c26b432987be37044a583290e5a33ec4228727111a25045a985ab0b5e16f459f83cb8b42230a194c5f707be1c9c45b8a6d021625e204dc32901350f267dd8e0911cd0ca67dd88e481370acc1db813b065217dc04d888307923e742fc88988793220c2b383b70e4a22343f084bf140d026e19485f70566009404d83c911ce1d146808ebf1d2e236c209842507962ee471b8fa28797239c45c8a7507962d4a1e4c13b076e299c2fb83c909aa042c6598d6a89ab0c543878f791f463bec26a470f8bee1c3c2b189408e1f0c546808a4909a90f262fb83b7027621141e4870f1342042c6a043c98bee233c3a28d0114ea0f2471c4a678bee238c79389650bf31d1453a8e39108a0f267df86b70bf215ba04dc5670bee0acc01283b702761c945338ae70a2a29f453688b902160dd47b9821302d2119404d81b50b560f22573c2b30ace1c9453385f7004a2b9c5a6c10b1fd52b9e527893f01463b64529821302d2015c7724a7d8e4a17dc1db813b0a2a29b44228cfb01761f4c6c185ea94cf293c01288e3127a3f5c0858a671906232a533c02515ea2f1c7da8b6e86530acc0128329112a223c0958a671f3a2264446884519f615ec25684b711161ca43528eb11cfe224a533c72514bf39543f0c88b0d4a1c8c5ed4329804a0ca22f1cdbd0cd513567b688cf1db2003c0398f630116116e0bd85e2879716bc28985a08653252c18bca4f0256299c7b6808b042605a404d8f2303590ace15989548577306c6dd42b392420acc19482bb004a0f2c06280fd01ee116c44b84d51f962b9c18b44d5920e265c46e445b825635941e943cb85660aec01283cb1b82381a159c32908b603dc07e82bb0ce600941e582b309ae13543f042b382560f5461e8579056639ac69d48298c961a5c4c8445b804a0aec6e083290796116c45587e19b4622d222dc72d08b5135e4a68e09111d116e0128dc108b613567c284d714fa368c44c445b804a370422d84d509af368c47344d5804a370422d85f7031e153c09d84d7021635aa22dcf79031e1a6c2a78673004a04ec4a688dd16a6357c2d58d230aca05747a38fd887971c94194c32909aa116c75987e1120a0f2c20d80f51ee11f86012812b0af612b40628be101ea3464145882888b7135419482bb08b61f841db813b0e4e19cc7e58c31052a0c5a1e5c3cb11b5116e012812b17c203ac07c8d1907a6003c1598c8708b5135626a8329018a0aec01283b70276297c7148e6d0276397c07a8b4d0bee22da5a6c94d129e223a52fc673025615ec1ea83d3187a12b425d828b0566113c006800b011638440b7810904262344414c829116a253c43f48298d361cac33f871b0c9620a226ac0250ce60aec777832914be135439388da89ab22a434d867309aa2d344464a5f8e4e009433982bb1dde0ca41db813b14be237444f85f714da3ecc4dc810b1f9a220c20980f301d23abc0074a5f8ce604ec77e8ef9115603cc07485f714da003c52f815d11393bf6062867302760a547c28b1d02ba3bcc4624eef825615ec61e83d507a612ec006800b0566113c0458e110e4e0422759cca10fc31f8449b4ca19a0233da194c0250576))) (q (q (ReplayFast.packedGroup 6 0x1fb41504201844e19cc012813b0402159c2fb8595097e25642108425084623c42a187d594da3ecc2598c2d102620640ff87d5110d256610085670b2a2564113497184fa1c9c2d2496787820f0c08b81da92b319cc25f893f11773ecc51384b30e9a1d3c7d388130b6e20c2100c02507de056c0b2816302c20804210842508461f2447988f11492162c47786a50e563a0c4b388bb034a003c13e895892cf0dd41298adf18123e5c0208e6492b31694268c0731edd0806113802507de1cac10084d1126e188e680872712991346339858b1d6a33ec2338465108a07fc4d38959124e1eec22b862309a200f416189619a2a0f024acceb519f619cc23381ff108a269c68084570e4e24cc267895e88af381422b8776929f123c33549298d4211a416582d103d607fc14987a50f5e011c00a8cee899f121c26584cf0c46187c23482c51f2d24967028b410ea2244452483c88b4b01cc0da81ad006e16947ab49079d6a38145a08715119e257c4998253186923e63cd8d150a8e0f0c059855a91633ad446488c111f222c433587151c0923e6464848711810806339815b11e623c42c588ef0e5623dc24386a5040217bc2f987270afe23f425687450b722f9436786d509963e843b948b18bf617cc243866b1f2e1c5432685b70c421dcc418846905ea0dec3dd420196820802113c025044e159c2fb8595097e241c458891f127a23e42108e051f4e244e38c874d0e9e16dc3bb83c1121b0a4c40e4907844e17dc01283ef120e23b44528917052e1a6c2a18e7514da0ee4395891d0c961db6390876d0cf9241e012822711960fbc012813b120e10844788eeb0401232e2fb88a1115210844654907827622da465ce050e320f047d986790eed22de2fb8a271c7e298438b8aa10ade3f344784227804a0fbc0ad8227123e252449e88f90b16108425d892f0e56256c2438ff30ab216e44f34227804a089c42489150b162462424c13b1092162c47988ab112b1a6c210832a909323bc453842116de0caa113c02507de056c25f85950976089c7f889168fc71c9c4914227804a0fbc09d87e3044e22a44578ed109ad158e478844d9a0223f2113c44d08423a0c2b188f1044e091c12c8d830a8e327a3f1c0250e560fba3e4c421083623aa2b1c4211d0623c428ac4871395135e39388b4889b1a747f9822706570a5c5508ec71b5e0e7c53086fb0bf604743e787d31a2a099e2f5837b1931089e47888f7090e15642dc82018e4e23f208dce3b0185028e12e83b0804b25ac012872d004a255449f8d0101371c9c4b4402592aa2484051809b004a046c22682010a2a158a100c20107ca22dc0858849056225345a98acb0c4238e437a8a2e84030f947e98add0216212208dc0a3013600943e48201112a256415f813b09ae17dc113805b0236042c195422789ae17dc7d68c8f0846109444a83e5057e099c08581271c5e15bc25f871f075603140b881e1044e18ac284808d15d9099e1f2816d01f603b44f88c8e8403028c3e4809b07ca00943f188b70216049c100805500b6022c7288fd4840322dc0938123021603dc1f281710426022c1568e511faa08047bb826707022f5417248b781ee0f940b58bd713d51f8e7e985f707ca0c5c387889300b61f8c0858da31d59224e4998d01124d1f2604d83e5004a04ac6e08adb0f9227f425d805b112622567d68f9f11a1028e05189209127273c6e947e387ca1f8c45b48498bee15bc38b8fc88c271aa44f08a088ac70ac41f28fc5111d14562fb809b07ca0ac428a40a3804a026c051844d05620f944a585f70a2b3f2438b856f02160f52226c2b107ca04ac5708f5d13fa29dc00740a38e461c9404d83e5057e00940518109089a158c02d8514889b04ac56d83d5095a0a2c309410992762384599889281471c8c392809b004a1f2442485f70e4a0f94051805b169a3d9c0b740a3988622542fb872507ca042449e8913125e3f5c243810b149e31fc051410987ca1c9434988cb09c2042c25783d31206113c226808b0f52028c02a80e9021122562fb83e50e461c9449d88e11c9a242c5368e510216293c4fe87a91636028a424c94711ba24dc1f285a1112a39444948a4f090e022c42480550426057458e81708f930f946e080e90f91126e02d849b0d5a13c2465ccb30ae612bc49345159fba17dc28a8971111a32cc085816f18f20f4a309c6130a2922de4fe8f3f02d922561f2805b126e16847288a4f0116084c7fd816e90932524462825d1395158e7ee85f71c5e042c1e985630826326a3e4c3e50256259c6e0420187ca016c3f186ad141a003c3e480f3097a08023f1c12301d205b23e4cb1d1b811c3e34c84af09c1168672689068ac722347dc8fb289c33bd43f14405962605ba1e4c1a5001d026e4aa809b12410e8e0e2856e85673d8c04540bb9b620b3a04dc2b3013602ec45883a307be03ac07a80f901fa0f2477c43a38176026c062889f074622d468088a901ee21fc2e08b50874702ec15988b101360e8c45480f701f603b443f800f03ee249476643a38176227c15988b1013603145998e4d10fe228c07980e9001e06944248ecc8177026c15980bb07be03ac07a80f901fa1c9c20283c90746042c7098960880b225449e894f12c90f260958f9a8177026c15980bb080a0f2438785a101ee1352202c3c9079603dc07d80ed1132) (ReplayFast.packedGroup 6 0x4ec2b3889511b6135449d893d1a5627d460a811b16160a3c46180b30f8a3b8c7c9428188420b0446c4227975a272c246884d0dbd056e01288fa823703a408d40c38186056c14088ad1122246c7dd822688af0d5422b428182b616142c880c3004a0a0447688a51112246448a85f71f8622c421984310f4a0aec39688d6916317dc7e18973144e29843bb87e302320f041aa88858b7e352a140c15b0b22161406180250502221445088ab114e17dc21081f71c0a1c641e0897508d23f0c28483491a952216012815b0b0a16440618281110a07dc4a588938bee108470287170e9a1d3c2b68fdb0eed22160fb854f11e617dc7dd89a30fde234a140c88510fe223c44584210bee344c140415b82b6246c45680c3112224e47dd8f7511bd1fb61bd81f308d1056e0ad89208fc71dd473a8a610eee189c3a6874f078214bc48644d781ba12244e6415b8186056c43f88a90b762ccc5a984d7113d1f5670488fc8f93037c4c445f983d63b520adc0c3004a056c7b884210ac5056e061872702b62394217c4210581056e01288f1110a07dc59985bb11a626e42fd85f711e6162c47786a51c963c6c7bd842e81870094061815b11ea22b448d84210582089e39688de82b724840618585004a056c1138317914222ac45a85f7062d089e0c7872d044d0a064ba8a271c7e29843bb874d0e9e0cac1e042278b0a153c11382810bee17e418b88e68bf30a0421085f71c0a1c5c3a6874f0402365c4ba856d0eee0cae149845703fe3f6a140c4210b0a0b0446e4227827623cc46988fd0bee17e20adc725018500c601884a88187030c48d802511ea22b4210893902b60a044ab87450ee61bd416088df01ea1cac1da895104820cac600858b128a0804113895305163862195c7450ee6165449585670d4a0bd45fe42818186246c01288f5115a24e4210872711be0e4c41982810b16251408c87231802254412b8b0b01c2259c1bd8a7305a10a062ca813b1236009447a893912561a94210818f1fc2305448488c7034a2c7408d800f00221c8c4a88257090e3aac585866b019e1c547028a470a2616641ff416593961fb2061c8b302b6009406188ed122e0594209842b12020a0446b80f5076a1c9c39589230f3a102448e874517d608ec36b800f04fa22fa140c02511da10c42198917031e04ec14084bf0b1624642fb8cb3077a0a5419585b9123a188e39189228657150c35082571616388c0708557139639ea14ac6291ace189a140c91711263eaa0b2c0c3122e04ec0b28281122a162c48c8ebf0fc50a060c783a50d4a1c9c395892312ee2472061c15b004a030c20984210f9223c414a88d301ea0ed439388fd0f3a10243a285b904760a040074295804a10844788423084a04ec19584bf0b1623cc2fb8543052a1f52195c421065623c2061c15b004a030c0b2411b824a2922061c0c30b16046c47889370bee1c9c4a083178e8a381208dc0c30b1612fc09d88490c45030e07a8595023623c439389410e8a305446183b504fa09b400781251492030c482817307360ff208dc13b062e1c9c07a872b02760ed4120811b125a24cc494874517d62d041bd83731c3e1b3c36a85f31061046e07a83b504821cac75a8c15116209f4136800f01ea0ed413e872b024a046c2568925099e34044af49778b721f2a18bc18f11de1a9439383a511fa16e439587cb11ed0596012813b062e23b446b8917175e25dc25f858b12323ecc259881510a205924bbc9f505260a2c5d7891f1066245c0c789150d4a224c49187450b722fac5a087730dba1adc37a8c2f0d1e18b42568eb11779224e48b89150d4a260218bc025062e19cc44984bf0b1627c447888db126e17dc702874d0e9e27d44ba89770526281e0ff845693e3162c4eb49e79e2212ca4ebc4bf0ce6009445d88dd058223ca449c025112623c44acc2c111b5224e4ac8eb50d4a1c8c4494959804a0c5c4ac859508ba1c8c16088d9139f23844e7828b0d661a2434686f5095a133c3bb49cf87820efc530810b0bde340c26749c384ae121c5858f97187219aa4bcc5b712e316b41ff445d9a0225a20e8c1d108b91f2e2438f97159e156412382590a8e1e843e580e292b3234c195c8ef1a021a9461388fd0e4623da18bc02502760c5c25f858b0656212445b893c909322dc45d432b9092252218bc025027616542b388fb16de0c5c195893c862f2dbc01288fb0b2a159c09d88f90e460cac18b48f98656238c4978c2712b5000672586dd0f761e9447c87d1000204720adc15b12a9089e21083c1044e2982133c183197d089e21083c117be0b2c38c8be70cd60dec1b987730d6e12344e14201852e1a6c73a8ec717be2f220d4c421052e2a8473a8ec71b5e0e741cf81c70df604743e787d304ce1e6a0adc02507de089c339820111da229448b815b0b2a246425f85f714da3ecc08c84b3102a21440b28431077a30b46d88887059e1cac0d44887812a35ca0b2c5f7144e29843bb874d07820a4c37e415b804a23b40ad816502c605842c589150d4a245c443842b12022924395891d12e2003c0d2895892e31a9448b897112b322fc1298f970b721f8a443c6a5122e1cac48e84870e4e248c3a285b917d62d0436786d51f2e15642f98b29048e09642a387a68403080445947ed890e19bc7cb866b0a2616b438a864d0c9e2f7c40f877306aa)) (q (ReplayFast.packedGroup 6 0x2404150852b03a21a5400786cd00e619b64e8834289cb033c5c644a78f4e1e843cd87d3023a020403e86dd1c3e1d346194381875a03840678723123a1a7c2438f9712f219aa084c07f0212165425f815b08420e4c18b80251b2e0a2c39184a713f2205c1c08313874a1d547ee85a1062614ac58e44a79b2e0a2c21084bf07260314070831307031f8c45d897503fe29ea189c05b074a1d547ee85a10a560744007827300e600dc5e984e509320bac281816304cd05460b18151094e0e0457541098b16159c0ad83170eaa01fc012813b166634ac6cb810b05160a043c988170212222c72689030fa214ac0e88f3e821309046cb8d2b062a0e9415f813b0cda02c406785470aba12042438109062614ac664800e902f0e943aa801104c2042418987e78a560744007466d845a19b4003869f0fd2098a3c9cd97051634ac0858b330b16159c1c98a7f075a031407080cf0f261f463aa888b120614ac0e8800f009e09cc268816314b205423c9c315057e04ec7a9866c8dcb09cc174466d884219b4040807d0bf607ac36e8e0508d21d341be8801186519b608e87cf0fa61f443cd881705320a6c25a87a514e62c8a140cd971a560c541c982bf0cb21b94140822d075634dc07080cf023a098c3f387d28503365c695842107260afc1d680e1019e1e4c2d586dd023a1f3c3e98a2d053217ac0ff8469050218b218bc15b072604ec18b8917118610841d58d2b19362c3c059824904b61f1218bc15b072601fc09d88cd117e232c2ca8919097e17dc75b8fb314da046408b8317123a09741d680e10c3e10c414a85b70b5a155c1ff89cb0cda12cc3688d268c3f17dc4fa87770c3e19e451e43178bee29b408c8eb71f661ab430f8431062e0a5230fc5f713ea1ddc30f8679123d232e2c589150e46247412e869f090e27e4755866b1f2e038406786d912e1231e2438164917f108444a440788420e4c23383ab03d603840678d2b161e047412484068d531aa44b141658d3e059245bc273164122c60ab816302a222961c08e8c912b2114232846706e20de43d287bb112a16dc3108d4b0ee9225659880e1145a224e5f18249075108066b083b480ff01fc4aa41a988421a6c10081a891232d3c419407f80fe248236fc4090dbe103a426c5e10baa15da3f1c5f70842381438c87170e9a1d3c1e089750ada1ddc31583550cf214c637e881d10ae14c43e147dd806a003a03fc7dd00fe1f8c012884d0e5a2124473484d8e5a234a3f1c02500fe1f743f188a1116a21263a2842116a63ebc70247e3885e23f43a2872911ee1a8412b8dbd0eb61b3c6c783a907623ba433547dd8e4a01fa3e5c0cf18411b7e0ea818a8c4703e462b461f93ea3ecc4d8877683a303a40bf879d081e0c1c17f81d1035a06bc03c83c68aef05fc730850289af0a5c34d8681135612b42bb407f80fe2482267c29716a90f2e2ab832987fe19aa18bc5b90c45030e14b89ec80ff009403f81f701862284186c42108cd0b062fd828106920d3468f83c085030264117c0830ffe0df20aec26d1425030e03f815b0842063c7b8893f018601fc0ad842103ee04ec2dd87ed08d226e431683730bde17ec2fb87c3112a20b44d3872302ba256c140822f128d0a062dd81f70fda26e4316846906e61f0c41689a702ba1eec4968eb50502135c4b0415d8d42133c29a848d0a161f7203fc897004a057403f82c10e4e0c5a160c07f02b61084012813b06520b0449b8ebf12810b067a18421168239d4530894d19a21ddc3ba874f0e9a2124160830c80ff01fc45942278c961a4c2f989cb090e12341e587731f061bdc11381ff06f211a21e5c74d0ed634a2195c259129d01fe03f893e81c71c6438e839d073e2f9c3b9866b0d6e390203fc56702ba056c21080c302762254194872b01c601fc19540e38e5604ec2b38895074a108408d80e300ff17bc2f983cb097e08bc4b2895b0e8a2fac350807e879717cc2b3889508423ad41e58933125a1d145f5807f8daa1dcc367881d0f3233c403f82930f5615f61678c99008d0f2e2fd85ef0842159c14083bf021615e2071c567112a10845a08e0514c225944af87170e9a0f0c0858a03120e24cc0d287e3090e003c619855d00221f3405980e2865710845a08d2d1c090ca6393815c845f12dc2be810b045d0a06149828f0002188430f846906f60b0c7ad40019c9600043dd83c31a2a1c7c7ca415d82b61084012815d050222a4455889f0bee232c45d8e050e9a1d3c4fa830d0eee0d54160428182ba056c01283ef018604ec194828119423f4c1e585f71966398c4494329884224dc46d85f712ea38fc51388b713ea1ddc3a6874f06550a060ad842102ba009409d83290e463ad414086df11ba23843e585f7144e22dc48946df88422ebc4fa89c30526251c2fb8975140e224a194c421004a04ec25f89d7109222544a442c18b6e20720aec15d1f1205740ad842108ba25620aec8b302b61c8c2b3802507de1084061813b112a0b0436f815d096e08bc0858a02845f0efc1e1828b0e321dcc37a868e82bb10844718329045e3b0c695811b02ba0314085800f00a205b236fc15b0e460b042b38421018604ec75a88f90502213436f8f68909b0a0475a8421139d1b7e08d84210ace04ec4e18d2b13ea3054464810b05260a3c77185790002003c53785ab09ab03cc78242c18842) (q (ReplayFast.packedGroup 6 0x1e6c3d6804880ff2554000884500fe042443781fd132639342358413084624141b6816502b6223406883ab02960e5c04880171af9056e391893b04ae0974454815b1185059621081fd07520ec46bf839707320354623879b0122221c3e78c65029104260008b330b6e0544084885e82a307f458f8993183a2a5c56c846b08420b141148312821316ac0008e4d10d21c8c43a815116ea095c12e810910c6219c11382c1082603147fa4151800239344348b0f07520ec4433839707320314070898b062e0c7443082c110c501fe00088451c9a05440b2886f111a07f44c98c1b08d637c4211807e82cb2ccc5d08b3082a30004726884502a221bc48281fd132611ac31684130842108c1b68dcb013214b4478840b030606844618dad1afd05460008e4d16621f2c06280d901c221a418b886102ca0d8443182c102a2219a160c2c10eaa14ac5278a41061a31e411343618492262c18e416580022cc406c87cb01c20c5c4308e4d10d21d5458783a910ce2f8c527831d10c62904160872302ca1c2a18ecd8111290c5e4228d8319f61e9473e8f7c82b71d54295840b0f3a10240c1800f169209cc57541099a56042c6cb828b08420e9400083b707e204241c987230eaa218c430887510e214ac07183170482093425380b10a8e1394007865f090e1c84436874d00a6056c17585ef09b90c5e1c980e310c216b42db89f9118e0314067855710da29241ff866b001e1a44139805305d50c4e38f839707322afc00c879b16761f3c4058493098e130c3158fb3189108a638f839707323c5455f848f0f361eb43e7804900fa31946d842279772102c0c18fb10a0506865278a4101161d542958bb90f3a1024281800f0dd206844d441658a561f2c5838165018a0384436830d03c208a4314808d0bee089c4388c470ede2a1c40a898b10ee12c432786930cf50c3630c8cf8844f17dc1138871150e21da160c7550a5617942eb85770a06003c371830717250a663a785f30ee90a061228c6084bf34dc5dd8d8683a336446f441979a6e36a46038d86804b007c41980b3004905b60b68b64808301040ed4001800225aa012c46508ce00944fa416d902612ca012c349012a3c1a000c95512420004396802502da065c473884911a5065e01288fb072610841d58d971a5621142338465161e02cc0ff8349045a007c4c7416d8e4a000203fc62d1b9602646e485eb0f721f6c3d98177032e066406d850d063a01a2000c025000201fc47889171092250203fc00100fe0094490825f0ac60c342b1816d02123f4a0b6c56302da0d842108f71058234ac140810b009e03cc03982731ec607442d2416d85320c5c5b9831300b634040b644078e5623220b6c89901ea0ed40b6826904ee0494007425f84be1f54490830d83ee0c321e4c0c50769097e12f8faa84cf01cc139866c84bf113413383c904bd0e061f583808793162c18b436186260d821c0c2711a210d865b98271076a03d444b43179f3a2dcc18980f5076a2dcc13c8241057e10846808933118e257a189c3eb16e5099e7ce829904be0b04140804f01e601cc13988b104cd097e2ca84bf04be3f4a133cf9d05320b041338280858334043f042998842340444a88ce8503046c1e4426784e61692000c001127d081e0c185d709a907460f0820708d2022c1b68e8c8003000449041658d3e3e5a000c727000105460848393075603840a84001800223920adc77706aa099a084c4210bee0a646a9400182b61084000875500fe009409d8d2b1b2e042c0b28895053216844628fdd0a5607441408109163a003c0a8804f04e601cc2d5816917a606cc0f0818308d2140c1b68aea853310842fb87e304be25d47d9877703fe12bc22b416582b634ac0858d970842000403f82bf004a04ec2b38723112215e420387510e9a17bc537877706aa0594084815104cf30cc40085f908d2221c1be4165917a0d8420541518842365c69587cb0dba047425387d3053217ac0ff8469013218b2084c0e1102e27e2071c0e11a6100063aa810900021fbc46d40019242056c08482670e4e056c21080e3062a042403f82bf0002220c0fb85bb137211a4160862c8003162c08488d90ace056c21080e300fe0afc012813b0e46238424381650482000446a8313009e03cc268815702a1000634f848708421d444f68c5b1c0a1dcc116835514e200046178c3309a629cc3e143138eaa1f9a071c15b0212038c133c595097e097c39388dc84bf10842fb88bb1f661ddc53086790781038e0ad81090b1601fc391856708420afc09d80e30e4e22e446c88e1090e0594125825f094e151c059855c81c704ec3938421077e0f0c38c877306aa29842fd85f3073a1c7445c88d911c2038c34f8001090e199c53885b7063e361a071c8d911c21a7c071410982b61d5403f8025062e042448b84211c9a24146958d971936042c145888d0a56074458e800f009e09cc0398723006e2f4c0a8858b062612643f1850303c2099a0a8c273009e01cc01b815109a1042618b815b0eaa01fc012813b02120e042ca891900b617dc75b8fb314da222430f8119085610c414a89010b5614ac0e8800f04e603cc03984d5006e2f4c0c184990a050e0618a83930eaa01fc15f80250276159c2c5891507020904391891d090e2b5c12682611112139400384a70fe220cc52d83c50862) (ReplayFast.packedGroup 6 0x121c23284671b720254126826104ba2cec3ef87f9040602041be429f91a2225c10b88b307ca1874398829f0b26016c5088171021604ac062894b0a8632cc0c088c518cd0a7e349867311660f94468893109760a7c4a5858915b507ce45988e501be119423388e307620eac0f981e51f8e097438c88bb12c5106e6d58fbb182a243c44b88cd042e177c41b4061927e108447d841b121e257446888cf10f21c9c453852b11ca104c44b82170bbe102447c82f104ba0ea41d88695072e0314070898b036a311c0308379064114ae2098cb701be063c2c98fbb076222cc12e852b1199229e20988a711c923e644b88cd042e1e745d588ed9e7e1f8a453c8a71262121c2f188b307ca2b0c574894b053e258a471c93111ca037c46fc4870ef12346398876908c2000403f886e919f21dc49f48cb906231a47c345e384ae178a453c6930d421a7c4978dbf114d0a761e083c3053a0a6c58648c98b86206a463c5f71a85231637b8772917f003c13688cc917b03441d848bb9c5608ba0d0c0d914ca12240d048b98db61b4c59448b18d6e194433d48959afe39f40638d70912304040da488b8ea22d3c52d403180621592444c5490add13862cc85490ad903ee07d8f3c853f12bc01384e1053d010601e804082eb144c0ba48778e62046a43ac6d50ccd21ce15883d890cf161c25d48498e461c9c47041c38372317438c83c2837f070c0df8a610785201e2338465012a201a160c3710581135e3a084d6908b1a7c755431b8e960c6a267c741099d1b0e35586c29067146428d87668d2f1d0c4b341818e8a0602002c2bf000913561ef84d4899f1a5c26747db8e763eca361c58b0d851f460138b2489b3136425c44d187be134230fc73f0c3d1f3e0788f788f631cfc57f479787c63d523c9c21f1cd11e4601388328a470fa468840318a4600c215cc35f0571157e38d855e8d2b033c2b1c399075514ae02d83e51482102c4d686951b9e02fc0c5808b1526169c5db44e99a2a0f0a08dc11b12d110be695846713121f3c587411b82360afc21788e514ea2d4c2e184e901b20eac38f839707320ec455f8665004606843cb44e982360afc2748745135e225c03f8879042e10bc4728b530b66170c2d58a7502361da4230879108261084212879311f6252c1f28ae912c61ec43b885ef0c86164c49885631e2614aa3d8c76f0d6e361453647938826108456188fa885f046c15f842f09d31d143b9807f0c3a13a4232834d17f913a65a985b30b861d145a0877308ca119c2ff834d05820254117442f80fe341444b8793119a280466f436182162d92159c27107ba0ed43958ab71c4d046e08d896883031d343a7871706c1046e0c088b302361f6c08d818111663eec3a2807f0c3a1ec208dc1811166106c48787d10ed211843c88181116610bc47d8fbb112e1d1403f861d10f2085c422869115161a6c79c86a512c6164c08d854316a616ac60c8c4a8237164c4b1894b1a16046c25b812b056a0adc00784e90565211643c88971fca2d4c46685ab106f069458e87e2830306044b4482d8bba2b020c0c181116623943958d05112e1d1403f895d140223343c987730e8a11346fc8b5319f616cc40e47938826106c210890f11f606947458bb9192e1e74520800f00e61e4a3d8c7b10ee91eb613e80731552140a0c0c1810ed71cac4724181830225a43a288b312ba38ac3b5479392fe1e4a226c5c308991dae3a2875b16a6338c6fc86d50b6633f20c0c181116606a447d418192d21d1403f818111ca21e42c483df1b8203d432741818ce601fc2a7894b0a861cbc459895d0f5a21e46828b53119a0f7c44b85ab0ed6344410b80f5126209f413681af167e164c0078181155d1dae2578b370ed51f6e2338cfb0fb6200240bce4700f215da403c1bd146520060f38ccc8fcf25fc0d847e3834a39ba3f0c043059d1f6e4038c1c8fab008c5f147d199c630746528a9687230bfc1c847cf837200923d8ccfb08ce06f444047ad9d76257432589908f27140c385c5dd0369197e02a8170853f192c2578543076e1c843858c291c560e5c14f44e18e2a197c270476b961230a2385c543076e13843908b650bfe2d1a34ac593135a05ac0b881271c2119b672e89628cbf1dac33d464f935e225a30fc5431e1117e612083c88b4300cc00745638e1e1a64257876f1a8d14ae3878699095e1dbc34045019a5e088e28082228a1b2adc00744e592f639dc44e44d589a20ed407c83d1081208f400744d182460f4a03fc07f12a9133611689ec80ff1da4230854f00fd129e06b8c84826304c42bc407f80fe1172234c0430d4a0b4222bc6cf0eb1113636a875887e30d8c4ca4361906e2c4218ec1a5192d0c5e26684d30d3212d203fc72700fe2392189c3530cf901fe03f892080931584316814b01263224263853500921ec4416430d891e2f8a160cda9180d08a66d88148844f095c127881a834336a45a883ab0b6632a20b2cc1d1d3a2a5a0a8c48d0ac101fe000807f02a221bc49c894103fa212423588d11c9a158c1b68905108a264c53a81650d9a0c7c12088c302b70cf44d482ff14a1054603f800102a221cc4ab80d907561d145e8871f072e0e642d985c307622afc53a80230cca2f8c59d881f0fca36a435b82630ee6338c623415182b603640a885b71661056e680887a82131c7c1cb83991e2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2c156870909fe1b243628bef1de2062c00487230956257420b87b112610b7e1e983d905be0fda20bc4ef0c6e13c216ac85d143e0fdc7a782ad149e3a2c16a82a30f0a1dfc3c3861685b30c8c20982d9146e252a16cc40703fa255216ac409060e102c0bd837b143e3d3c67982d505b2022c52289a8880f105c0d080d900fe0eac203846a882f36940d04407872a0d2c1948dd1163d0f7636483630e110e8e2a2855a8647019c4b441a180ce054665b896880d716dc0a8406780ce036419183b700fe0eac5a88719072a0e5c1cc85c3152e0ca43bc875b004619943cd80071676200c3f4880b0872124c1a9834b034201ac131437b90e60fdc50f437983920e8a194c1bb11fd0c96684898480cf019c472432391f6019c18fcda511c90b0643e8962849701fc4b5406780ce104c191831f082e106412581f903de07843a5813b0a9e225c3e18d090eba1d6c2d588b9000a233419288b2849711ac3a5810f0eba170c68488970582233419288b306f6092a192c3dd156e09c464b83b486470c7c20a88fa863f019c48742f18e6a3552052c5a7138101f62f7878480cf104c03e806705e207840f781fd0a9e225c20487551d161e744668bab060e0c7c529806f0646336c00781b504fa2ecc2d280a513510c8e745879d17561024183831f14a601bc007850301fe1c2a18fc8f50a06325441642f180fa10740fc81e704970b1c66f406b8d4a1f82033c07d03fa07e40f383f9082601fc0338d091b520c641258a8f068a01fc4b581fd03de225c09d85670816386c204831503c21d542a7879d02f601ac47a808b1d5e0bc2035c40b02f61e7409d85671c36102418a81e111f63abc035406780fe25ac18f807d08c607f40fc81e703de078403f889708261024205831507f204ec3ce817b00ce23cc4a28e1b151e3abc1a2806b952a003c0458b4b0efe03fc03586330369019e209806712a90bc61878cdb001e2d8474240679d161024178860b0f0a1b2428185051a1236a459487b70742019a18fc07d03f2079c20e8d091b5226f418cc5c30301019e1928323003a019a151c6c91a5d01f61be807c849701fc20f87bf045f2094301411b8c0620f441f88310b86046a0c0c6db0ec101f6194846b00fa01fc1bc837503020fe46848da904961d743b0870d0e2a1b6c36b831f06322a3c5b481c50292051475184fb103e005411787f110aa203c24982a30dfe1324786424b87f2104c54781c5028a170c68480c50192035c6d4824b0eb60e863958b6284971d5c40f879913161ecc033840905e20c9c120824b076a1cac47b83dd115d060620f8d091b5206045b487610a220b020c0c379030101f603e837d935e1c5c379407d80fa0ca61a5846a858f34246fc840713790ace36a876080fb01f447f807d07f201fc1598c9d151e0acc03e83f908d60dec0a2814b094e020c1de83b9058a2c343fb8cdf1bf20b0e17c8ef6856701f423585a9029508be6848a55046e261208dcd090eba1d845b487470a221e8a03ec413045e01f420f81c50392035c064813b08d605246d0811b0b862da42468cde82370acc684811b16d21d7452a87610e8e13ec40f84090ffe262c1788cdf06fa19941618ef68237031423085ab0aae046c16282c70652337a08dc87f084622b410d811a85670acc1d084078b860fd62468b68874334241d042b38566101a1d0c2bf06fa1fec46682b31bf220c2159c72b056623da117c3a1018a0fe4209807f08c204ec2358a8f076e342411782bf07ea0ed4120840905e213945b487610a221092272c40905e209042e184258f76035c06489bd1b3634540ed8655046d108e43f889d0f3a294c2728a788743104c046840b0812233417f82f39462225a153c7d5152d06062e189bc823721fc44e8e8b17722f2c0da407f8e62046c03f87270b2505961d082f314c501fe393807f03021194233809503ce2394466816506e21e920c0c07f0e4e108c47288cd02ca311c4008f2480ff1c9c15382bf0eaa1cc403f861d062a109447280d9152e3074598877900462f8c28788350e46172c4ae8597183e0602212c1ef01a6119c235814b084a108c2d4c091045d164e47285779376243a217c24f152d0a9e39388e511660364769872312b908fe153823e853f0a7c1ff866b1b3e199a0c0c897034a177c30e80d903021d542c9840b081e0bfc2d4800f12fe06c42098079085e15da2d4c0730fcd164e0d2817b02fe14ae0078a211d3110be2cb80d90eea16a455f8ea718f6319c24785cb0c9a35d441a441b90ee0bee3918060840704540f9c0e10353096c1d841159126262a030c93f00c22572040c1a511d901860f981a900c2020408a887904061cc444b88b3119a0e0421788e4840707cc0d4806111a21874398846703860bea0f9c87703521c9c3e488e48353020447d411591a2187408a820311f5045646887310d4218743f688fb035204543b987770e321c543a783c307820cac0e382930bd620fc34b8600822b07cc39886a10fda1c6438a874d07860f041958293051e1bf442b88550f86045400341f38e6218743ba86a10fda33ec23381e50bd6020c3dd883f10aa1bf427c864d0c020cac0f9429f8b661faa0d4c7310351080e3988cfb08ce070c44041f39a2a1a5a040c95d00c2234443b88790eaa187439388e5083622cc0f9829f12c61a547e38f531262) (ReplayFast.packedGroup 6 0x244166487f8f12276217ec04305f908a60fd82288dcb035469840b3816615ba026c04d0dc902fe05f863690fb0fb43008479071a27ca439c74b072a237c3ad80e10752093439747ed8756038406787ec8de737e46c88989161e036c06586f3049a171c4c248678efe1e044338a950811219e00680a50815218e2e28b3090af034436786d50e1a0eac1d8839704c22614421c5b516a120fe02d812b0fc227a44d2483d888e1e243c043518ea20d4241ac3e308ea0db457e812702ce2c4c1e7482d97f229044d24825934a2fe2411c43b0811202e2fb856f1d7e042c2098e78900b08541f6805b0b1605c20abc9a502ae27a224dc5910935074e0e989e28fdb045433547eb80b60fb417747e982fa207a3f0c58b16d91ede23f8479071627ca3ccc43b0f6d12d61f68600885b10ec78044018a4e10b417f819f067d07f61ca8400836712d40d981a981aa06a20a2c3ab072e0ec40fe81450296119c23581c50122005c79846f98e9216bc3ac4029805202ba302c751137d131e37e88570be617ec298881d0b7a18b40fd87c283db060c4ef41e383da3a4a049c11103c6051200cc5bb0e6e034c0a58145139a314458886290fc2131c04981110032141c249880b10461ee43cc860508621be23f3c48f00911f862dd8af8861f11fc23c844513c5088e5c089e3156e293414484090446062c18784fd17e91f7e7518457130906de0858aac83230f940918bd71e7505d63a5841507361cdc1e183fd036e119c3ad875d017216740c881748aa310ac39e839b0e8a27b414784030ee61b042a882f68fab01cc44847b787c22ada3d9c42d0361106e003841a8e5f265c1ca875d0a26009c19285530e5d14ce29986268f4305f46bf44d188b213423c3c1fb007e18b404c82d08ef3003c08dc17f02351cbe35c87208e1b031c2b143258d2a0c92175c05b0d560baa385c395183a1c163a58395004e27fc6fc875b0a26172432e86ff8b361c82379c7610dae1d743a38d9104c2093440480cb16a11a5e02d858507ca04ac675466b9b520c64684881e829f05840a7857a8c6f169c5784615804e0e543a88720824b04942bd4603888e048c73c460188fe11dc10f89f28bfb1e2422089df1d163cd43c0411d878a0f040e2811c86a30d4400f842b14b627b45318773016608b460b45eb8ea233a22e5c24104ba27ea2b8c1130a8615c43df83c516020a3c14b8293039230b4259803f1b3a204a2dbc39b197a3c0a2d6c0d7181d16a634e87e084cf0c5413344578e8e115a1eec40907ba1dfa2d2c1a510c5164e2fb85728aff1d6c3ae85131162206a21ec43d1ccd15de6d487610b7a207a2b3c395133d10b629382ff1d3d0d4621683fb06a21dca143c009001a048414380eb02cd155e2a185370bfa207c4c28815022e12cc2b845378a8632cc2b6811713cd14162b7856d023230b2277c7710eee0d2c6a544b59b52363a232c4870d3e2b4c06780e1023e3e5a21cc2af1e81109620a8ce0880f1a841e5c2530dae2a721bac3751165000611089a500010dc639a84af0d3219fa191c3db07a10c7e0dd8f3285bf3a4437f42d5816e1c82163c1af0237046c51142a7883a0dc42324277800e24fa131c1131299019e1398073114a12842f08067036a092e4e2808a83f31754738405380e6014c6ac41ef81a226220f3c81f0e92363a0d9cbe30756031c08a417d84c236da0adc61502f9047e2db85ad0795046e0d9809d035d0426229840906c61e1203fc1af04ee09a45144067809a09cc01b400784960c8c4aa807f000e046c003807f004e04240338787074a1e043bf85770bde1e1c2a1846102762dec16f411b88a215da033c06712d230740f78465080e1c641ca836d03ce07e41538a970eb6233412086cd112e056c487407f8212047c0a8832300fe0b1c20381e71a1237e4131813d023632ca131c54318f62b4440f8831102a20f4259860305e1047e66f88e4800f001c0338425023e0542099c849198e239a08fc32300ce01fc20381e703f2119468482d50213252c003c32312aa098c00388e512d21c8c4ae860b146e04cc1b4811f172e042208fcc1d0e3e3c544c641098872042c0ec808b011a03647698c1d152e051c1308108800f098c2b380670a9e1d54397831f0cb20edc47280d9183a11945e88407072e0e642e181e703f20a9c54b877900461e9c3d0800710221f4c3f4811f0925098e393896904c61cac2b3860b12ba0b1c4b18b9712620c8c03384870d3e34245b485c308ce37e40fc881f0f32205441384b50a6e132a163c0670e66192c349840703ce07e42328dc3058d13960698e0c887310e42bf44c98afe137425d41ef83de101a21cc8670af1109647d8ebd1295108e1c9839511d5101e033846684c7019c4c98954823f047c556826286f3342438a864b0ca21d74464875a863f0c7c47d434588a20f42191c06713250b66382896285ab23ec08987bf077e180c1a48842854f342418c8da906e226f20d0c69f1be9019e125807f0646068406c8027074a019c209846102760b642b3854306f2101c0f781fd08460edc1d5839516621de463d82a7100a20d421c85cb068a1664659810b07a60f641fb82b1121e118409d84250f0e0b5462044258efe1c24364885c8847068406c841787560dee1c988fa85bf183c70a85670a9e0dec50f8f4f05be12f44b183f705ba)) (q (ReplayFast.packedGroup 6 0x14f230bc61d0c2d191e32389548c87190c4aa463f8c7e2552324c64912a908861108954844b08944aa420b84162552107c20f12a9084610889548c0f181c4aa45d38ba625522e8c5d112a9173e2e789548b0316044aa45898b1225522c3c58712a918f631e89548a7714ec4aa46358c6a2552318c63112a9183630689548c1f183c4aa460b8c162552319c63312a917762ee89548bb7176c4aa45398a7225522ecc5d912a9085e10b89548437086c4aa45df8bbe2552317c62f12a918ee31d89548b1f163c4aa421d843a25522c6c58d12a9240625b868c91ef372c2de8d8c91a329fc3f489828dc71b8c48043298e1a009c4898bd901a207c41d5814b0762262438c8397002e0ca462f85f7144e36c4448ce9708690ca61948e1c8fd31fa440d47fd812a1ff4400837e8987272c54c84c3185521fe12b8d7690e70fa43114867934a0ab455d89e8849738d4125435f84ea0cf41af82e705ca1ab402e46f39e9206d21e1c45107b900961c98027161e0eac01283c2864b2c3c126801f1bf21bcc3e287610b860c92382c8730e0a29fa370c70b14fd0d0618386e10681215e06883ab0e32215c3ad485d8b8a37f242ccab5059e00fc3d242b5856a32e232fc21f0cbd1406280882290830f7c3c98b7707a51ece6f089a086a70d4c164451f8a3e146427a478b90b22bf4196817b0f651bc625b81248ddb160c44e41cd87c2388421d828908f20e140e646df934a05ba363c697097637aa322c04d011518e61a783208c373774583460193e6102a16ec28b05ba314c1e045fd87da11cc1eb89e28a4311d4205817b13c5146e1f2890c83730f940c88e351e7629a40428f58804b06e401244db96fe0f421acc1a50802003c07887e2839f11e41ac81cf151913561d286590bd213541d286590bd227e445988f7074a19642f484db0c9630d226dc0e1116623dc1d286590bd2024614b8393004e0f145d781c51536388c1a580911dd9135606c89f8861312b425b8db5129508363db8601041a2bf211fc309047d06760a7819c88e319144aa4363801a0c0c0d286de8667225c0d288cc865f225c39681ef11c9075e39688e4833b1c944b589690d9a29d20a7c921121e110419988fb029e06743c4878b1d42102c36389550882075c3ce8e8b02f6140c2928529065e003c184872d0a4e23940da839315ed0cbe0808e8701160bfc26d41d7912e25a436684d4833b2484750892108821e0449084410666053c4ef84710b4e075c28185250a420cbc5f98565014a040c0ce80f708f2219c23d432f92421104199814f13be075c197858f0c7211e423d89e30e5a0fca197c9210882053c4ef85a70bde25544488363065e1c9426dc7290dd90cbe60f832f12d211ec0f085271346225a0a7c921029e23943938ea10a36136c19782ff0c35146e49f895512d21b341e344db8e561bb20a7c93f1242110419986cd1082225c3ce814f12d2069c28d8bab001e01cc3d9817b15fa136c4aa85b917d605e438b82151d4e21e226dc21d09b5146e4b483a508821b341e389550f160874238847908f61bc4294851b036206d4324864503ae058443343c78b721d820a7c4410f3a0e9449f86cd0f1211c442e88cd078e1c8c2fe895d0dde224412e85291d420f7454a884506c6002c4988527096e11e40da814f020d0f1e29283c68bfb11043c484710e4617f4377821d0a5220cc23c847b036a192432281610c1e219e4f183f290bb2eac60f800f0306175c03987b2908324842208333107b1f2447d48258b8a1d82308cb0f1312210412d80cb022913562e08760866724841448611062a0ccc4b4883d0b4e2892199c92110ba18441978a410c3625541448e890eaa135447283db06661cac7128b81149a1bac27e818a8c37267426d44d590ba2484308832f1756290426a88791d12379c44b8bed0f3a149c281800f02f214943ea893e8c23217474486cd119a34bc72d832307c22394459824f0c22378c4b44611851221747448d2f1e9e135470d83231cb61e2443f83dd0efe219c392861111a21d9454a85270a06186c55e44d587c60d14744885d1a5e0d7c412433393be3a841ed83231d12287c6978e1b06661352495c253108924a62588c8c924b2fb444b491f92d618263048954923b1d2c3ad89ff0636167445c491b9d4a120c75189848943128476749158bf63174314491381a2330209ac1350af519ce3398c36887310e44b143dd8ce60f72175c2eb12c5132633984c8921b2ba44b142838ce60a0a309c61312c524263398cf2920f346c4b14903936e258a480cbfb12c5190632089628d871b0c4b148ff95ba258a47cca2f12c523de3398eb891eb292c4b148ed968a258a471ce5512c5237e72b896291a337544b148cf9aba258a464ca0912c523166258962917734744b148b1980a258a457c67316dd22b65ae8962914f2a7c4b1489d9406258a15bc2b712c50abe15789628d0b1a144b142ab8556258a15ac2b512c512de25b89628e031c044b142b18562258a355c6ab12c51a9e3538962857b19cc15e47098ce61c22347c68f12c51a2e34589628d131a244b1468d8d1a258a343c68712c51c1e3398706912719cc4b744bd8ce612f2358c6730d611abe33986ae897719cc25d489188821dfa29fc47b08f20e1c1f944838b660e8a0dcc1b908cd0c5e24183168a3b147429f48818596) (ReplayFast.packedGroup 6 0x4e00988b3000610844908003082610ac349822d0e6e21e4218890f0bee008c7a28041802e150c2ac84c10a09008e4a788970b763d1200ec1af005a06c200bc98d0c51004e00987230601004e2fb8693000610c421980170d16004c0418855003a343c38b8d4b0a0a144c7b2401d8d6e1bf200bc5f70e6e08b43498755000610c4219842b002e02ec6d883bd051e32cc2b785730e2e152c2a48d0f003a204c42784b30dfa3f0c2998e4309ee20e401187a6803b36c43eb882f0f3605dc011801f003a390c259881510a21bf427b8041012e18a40ca85cc8083189c31581f50b99005e2fb83b9086210cc215842119561ee43fc8063002e15bc2b68117077a00f464c82cf0f36131411886270c561c844428bbc802f020c42a87b90ff220bc3eb87a50bee1c5c2a1854b0a92343c01e81770dfa13dc36082a1002e0b3c0ed8023003e00740cd84d2802f152c3eb854902ee39f42a187c7101a1ed40208017078a1e6c07389770ad2334c6d980690996066e0cd86250329018e21984310f721fe43d58cab084217dc61685050b26152c1de857d007b0b141bf8251181a1e6a009c7370bee000c1dc822d0d2610c421984210d1632ac3dc80830f561fe442a8063078a0b34165811706fe00f428280470e2e004c68786fd0d820c9a01ec5f70106215401e879b09de15b438b871b1a1e08dc36086fc89df17dc2b484c50c4e18ac5de8ddb0b7e352c4188d0709dd018e0018431086617dc39b868b0106215411686930eaa0ef4659856f0ae61c5c2a585491a1e30b437e84f70d82018a345c5f713023dfa031c003086210cc21085f700820b444c08cab0f72076c41787f906fe0a84031832685432ef42e68628845b1a4c0018431086610842fb873702260ee42b7857304520f1438b854b095a30b43dc80830516343c3fc88550dea1a2c348822d0086076c556801f00361bf416886c10d6e0c9c1bf422d8bee044c39b8573095a000c1dc83c505161a4c2b787171a1e1bd43458431086608a404188550fe21c6c150822d0d221bf435b866912ba1aa44594693800617dc39b869302260ee42b78573078a1c5c33c8d0e8d27000c2fb87370d260a5c34d88490eda0ee638f83b90add1db63b683c4909317dc38d86770ad91db6760876c8d273d142a180030856108420985f70e6e32cc3ed83b9077a19dc3b6869310923adc4878921116621e444b894f87da085429046778e2a19dc68748c78fde2392022c6930265000e46385f70e6e25cc513877714c2046408b87170e9e1d3437a83c10ada0a2c1aa84ad0cf21a2c29886910c4e253c3dc80830a0a352c3d587f10a1e134c020804500060a824a7c5f70e6e289c3a787770e9a25cc08c8a6107820d5438b856d0cf214c4313828b0dea12b43458691129e36c44c3498d812e189a4a7c5f7144e1ddc38b874d0ada12cc40a894e930f3b6c26940bb8bee02ec4c0c5f7110d255e1f08c7d061e255c10889e308ed25fe6f186cf075236e46a881e692f30f841588e5a9253095406a89f889d3044c08887a5161a205449442f99a2a13a41e0810d051e1e6a11ac45712ea1b5427d881f130a1fdc4bb8235051e0be41a783c08abf0374247855f065525de4c583ff048e0e74147823692eb115c65387590e2a199c195898692e30e2c036834285bb0b74177496f84b2308a431c3931c462f341e247e181a2218a3d8c75b0e321c543a387490756199c3b088250196143c76b467b8daa1b3c6c88c1b0fd10c964048324847b1ae435b896283472ddc5c28e52815f278c1c6817b0c01016602c853b015e0b940d1823d081d071e257864b090e187c5b287b10cf629ac0e3835514e20b7a000c7e1025600044f5488b91162aaa420c0eb024621024b3c02300420ec2101c6950405259634a8d090eba2da43b08a550e8e14441d487ed0fd123fe12e8db88c2723fc091861292c71a64257867a92c31054012495f8e8a1cc41e0877316820a4c6c5429d811a0a724adc6430a32191a34ec5f70d3925662258a1b13c6089423f495796ee0894187495587ce11dc23c821113c5254e25c86868833106469a495181ea2b121f8c3f1067d052e1ed814a8d770844112808a883b10744de43fb852e010c17e85a9181a09441b783771619089e10e847a83fb182c3c040b5803e091411386bb03fa0fec0e080b50f3d195e013817d0cba0e6439080b707550b5627d89850cae0b524a7c8510df9252628986b710350b1e0c182c68bb717442ed8502928f04ac1f189c702de015c5bb8acc81fb03f41f4816a928b16ec583493d8cda0ac457084b892070ac448149398112302a497c71d077619fa48dc53b09d91bae35085b91622115c226891a860b069466a8475088a2ddc037833b060a1bac27e8525125d052e6ad8c4c828f00fc0a3814b0216025458183d4925f06340d8488b84820ed2433c53b044a191a3a1c9c702d518fe32180ab0c7d1d064ed89c70c910d4639e8350803307c400c45378e8614da14ec74105391c3e39e888a8d3b1ce438745058e8614120e1c4611e1506ee0dd81c285fb1a7417e41bf8e7a06fa41fc3ed10cd1cee39f8f088b271cec2c9465f87da197a378c58b0de117ae39e85ea8c0b1cf4302461d87c620fa187c3e1061d0006043800081f7164407d45958c3a16522f3c61d0bcd1e5630e87948a8318742a0453d8c3a))) (q (q (ReplayFast.packedGroup 6 0x944b4800710f2048c4be8965112e16ac10b808081cb0104487804d11f62334012887712d625a4003887912fa2f1444b4041804a21dc4b5804d11f625a40038879178601044a585890c162e22020c02512d21d2c1ca80270a860eac4b28041019e170c2d987210caa2342038c3790e4101063a58395075603843978982804b001c43c8025008225ac6458b33112e1c8c03888cd009a23ec072815b121d03961188a53034a11445dc8213001e039428180f31f3101c6391895d004a01046458b33112e25ac0038879062a37cc051856711f60314487845101ca102452781191a5e3d3c1a2812b02aa185c28180710212022a08cc72312ba00940208c8b1be623ec59988970ace243c527899f12d6114420481f317c620ac34a83970f4e097423286b502321b241858c3311fe2d2c045848d0bde02347a54025800e21e4020896b004a2ccc44b81950e4625746f9825d0ace23ec232890f126211441e18a4f01ca1e044718616832b2334026872311f6065451287670bca140c0ad890f08a22ee20adc3a507f2056a0cac04d11f6233439183a501ca243c0adc99714fe03140dc85e881cb11447454041800e0392012c0250b56177c5df402592d61d9c391804112ba265c051890f004a289447d860908a21e02020c72312ba1d9c366896b000e21e406280df112e085c0da85290082190c324860f0c161824050808b144a140c381836704ba13645d6868e8083037c44b80c50e4625743b3896b000e21e401383a513b616244988f531296071c020825d0bd223345128439167a056c0454185844214ec32341198d22224c5458f5311621c0415884b711f1013608c804d127e1f2444b800710f20094466872312d2262406289650b5616e410b87e2823325844874053894a01cc01b81f90682140c37384a115de2acc0538390809b1ca4012c8cd07260e944ae804d12c2243c029896913120ea401280c50482093413085e90826046449f8067112e04e633d87b080cf06943ce800f00e6019c0fc8503060e0cec206817b144104661c983a904c209345cc89891bf2001c68486950649014e4b0890f12ba23340658897034a1c9449f800710f201844b58231001e03cc103807300a6140c7cc821314d228e473340cb8f923d12029c6e317a609cc26a404d95163d4c116894b009a014c487841501963af443c40cb94fe09044cb80c5082a1a441c9873700b6032c174828b0781032e1b684df02d201de085879080a70134116894b1ea62a2c449869112ba23341c983a508c20edc476807710f2016c02988970f9226241d4893f018a032c120817d0272003c0c28a2105d20a2c157808b011a1f444fb81191b8904e6348800901f6127428f803709ea01b42a085cf0c7a140c0ca830717fe04e40ec841080a721e402d83b700a601844b58231001e09cc079807308b6229409c8a6902d108c6074879d1472114c22a82130c3101de4668007127e07bc44b8053872626241d480c50482014c007884d058e205a026c22d12963d4c54588930d22233402685910b1a21e40898ebd0826105448787d1122623b41458231112d0136116894b1ea62a2c449869112ba23341c9893f000e1f24071887900c2225c4ed896b046e243c476805b009a104c745879d177201da026c79113ee042c145804c846f1a7c53f8415049a198c23385370c422e52026c05b046228e41c4804d05da003c0b08a488463102c3ce840902f6003c17f8a210c8901de281800f093201dc13980f3006d08b67a9822d0b16160c13b8878845b1a444498f53113a042c480828b0fa108a6380896a832b05bc0b483ef139223b4073c7291125039639282fa816f276c5c840978e9a341a020c487108a377c5ca4023842a225a001c7370bee01041c980450276008c2a781951c7238240018421086610c414a85bd0b5e025a059c897119a1e2c487409787520eac53a801f0d6e2ca43e680e5016e02ca011c01312d2025c011893e812f010470487370bee38e43a280450726000c2158421012e16ac2de85af0b72245c4468905042a20dc4618df3161e096c12483ab1b520b5468b873a808b21e439b80410bee039c71c86f50006044c02287d10ae612bc14584ad0d1d07d6434885f0b4a3962073c0410e6e004c2fb887b02261f442b7857305161c5c2568d0f0dea19e434740418bee066c3df80030856239421080410026104c1788cb301ce042c1de89231222226443d879d0a4608540bb80f507d225ec120816706da17b445a419b81762392073c7370bee38e400183b90e8a2394073819b002e16f42d781f50ad21c8433b86bd1a4e12ca0fac3c50cf212cc40988310d6e1d6a022c5f7022608a40cd85728083239402080450b821fba022c8e500821cdc2fb80451c721fba022c003086617dc39b88e50862005c3dc88270c4e039c0cd85930ada17c41de871b0a6a13dc285853117ca011433f419b8bee0ee42188433185a212433a86790ed9010639b85f700060ee421884330a8616ec17880410ab2005c31386770a0e328a073c0e71c120656009896882ef0fa477f40e7802617dc07387371c7225a2073c01312d2025c2dc80bb8e5a24fa04bc003086210cc21085f70e6e2f9431480170c4e1adc5de852f022622244de4063870a2692011c745000610c421985f70e6e150c2dc83b90fb6352417880171859) (ReplayFast.packedGroup 6 0xf9407882ad134a0b4c23a4035806a24fc10f89e5134a03c402683e50d8e080c076827b006600bc13981f90436042c09389e301160bb442d828b079a2a4408d853d09fa13fc30b87090f09046e4a581b9118224b449a8a010235087e07883e5047237bc50c420f888a0f5a076c0ed001d080e02686c7097a03b44f289a507ca16445428dcf001e278c50c4035809a03c41f282e3041e187401a893f0b2237b4101865f018a1cb410f843b046f03c412088e5075e243a10fc21f07ca11d2101cb770a1903ee1f28202806b12f401a8033127e164407d821b0cbe13b428c8540841f083c49f422d888e0f943c0847d0c2e271a107c22d01da083c007422d809a03c413d86ae8437271c2c78170841f03c4135820681db048c07681f8840f1abc026420393d21b7a0fcc3e513d226940b341f381e20f9416b805516ee0f3a0e3c05b13b903c6078830f00c620fa0dcc4af0d32050e3998c7281e3050c15680f107ca049c4f189a5079a11d2078c143055a26941f280f102de0b6c0d1c055032b2ddc23a41939082003a0aac9a507ca197c544816a82870f942fe82e500aa2ddc41f8474823724c44b4869d18f903c60ab83e5028616242c78c7d01e211d45bb805505ca0aa41e68167018a25a44a58b1d127e383444b40f1828631f44ed858907ca278c239812701e224c408d894a8287055c1f2814302aa278c1c685fd024e068c15482db02ce27242ca4155809a050c0ab83e508ea2ddc22380550f1e0bbc39186ae828718742c8805b02ae0f940aa89e3070a0e342fe81271e760aa40b3894b0f1e1c9c09383e502861ea458d41558b22187402d815708c20f9423a82e508262ddc223843b079a0aa43c9878f0e4e252c0aa815b9876243a0aacc6b12862c7475b889a828b252c0a1c93f112e3adc472411b809a1ccc1f284af195e2d92078ccdd0f1e163c49f40e78b8a2c62033cad51261014e47083af1215013602682b112f2243c029851b0826111c4b587510ee61bd447c405385622ed2026c3e50e661cd41588aa5129500960268969004a3d12026c025127e03c402988b3032a25740738de50e321d143a588cd009a0ea41d5896b121e23ec12080c508a2019c44b85c10cf61d82073c0f1032a2574055893100a622cc012893f1bca39143ae875b119a013440785bd11f6046c0a1866101ce35fc43c41438cae36e208dc967092102ae3ae869f0b7a1d6c367897f0cae363a029c4610eaa03c43ca8025127e0afc0a1819302aa23ec46680ab0482046c1d580c5028a1d143a5896b121e11443c085ef00a6225c0fb89a280a7069402987d8828b046c1d580c5015609040788155119a0afc0a18025127e11843ad875d165a144c2d585af112e02d448787e3034a014c3bc411b815609040788155119a064c47d82bf0286009449f84610e320e541d38b2d121e051444b8879034a03dc3e78053001d02ae0788155119a064c47d82bf02861964012893f075229fc1d8871914aa243c062875b165a16ac2d785bd0d9a225c3f1881b034a294c35a82c7023602ac04e85030942003a0aac24f07520e641cb83b103260afc1ba80f1004a05546d38d8315ea30543e281eb0036005419082d105920d3c34d82a4828703c41d2895d0bd2056c6f185110d9e0ea44b38be303cd03c6012893f0e5203c208cc9ef09c103c60788025127e06e444b85d9023221e4013895d1126379432588cd009a1b8447d890f0e1a1e846fc81a5038e1b3436a881f0b2e1d243ae859b0b321c841cb814303e622ca0a1c0270e1a009449f82570bc60ec424089671bae031478485650b02252a078c025127e03c448787290372046443c86e112b903c62308119074a07e41fb8025127e06e444b85d901e2050c466804d0fc623ec105821b01160adc72741439166046443c8375049e11ac60a8ef3112a050c1a9880081e307e445981b9112e009449f80c5020203c400781a51de623320fcc025127e06e444b85d9023221e43868f5f12ba1b843d08df91bca243c466804d11da23ec0e386cd0daa207c2cb81f39cb21f8c40b820b0a55071e3ad871914a60eac10d80c50fc506e608c887910ae25740cac0251ebd0466012893f0e5204620c9cb710099058e1d88da904b6261209cc221041e022a08cc1191262009449f895d1ea637944668139112e1c142ec821701ee1f8c4874119804a24fc2c781190bb2085c07b8e171e3a12044ae815b016e0f9447d8df30099056e4ae88b31516178a08cc897023223ec0ad8155004a24fc0b18de512b9058e02d8697093612f4309415b823223ec44b8025127e23340ad80e7008204e66bb8261049a04e20adc897004a24fc39488b310fe2572073c69101ce016c1f288c91bda22da0aac8b306ea305457a824f1de60aec0c986391f6d0396394839301c904660268393004a24fc079c72901cb267c4ae40418e522572012c02512d20204020408584f6003a040c2030cd50106012887712d6001c43c88cd009a23ec020890f08a203940798119112e294c7458bc5010a04ac30b8080823300944be896881e70104487804d11f62334012887712d625a4003887912ca16ac2e285b9112e020459f8161143d0396012887712d60104487804d11f611444668969000e21e423087810f2a020450f80e502c2058c31d89650fc6171444b40818082243c02688fb119a)) (q (ReplayFast.packedGroup 6 0x3ec44b4265884a248210fc74b04ca235c4ff8aa7043e265a132c9c706621e0c30781f3119a2a9c47241f395fa11ea078c29713da25aa04cc415146901c604c813300e2162439b81f309ae1c542f7860b0ee225aa044c089089624e4078409187d22082038c3110ed60c4c4a587370726024449f854303e62dc438a80708123133c020401f84ae007c048413f859622041a58cc482670c440f986510e2a1c7414b8737026626241d4822d1cfa363c7a64133862207cc38a813f099e04ca09fcc750e561ca446d40fb8a4605dc1208c76813321e404c82970d36044c4d5409990f20c4c1888659052e1a6c39b8a43135607cc3408daf0e2a194c34d829706160d2c08880990962204c40c879b0f8600ec00f8ce681330d2c08882970d360bf41fd8099027e33142318ac68133010c04a8099158e134c00f87a7167620443f2826501b2125428880fa862725a43918311899e2572185c5a9193234ca09fc13f027a007c67f834b16190bee11687c485930cc416442f981c233ba164c95912a90a4e5bb847680a7014c486423f8b7a02d20c3c187047e022a0e5c6ad04ea1faa04fc1ad15fa027c03d41bb887a149a08bc1a717d61e2c366840102f1025e2fd84330dba06fc0dd81ca80430c0401080250ed5008617d828b052e1a447a68f390e5224fc2a186a10d4a1cdc1478293012e1a3434484ad059216e45ca8b65162a045c01087a71022124c28883c685930b64380892106620c2443c82f913b60b2428140978a861cdc145896b012e2d94256868c812f1d1439b83bd07761dcc39080970dfa1f04427416d8226366c0b6430798da000c63e42fb86020a2c14b86a51a150be64ed8139092e14e417c84f484df09bc46642f98c8e183c70842c98662182416442dd85ba0b9a178c27511990bbe2568c2a8403325c100425f92060ac426d4197938e0cc423e4181878e1b6c3698d9304bd04ae6c982a7032e16f40c0400182560f8c73c8cdd15f60002176c7310bfe1dd2174ce97002e1eea171cc4d11990b8639e84331956076c6cc42db8d46121c75282370ab1056e307815a85af14b423842d59cb2220a034cc4f00d10b4e22c83d08593219c5b342c78b723a8c37c897483170fb40c589a508920e1423b427388f211fc5cf81d906b6022a0e6c3e9138e31f423c418b88f211fc22589e283132f64487414581a2028a04ec72712ae02747168725028902761f0843b05120f4415681cd1c5a1e647298b81071a293423a818b0a0202740c482730ec60d0a162c5810ae907fe2f98d4483d707ac0ff87ba85870d5c18942af8aee1d6c08a871904b60ea20b2c3950ea210ac1fe40b98ea20e4c0138a5b07fa05943ba8c5b075202e42cf825b0f3d01262ec821d020206bc743817b1d1e022a00cc1f10b7603641c9801916161b94024406380c621f213dc5870c1607f44338a1a83d307a4219827a8553276c4e38170854b170457c42a18d421cdc14b84cf1856290c258881305f21e6c68a8357048e0f1444084e8851b1d1453a86cf0daa0ea45a986570cba1bfc40f42878d7e341a0bec3930fa227dc0e287bb0f4a1fcc3cd817d058509ee08881bf0bf6072a030c00700c1059e63e876680ef01dc0b3427783d217d2135ca250ecd09a62f7873a84770d4453f42398e8e1d2440f42378e36151c43a829e803f005400f82cc845b0e7c6b142218b86192c333832b0eae073c14f421f8aa601c2103c9e305c20a1a0fcc36d059d07ce39b869b1365073e1cf828c8373170c64041a38d4a32420cac54313b6021c02b8035133605c2056c9c713b6251c23c847f088e11145bb80ad030a168c32440bd817a0ed20c9c1cf08ed014e15886ab00a505be359895282b7278c0784157875236e46bd83970732259c6ec41558be61d3c24f8e971c65054e2a185f7118905362c7874281f7143c3af40f186621aec23e40ed88ea11dc3c786ba810b16042bd405387c211145bb89e3168501361ef85891b8100d60458e110442246c0b784ad06c100ce1ef8a56805f1a64498400b87ca002c0f980f105c2054c0d1400b81e20f94076800b02562b840fc89fd0b41002e078802f01f6048c00585a1001600bc07d812301e20214017865f07ca05c410a81e102aa03c407d812300161f7401a8033009a12f4076820f13c60bb435784ed0a5a150427e84ff001e062c1398053045a1e2431685bb0b722262029c4430e0e0dac3008310801700cc017804d097a03b41f2820f13c600d42a780f1001608ec1358053029a055432f84431c6a0dac38384ff09561504276414d81da0f9410789e3006a00cc01780fb0216053423a84471ff225aa029c0f104d603b41f2820f13c6081c1764033805e00cc0ab80531295055e4e3830e80a700d42a180ed07ca083c4f180f1138e05c407d81230a9e09a45c1842d04d6031402682410662014c325896b11ca1854487403381e200bc1f289c702e200cc55c80fa805f03b41f28157005e048c1e7843b03f20314420823682af03c4135815701da0f9410789e305da013435789db08ea104c223843b1296056c4b5402f82ae03b41f2820f13c60bb402680f1001e065413d802f09ce1aba076c3e501e20b4c07683cd055a269423a402f805e216a076c1f9018a03b40c9843b0371080e223896a83730e9411b419381e200cc154819311c9046e58e889681db) (ReplayFast.packedGroup 6 0x243c4b483e111f60e4c00988790082233404cc3a9132e2474124825b1e3d010602a83e711ca0f8447d801310f2063c1c380410bb208740da81af0faa01e40b989b50132252c2c085650e521204254895d0dda1c2c4e540999d7a0594209896b066211ea020c055062a0f9c472874b07c223ec1c9801310f20ea41d5875d1b26031c2de89830fd237e4020407b924201de012800703350156490802511ca013e00988790073001c05d401380260fac1f6818a802700e407a88e501ee24fc0128921042a002c47d8393009e06ec4b480c5013225ac009894b075a090403b841313ee0a2c03d82e500aa057c4f9870f121d01ee012892113c610fc5b540778072031407a88e5004a248410a8475132e02bc487404f807203d447280251242002c47d8393042a03dc49f804f037625a2027c03901ea239401289210016085407b893f18fa177c04c806317361c8c3b3827313a2257436681c704ba2114498403981fa248410a812b12d200e463e85df173611e40d781d513c500e6095896901fa248404c896b001623ec0a88215031e004c4a58039062a013c23a89e3071a0e1409487a900f605ec487842b0171013e00588fb082601dc05c8055171d00e607e8921001623ec39b804f025605444b4809912d6004c4a588051262161449f8393042a04ec0c788cd17ee104c03b879113ee0a6401c805513e6243c3a885eb18b618141aa89d5080608cc3608c2f05ee1fd43fb8815062e13ea095c0fd1242002c47d8215009e1d5409588e502e223344e88bf71736104c03b81c302b2015449f8a1b0f1e05320b8c0fd1242002c47d812b11ca0e4c39b804f0276063c3f68417127e16442c2899f075224c425c894b12ba096c12487c5045a285414584af11bd04ae07e8921042a0e0429188cd1a7225ec4ae8b63040e05dc5cd812b05920732095c7550f1e11045f440fd804a23941c088cd02a203f40b8812b11f505c6012815111ca0e04466817104f225ec4ae8191039b28044b54171804a0ed447240fd804a05443aa88e5009e163c49f80fd10ee23ec4b5819106c903f6027858f127e16244a585430e6a00944728381119a04ec0c7875510ee25ac1538d09063236a407e856f02ea042c4878bd714721e741b240fd900e0724117404f81fa257402788e504f20ed2027c0251242085432f816b009e05c20ddc7ed03862332027c04f004a248400588fb021608543c8841317ee11d40e9807a81fb03f410b816b021606ec01289210016073447d41bb81fa085c0b88055009e05ac4728381076a01ec060897a81fb03f449f81d701fa24fc0dd88fb004a24846ca810b039b1e442098bf71be623320ddc00b0e5a062e4908141804a239207ec65901fa05ac0b8810b00b63d4c4988487031623ec0058921004a05020c5c48702820094490846504ba27446298790828323941c088cd02a216e436b8d7881fb153c32c821514d22484012806111ca25ac1c088cd1c6a23ec0c0809a81f7118446689d1037611d2078c2ff1199018e03184b4814f03ac59540998f12062a02fc35506ae27da00fc297003e2c2a01ecde50b8235dc22b8b5103a21d82015c39b1542104c01580f104ca017c01e8f2113fe25a201ec03d0132099439b869b014e0a5c1cd8aa1082603ec472813b05f5029e09d8737052e223417d872d1105023e3f788e6807b0a5c4f6896b007a21e203ecbbd011e0254167403d81321cdc34d829700560e6c550842908260f144f68ab1084a01c437a8a4300fa1e0c2f7803d08520e6c0a087bb05be1f5c27c87530d822f7203ec39b1542104c03886f500fa00ac39b829714860e6c5508429078a27b4558842518de029c3148f210d360e6c550802b028214243148737052e0f140898a43156201c44b485af01f9050601f888719fd03f6214839b084e26f42a68286814f0a5c34d803d83f6050404187bb059e0b343ff803c813300ac1cd8aa108260a5c4f6842500e21bd459780a70132248c637877e814f00ac597896901e20e6c550841300bf01c437a87890efd00ae1cd8aa108261cdc14b83c513da10941fc80710dea0afc01580a7039a017c3c1860b01fa098c43d41cd92da03f63928cd6814f0a5c4f6896b00e21bd4212829713da0e6c550802b01fa271c209805f014e1e0c553860f02d307cc46640fd8826026402f877e814f0e6c550841300e21bd4212829713da00ac02f87830c161cdc1e2810b014e17bc34d89c701fa2534473861f07d224cc0cb89db06da353a07ec39b1542104c0e688e4814f24fc2c78921138e03f4472405f8f1a0cc4491402b87361cdc14b8aa113da2ac421280710d36087c1888313064204ec1cd83c502160afc17d8921066224fc4e3858f005603f4441402b8b1e176407b86490aca05a427180a70056017a189c13b082627b455880990642226c07d88e905f7265c53f8255048a0bea188c21f0e6e0a5c4f680710d3625ac14b839b078a042c5508429082627b455884250dea0c8443c8a4302260c4418988cd1b5221641bb82de86431d2c6c8875b0eba1adc2e38a3e8623245c48c85810c1615e210fc73707362a8414b83c513da2ac42128071043e043c2098311119a25ac37a892106270cc43c1860b0c1e2bf4113885f0226223a188c3191b52342451f421f821e1cdc1cd8aa10826109403886f5052e1a6c078821f04ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c361806712b900e6348802512420fb44ae8f5300b6172a016c02d12d232dc01689690082004c44b80251242027406588fa805b00b443c80a711ca0094490800b11f6018400988970c2200b443c80a711ca0094490800b11f60fb4009889700822334106803900ba262201cc0a711ca00944908013112e0afc4ae803d007202a6198896a814f004c44b80610e5a209449f4061805a21e4366806111ca02941d088cc814b01041f582710c460ed4075800f06060d8c0ae840f0712061a03fc0410d9a11843958b63119a2744053887302ba003a030c02d10f2009449083ed0082004c44b82bf007225ac22080610dae00f44e8819680c30094490802d10f2002c47d83930756004c44b895d00bb037c7af40598db6045411c4039805a21e40128921001623ec1c98013112e1ccc14687c91ebe2572016c7330026225c030896900ba257401688e501a2028c01c828d14ea35dc1cc86d50d9e210c3f44039808200b447280251242004c44b806112d2379c4b58331078601fa016c02d00722482016c04100ba257403089690276004c44b83e701520ed4016872d018a23ec49f85c515ca252c2ad85610e3e123c02c840908162fc415e89b5014a04142648d6e8153004c44b82710e5a233449f8b6301a62172016c43b076a02f43968105142e3944144802d0446386a03fc013112e034420b405d8e5601844b48013112e2394012807f119a274402e87e1127d017613a804111ca009449089690026225c0688de707f2067419e82ff082e0f8421d805d01d901fe03089690026225c47280d11bce01fc4b58b530756306c2da85c7072e058a03fc0251242004c44b80d100ba105a030c04100c225ac392893f000e2484637844107b9018609d80410026225c39287270e4624fc472895d00c2034c490809d11f600641c980e3014631f4466843d0d7614fc02cc413053a27ca00cc00300310106020890f0026225c02c872500fd010605488fb00fe075c020800b10f2004c0c48896815301fc0eb890f00fe0104009889701520314068887907da053408580f30662296c4b540f3808201fc05480c50026225c0688879138e0fb410d8b7d029902a6487839b075501fe03f80a911c903962c4864281732c044a540af82ce25a203fc93f00fe243a054c93f0026225c3e480a880bb0cc402e40a98026225c487893f008223ec005887917b2239403fc7270026225c087896880bb0f842238e3502b61e0202ccb2f12d101064908041121d0156395872d00c224fa020c02511ca004c44b801d12d21cb4087893e803b009465b4013802621e403d804112d6007402a88e501761c9c4b4874500b21e3c19c8ba91a7a243c02e80a9141e02e44668beb04e22ec202cc04112d60154472872712d21d14395801d043a017407288cd16c61d642d5805900fe0ed202cc05511ca1c9c4b4872b043a017407288cd16c602ec00e80af08ea27cc4ae80c5192e0ecc0d080591261039602a88e5063a2caa02ec04100aa2394393872b08c225ac398801d002621e448780b9119a2744595827108ea325c07780ff0826380c182845f11f62e7c0ec81dd07362c044f682dd12960a2c26e805d13a502e602a88e50e4e25a43958b631305015602a8969002621e4392893f01b202e204cc3ad01b23d1202ac01310f201044b5801d031e039419c890f072a01541d483ab1b262d4c06285ab0132013c47d88cd1ab603ca04cc3950756031c06a842b02ca06fc266879e80ab00740728339121e0264230818f043a01544e8847e81cb026449f80410eaa1e3c2ec821d0172031407b890f1c5a1f8c47d80e5119903de05c80c500821d543c7821d013224fc2ec896b003a063c02a80f311f606bc0b9816481e7118446689d108ea2e740da40b9882e38b45b5409980821d540098879003a03644cb890f06721e3c10e8049838602044664041803a004c43c8041009224fc00389210132239406c80b906722daa05cc76918da0cc44b485b9160a06ea04cc01d0082004c43c8049127e001c4908099121e1c9c4b48bc30591026622085208093153c0248075924200940cd4049803a004c43c872512d2012448783390e5a1104716833111ca03ec07e88fa80931c942a7804912d101563a589830eba1b4c36d831b0b3a1722024c049002621e405d88e5009f0e5404c404987f21184020801d119a274423a80bb088e286c472842300de0eac06286f28083004c43c804112d2012447280251242149c10e821908920154487874b0366013a02ac04911ca009449085270892007407d801310f2012447280251242087402089690432007407e81b311f61d2c125890e809f004c43c802512420e1400e88cd01f6243c53f89ff1306364c38685bd0d9a1fa41338df906be2572024c04112d2078402789210a4e087405d8da10bde04245e1890e8083004c43c87550082009400388c680831da400e892118de149c2248ba8803b01541f388e5002621e400e893f01b202e200ec041002621e402a83e711ca0f8447d846107f206743928969003a0e4c057804901e62332024c46107f2067407b884d06b100762308267119a03f42ec821d0092007403a8f5081fb0e4c1d48d93075609240638f0f11720aba03ac10100ea3b7207bc1a504ce003a020c54f1e8a0104062805507ce239405cc3e1082d010602a83e711ca) (ReplayFast.packedGroup 6 0x1cd4378894a80773b9c445403994ba17e474d400992d2004c45980090e5600e44ae40378902121c01b8051126100e62dc845707ea3b443b08b691b0634240f38c450cca123c41887af0c5a07ac023837305a1007606280f51622193a004c01318b222ca003c09b002622cc49f80071242007447d83db0e562574004889701a6171427282db129624c401c8cdd007a042c66040399a0a25aa004c013116624fc0038921003a23ec01d8041119a1cac180895d1d4a1d540a5800912d61e3c3a2844d00ba031464b8039090608ac3ef405d924208743a28731119a052c00988b307b61cac18083b5066e090413681ad036a080431d8633018204c41ea83d312960a2c20982ed11020b2c3b9834d198900261ed844719ba32e415a82b70402325c2938009025a030404f84748083004c459872b080e257201dc013116600ec4148cde8077004c459893f0d36001c466872b12ba192c752803b175a1b3c36a804104da09f400780b11a121ccc34d8831130a1fec148867d11020172020c93f000e248400e88fb07b62334395895d002622cc399869b00762eb436a86cf1d4a192c1e48483028e20c43fd8041052219f402ec2cb05ea0dfa020c93f000e248400e88fb07b60f2424183b50e56257400988b30dd6261401c8ea28077004c459869b127e001c490801d11f60f6c395895d1d4a090412383c9076a1bac01686651bfa00e649f8007124204ec00988b30b56171444b8c97043a0694002402d846e157200ec93f002622cc39b801d0d3600b466f82db090e0882016c0131166008439b82970d36290c038802d15422f7c1df839d0cfe044c08884b10616204c1a680390f3500b600988b300421cdc14b869b00e20d5c0168113022200e41508cde8073001c2538c99012a3312016c29714860f141ce802d1b3608143cd40218e6e0a5c34d8a4300e2008401c82cd11020bd401d84e91d8e0f1468a802c80730a5c521825104861e6c409803917be0efc33f8113096100e61218297148609443cd8357005a0f140888b0d06ee2162016c3571006204c003871d073619fc25887bf0ede072421b4021852e010c17e83fb0b5230341288ec706ee0dbc4c5831f0f49007649f80071242004c459813b003a225c0108041043a00e42d58005008a233401689310e56016e00988b312ba2d8c495402d8b8616cc00988b312d61d1439b84bf005a1cac4ae830113222b7c38e895f00ab10cc4654045863a1f8a01cc041002622cc010896b127e001c490801d112e1cdc1db813b17ca00e4498802d0612252c2c3872b16c6233409a8587043a0edc077889d0aea26d409785ef035e2bf45a086330826089a01cc013116600e449f4041804224fc0208055126101064b587370b721d1448a80450ab61c7c0204045827601144a585b91d461d1400988b30e6e245406b805b021604f46d085ef11e9016e74a81db05c20efa02ac0131166015449f4021927e001c00e88970e6e004c4598769004224c479c804300c6016c4a581130f7e2ce40a480d7037a017474a81db0b6e0b3c1df834b179d01763df85ef000e2484198805d1825016e49f80131166007444b80211262010c0318f39000e248402d821d0662182c03084890b5a134c2d582d680c7032459a4061800e2484198860b00ba004c45980430e6e01840468a1b03f901866088413063e11ec0ed81f880bb0e6c4ec890e80b7004c459893f003a225c010893100ab16e401cc2db19bd008600389210e6e004c45984bf061200b44a58039007a008408880418e5616e47518737002622cc003895d06023a941fa82c7053e2d8c332878703b604fc60840218b723a8c00988b3078a0a2c010828f1a1625747528e9507ea115c4c2827703b500f6198827a807324841db801311661c741cd890f029e11044ef8ea103da1e740bd82b91a1619044ae83010a06264446681a515fa003c13e8ab2805b044c2b88b65073a0e7c259816d10262ce401d879a803b0df449f40138026225c020802d007221e400e8969007a0154490897911f61cdc02d893f01a617144c488e51bfa0f9c0498e0d0372120c588872b059225744b584571195016e01c8879008200b402a892112f223ec009832e80ab00e403b8878807b004c44b801d12d200e443c8de711ca17040f882bf0e561cb44ae893f01a61f9c74d401d807221e4020802d003a24844bc8725127e004c44b80d30e4e105c472403980722394393896900820fac016803d1242018449f841b12d6018c47d805503020f1c46686cd0149015601e892100c224fc20d896b00ba24c402a805a80c7114448640618072075a02ec03911ca02ec01c88e50e4e25a400988970b8a3b2466f405b807223944bd83eb005a1aac17588ad055604e400780f9016d015601c88e507d603ac1da803d124200e447283eb00aa25ac075872b12ba00b4396893f0e4e25a41208271119a2d8c4228a9d12621a4405b88ad0271015601c805511c900f601c88e50e4e25a41f58013112e01fc396893f0b8a00f41648be512d500f601c88e50e5a24fc393896900fe0f1a01cc0250026225c490800b11f6262406f893f0e52004c44b803d12d20094490800b11f636441c983a91312036c60d82bf12ba00e46f9824d1bf220243d8403d804a248400588fb005a010400988970e4a018c49f8c7d060e037c4a589cd0902)) (q (ReplayFast.packedGroup 6 0xa020eec54f0276318a026c179035a06544f9804d0819076e0bc840a81cb17444e380e483b3063c3b341d5923e06ca019c17d0066045a0e9c28f130907460c08474839f0bcc3004125840604920e6c2e303060604341829283970604045415d82ba0722037ca2b00dd07260bb840a8123080c50240658a5e0192028c11d02d500a602885250a3200a400a4009801200b404841c7840602a423e406f81e2102201ec055007a27cc037800f02e218020e1c11703260ccc01e81a0806303ac2c080e70062045a0a0c1410e5a043a0d7cb79035d06fe08e816c837b047416241bb916a01c447e41b582b6056404541b3840605aa0d8c86110ca2a9c43441af89d6383c27940658db216fc03284850a2d06360cb8015050a06320d6c055032906a60ca8047081906960a78a04817b16ac05e41a182e2003a0cfc22902da1a3c08e84b88337113c0bb81de8323190c31f8191011504ae0958116832f06b444b41958362225a0c9c1af112d06461058896831f177c44b41878bba225a0c2c5d3112d060e104889680ab015444b403d807a225a080c101112d060610c889682ff084c44b40e981d2225a019c033112d05f62f0889682f7179444b41798306225a0bbc17b112d05d60cf889682e305fc44b416d8efa25aa0b5c78112d505963c1896a82c7183c4b5415f8e0625aa0aec45512d5056e225896a82b311244b541518ef625aa0a7c45112d5053648a82e88297009419441498e6a08f20a3c73f12c502b61f180ac827f1d143b9413d8e2624ba09cc01309a904de69280a480a70f84029413593b60612099c00b1a4104c61f1820e825f004c545412d802617a2095c0a10a3904a606d8dc6824b0f6c191819307a5048e62883ad15a60c3440f412190de379c46d40699b2237e47408068823b182c4b5409588c21d147048095112d045e0da8896822b0ae436540b592fa02cc1ca899714fe27fc4c18d090b8602d2088c5d7112d043e23081098002062a082c5d5112d040e1c9823b132d00360068137119d039630380e48147028c472409991b624ec765809881ff094c28a40fd91a6108c70083a881f7234c6ff88f281f3121c246848f108d03de32686d10cd1026612e8be7013103d600088e5004a03da04bc097026603d43b78bae81ef23944b481a7127d03d614a8e970df61c54161877681e7009c65640ef8206225a051c0df0145007600e850281db091414789f919b21f42075c5d9112d039e10e889681c71cc41ca828c816f1c340d480b6813b00e404e40dd8ea6214a06bc245072e0ea2066c7690f1d032e1f182e3134a110c022847681930da409c40838076003a00bc027122a032414c85f303fe0d5c174801701061e6c21a885502fa0a6c37e40c9903e2f8c013891510620ba43f4886b0f79030614c85f3112102f612986d7155502ee35082a1052e25ba05bc2af1b52045402c8d8e81630e544c1874b13fe08fc53f40a7849e22f2052c0131165027e2a78000813b072c4664095822e2332049c3f1119902464b888cc811b20b446640898f6e2332043c835119901fe21e88cc80f30c54151407789462332039cbc1119901be5d588cc80db2d24466406794762332031cbf9119901860bc88cc80bb0c5454a405b9772233202bca411199015603788cc80a301b4466404d866a2332023c32d119901161c188cc80830c54377403d80e6233201dc303119900e61c388cc806f0c541c74035867e2332019c079119900b637388cc803b1ba4466401586862332004c27f1199001e1c588cc800324fc0038727000225a443c8009124221dc4b5872b002622cc4ae8301080e233400a88fb0e6e05d4487802d003a00d444b81a5046200cc00786cd04fa01cc01b8d78806b157c07380cd00a100ce10b81a50462011400785d30bba1eb2016c5ab0b8a225c10b8044802b004c459895d080e0c041ef8a0b002a007401d804d12961cd45ca8481090e199449889db006a021c48382d30d6212f41458b5709e100561ef88cd0b56171444b80f51a22188c59e84d1117d002643c800112d2004c459872b12ba0c0400488fb0796271c1f488cd10e62fe4626890f021e225c07a8523066e22fc4a881230c7600ca004c8790e5600244b5874512ba1134398801311660c041f4803916c61b3c4668873007a00b4677832b04b22e2c06e80150e3a192c2ac889705a2257c1b6841302ed00b600988b3053e00b405880c5117e0ed201ec6cf10f2004c459848f090e196c49881cf007a1e8c4c287d3073a0a3c3908543023900f64ed88cd10e6271c1f485b30a8a0e8c39080c507360ed4154816b121e22fc02b8121087a022a01cc01311661d143988ca717ca17142d988970a4609043378bad0cd221145f3848f0c9a257c2ab80548013004c459830112ba271c1f483310012024404488fb119a1cdc02d8b6304a620a44988ca70cde00f44ed8481091e252c0ca80350a6e286c16c8e308013271c667400192d20024490872b12ba21e41f4801311660c0401c84871262123c2dc83f508ae00ec5b188cd10e601045728c510ab6252c40f87110a8e262c0008f2a808321e42dc83e912ba004c459830100762d8c46688730072121c498848f018a15541da88bf01620104000894b008e23ec5e180519a1208d2000c01311660004378858b024a0bbc47d40478c06202c4b540418e66) (ReplayFast.packedGroup 6 0x3a036c00700de243a02ac0a1000e028c341403b820200ca014c03700f6006c006895d014a00a44728257007617045ad403b90f2095c53f890f035600ea014c0a512ba00dc15f807b00361184074886516ea0fcc103820314fe21a4199828900de01b40b8800700aa06040078061005221bc0fa811681d323944ae80a500360f8c072c2571d89007e12b86a10986007a070c1ab019211d2036c40b081205e403640c9830201ba05ec061034e27fc059409b8142008c0f64037813600da049c2290d1100de76f8036803b095c00e4037806e23944ae80a5001a095c00e893e806f25a401b80a5127e257400d8c6d11ca012c43c4037803600dc011895d014a1a8415f8c6d00f6003449f812d11ca07e406280e1019e047c5c58559091a02f43b2811102f6140c049820e817b09ac3b385970d9a0ffc3344037803631b403d80cb006e2572049c07b003606ac0ad81b50d0601540c64037927e00dc472407b844e01ea048c183039501ee472807b0126257203dc07b12ba0974048800c80f7006c636895d0e4a01ec05280ab90f2012c49f40a3836a060c23c40a188ee11fc0c081b4813306ac1f08e51051205dc0e789e303a1024e052822112d1024600e8f4480f7006c636895d0046082c1bd899e80d32ccc0ab405d8eae02aa00dc0130035012e06c81f8803707cc00d4037827223ea012c14f03b5007606f8944803701ec052896900361cb4084401b92420424006895d006e012c006895d004a101c00d801d11aa360c6fc8e811b2631c420c89bc803717040fb8c9b1b22115c2358d831d020dcc4de81c11806066400d8068803b28740a7801d00ce102c019804182f2140a01bc3ef008200dc025c02510c901060c888d31b5623aa01bc0410d420f2c00e8036808317040ff8c9b08ae08046c18d9103ca107201bca1d0d420f2c199815d00de01540cb8171009620ea00ec17f00dd0036009800d017a020c01b8727003900de05481131409007604180a9035606d4112800d08fe080c041800712ba03f46f988e4801b004c041803707c60f6c05e8083015221e4392820303aa024402881b302c6007400680410ece1b344ae80a30131010604180a9017a080c020820f0bb5010604180a9017a06cc318862f0406014435884bd035e04dc65b400d831e039c0ec847b0d8a19cc020800d0a52017408b819508122bca00ec083015202f4101809103aa06cc07280930d761d9c0af801c806f02f401b80c8812702a40b1863502d100de47d8083012602a4502808307d2024c05e89c701ca02a44ae872508f60d7401b80a1041e176c10a8767127e1b344988df31256227a072c0830152009a049c0bd0126032639383f2812702f404180a90e4a11bc0d5895d07d2024c06480e901ca16240df895b01fa028410c40e98126020c1f481ab01fa020c0da80a9019204d425c80bd0d66024c1f4872508de06ac209895d01421a1c37a822901d203cc48740e9831e0764238883300810326049808307d202f40548725036a06ac209895d0bde04740a880c9031e049407e40c98e4a257410a816f0142228447880ff11dd028649f8139196d024e04183e9027602f4054872508da11bc0ac81b50356104c4ae80e9121e03ec09a86b302d605b42c481bf0192191c05087650aea024c25d8685033d05b6392816d0dea03ca0b5c1c711e2234c08d88ee81e712e4079893f07360f043e4828b113e01c434640fb8e4a104c2f7811d123e05440b588f1144a377407d416b8e4a049649f890f073603cc09283c11aaa1f2414584ad113e2a843474125921e0e6c455899911b903a60c780e8817f01540d680bf022d044e23c847704222a0a05ec969014a04940f88083022602f405481b2817b07c4092811312ba020c05e85ef023a094c35086d712961cd45f383a91322239438d83db1961044e041895d015202f40b5895d0bde04745d386a111f6252c089856f0e36264205ec0a90826080c0da822d04a61a8436b8be711f637dc58088e5129600042c080bd0c7d08b6101811d0826094c35086d717ce02e605c88fa824b029404180a9045a04940d9422f825a2e1a092c083015208b409288e512ba020c0f8822d0152080c0b18683042e095c45e422d92ba23ec5cc822b91ca089e39680008447000447241f190f2020c0f8820d11f5088612986a10dae35ea10fc1271cf1071e05488a110c20f8c4e381c6842f039c23d41f1814a07c44ae82171be6075a10bc001042d0876281820f845228120f8c083041e21e405489c707d207c210cc2290a05085e0c8895c842b14ec3a042138002083e4ae80a503232e6447240e980aa045c0d680e902c218dc0c8420d8152271c105c3e3040611e20e3c1c704131a0c0b181b2839b0f8c0e6406f82ba01ba103c2011aee09341308d911bf226140948562840b364409441e583ca107c23342018b8e0aca0ffc87f11a507f665b88e683f3095c350861b0d9a3aa2064cc8b023a06fc32180c902d501be037808a83e71c9c0c5411b84ae1a842438db8810701d42a7810880cf053c02d404780aa045c0cb817902e2179c0338029010500ee01184750d0605dc206803b008e046c0cb41f188fe07b623c815b0d0507ae062819283cf00e41f08474835305dc0d441df88da0182013c16b08f6058c34140199226034401380190b7630fc5838b11122a))) (q (q (ReplayFast.packedGroup 6 0x1d1405a80a48083069c030800713e6010206dc083044e0074059c8fb12d223941c980d30b7225f44ff87ed009b11840d3890f0166018400f804d0095034e007893e819f120401240678b56069c4ff8904809b05e40268181030627cc03340cb810202bc43740c19c12250443d88b515c624ca05dc0a5154e243a043ca1d010d024e0cf80750125009e05481ab004d02e60668e09039902b605688fa816f02a40048054815f364c05b40ad96e20292055c37b1341028647d8103121d002647d81ef10f1000e0048002813b0bc4001408f813a000a046c26f0005022e12f8002801b00344a4407f927a000a03dc6a9000501de336800280eb1a9c00140739e3a000a035caa3000501764538002809701cc001403b801a15fa01bc077000500d64f080028067003440d4031801a124a016c02d000500963388002803b1c8c001401b892e000a00bc6ad0005003e3948002801b1964001c14100d62484006800312ba006c0eb808d10960292006c8fb00fe075a001c003003a00c4006800f002e052c43740178e4a000c0068fa90061003e00e893f0e4a00740478031001a3824001c003003a01d2001c01d127e1c944b4806b001a1d1400780310e62257400183b708c2029435081d704ae37ec53f80250eb2115c48a8787002e1b5406089bd19960d244b7402592ba1a8412b8d7b006216f42d7800d0e8a00744ae86cf00ba207c32b8156800701ac4b480030149005e4ae800d0062038c3a2801b17ca115c36a8016800723ec0068731001e257401886a10006009414b84cf017625bc52181a30dee028412385af0b7a2612012c00f006e006c019802501de0b5419988d480670034398895d006207a4350801b085617ac4f68a5b0c0a2ac414c828f021a131c2a886cf0c9a1e7c12c8668804b243c00d80250b560282012c461004a067400f4025807a045a00fc18303021a0c4f9808b01e2009401a400f80f6007c00e8033001e21ba019c01b015a007e01d895d0096007439288f10066236c00f80a4809721e4052803b00d6257402588fd0e5a007c473404b8076012c47d802b0e5a02ac46a404b92ba007c47d403b803a3d1401d80af0172003e43d801b001e031407781f5132e2192007c00d00362574396886501c621a421d805b001e060402540b9803602b601880ad001902be01d801b003a00c4006886f015b03340e6403b807601ee392806a806700743aa87ee801f003c019403b814a21e44ae801d0076250447e872d1732239a01dc8fb00d601ec50e8031001a1d140118731015602842d585bd03261cb40b988d519ca17ac360803a81572874011801b014216ac0e140a196a6003203dcb9912b901ae49f801d8a9e04242a780a5003a02842a780a500d6027c055800d0ea21cc44ae80310a9e0294350810f044604b417c839500f60eb408f8b8b02aa156406e80f88157006c43c808d121d028e2a78222803b007411140a1814223ea035c06b044502862a7821280ff25745cc80a4803b257400e803080f70e6406783ac80d3039c0208216809701fc0e7404183521a0a018c031127e01a402080e7014a0034018810f0036012c3aa874501ea088c037c0b500c101b607a8004809725a4025804101ce006c052895d18fa1c9c65b818f02ce04b403686cd144a211449889db0c862c2c2d381ea80972574052887912d231f40258cb680d7257412b8a96808300c449f804100de01ac4ae887901a6029403d81fd04ae2c1a03dc06b10f202944ae86a101a601a42d581fd1d521b34057406b80620004035806f92fa2392036c0cb11f501ae05281fd12ba01a44e3801b01be212c585806311f501a6018810880830004018c0830036010401889c701d628740e1872d045e075a020c041003600c439689c7014a2574031884b11c9010676f80a512ba1cb40c881fe80631cb447280a512ba1a842a78257006212fc0ab403192ba029476f887f04ae29fc0188879121e039c00d80eb014a10ec02d893100d20314019c0330082064a018c95d014a3b7c15f887f01d6095c53f801b0166039c1d283f311f60dec23a8b0b0826031443c8031017101a64ae8257075a257435082570e3a006c23481a3158e122c1a48be30ff9019e04580f10819006e113801a80cb00ac488403b88562ac42f58299103900a623f8477030227ca00dc8e50052006c4ae814510f100a64ae8de500520504490895d12d2029401d80651262046c7a2406598fa02b201dc0a5006f03944ae402991ca006c4ae825d001a1cc409780a500d201944d08c1b01ae1c641d880f701b604a43cd85f30b62053200dc8e512ba37944ae8141014a006c490802912d231f40ec80ab154e0672014c141014a006c490896918fa07647a286cd18fa257412e8845126202b4072401b92ba1a8412e8adf005225a443c8f4501b201ac00d402992ba2a9c350814104ba020c0118969121e00a447d83e30876396c6868474805304ec4ae86a1001a1cc456f825d000627e47a2894b018a119417c80cf1716047c49881550ab2162c24681d310c5006e06c8122801f04140be8502801b089c4728029001e00dc6f3800c801f257403d801b001e029412b8a7f121e01b4070400f8052257403d800f003500960ba840c801f04ec05282bf04ae0fcc53f8a97001e0324487400f921e24fc1998289004a019c0b885030076) (ReplayFast.packedGroup 6 0x400380a50d361d14399800514ea1d746c88513006600ec00681490d7204fc3b8886d05860aec2ff856b03c61e92002c8e5014a000c00780e70009001e47280070102034a003c015001223943aa80a50006000425d80191296004c073800b008a001c3418ced0c1a02140cd806c802721e401080d1036e0212005c46101ce0184069400991ca029400488fb001e006a001c01d0006004c059800b07c6239400f8969165e005c487401f802a080c1f1800b12d2007c14180ba803f00540528023000200bc1f1846100c6021c23a890f127e019c3a580b48027004c4728969015e21e2009c00101a6004c01488e5003e25f40128ac910f500a6472803512d100964998de710d9007e45a8de710c1000e00e845d003a000a00cc0011261000e00a80290002004c0078941124e22a400183e30d3a24dc3cb80190171000e009800f1282236c70480290196009421d892500b6140c016801f000500a600e80291c12003c4a04029802a00a409d80130e72000423088af11ca003c4a0892711e222a45d7829700e2025c3b7843308621bdc2d785bd00fa39244de4029802600a4000802b1c1224cc43d8ac9116900ae00a88e7113e234c46c886500e20a946b686fb1fd100a600a8001115e2394014893311fa21ec0dd88b501da24a437d8baf1ce60a5c586876f110e16a2014c3f311ca23ec0158029008a02440668089014100a6081890f019a00a2015c0af006d000600e89690002003c49f897d04450086682893e802f005410182828003089c4b4801700020084015808111c900ae49f89db143a03ac0394021802a005c00080a50d36276c0738461001e00841f1893f11ca01841b686830262049c202402191f6005c000800f014a276c00d80a90136034c05480e708c2239407a809303be01a200dc01501862394026893e8003005c00d80010b1a03ac0778072803725a400b80a5003623941278879152e24fc2c680eb1b9a01ca00dc0e7001e2394002c0d308c2069c0208004802f089c069801712d216e40528b5911c9005e00b8021003625a2010c01700460f8c0e680cd040611d410f86828037034c2dc808f0046118400d80bd0055006e01180d308c20104472401991b62a9c482401781a6027c4b480d3002e006c06980191786235200bc0210032034c4b48017097e16e405187cb13fe21a445180d910d637f474d81b904aa091469f8030802f005c01c809d07c20b9c1a382ad16ee02440f34021802a006406984610026008447e8065116900862dc802b13fe23ac434803f1145006600c80d30042011c4b4854f0086088a023c09907c2394404880cd061d008600c80d3002a004c023804310f623f401088b4808716e40214047802a234c4328021113d0066069896911ca025400c403f802a1ccc34d892901da0a5c0388baf1ce6290c02f81c5161a1e6c4c5803f03f6200c16788f70dee10da021cb5916a21d843ae8861018e035402c403d802a0a2470d890880570054469889f0056235201bcb7110c1000e21d8057051207240e781710d06011c0018106802b00741138083002a25a4472800f12fa24fa00dc5b916b2029200ac01500aa23944b4800f0036020449f401b801e24fc011846100c2001c45d4015810625a400a88e501a61f8443c401580aa0054101800f11ca00dc054820f01b600f400d893e807b039c0548055004e02fc0d9403791ca003c06588e501a600d62dc89ff0099006e052842f10f1006623080c90081005600a89691a0a034a00ac083003201540738035002a23944b4800f00360124021401b8e8a1cc40078b530b56001401b88a8802b003c21d8979124a24fc472801501ce003c087801a806b0064073805500a600d401e88e5001e25a4021c10f034e001443089bb114500f6007894111523bec002403581a625a4073800f021e239400dc0810081006600780550106006400d80c1056201ec03b813307c212e4729807f0069006e22e801b0e62003c0418055128200943a2803787c2022a00dc01b0106006402a843b12f2034c68088e7002b21ec49988b501b21a940218aad02160f6414581a3059e0904127836d009600f400a401b88ba006a01ac0351c15006e02a8083124a165c007894111b6241443780b1009e0ac41f0809d0072017200cc083001e01540298019001e01540418053019e006c0128d0101b900964a08d930161006e041805300ea10ec0128d0111ce21ec45a80d90036093c1d6871902a62534160803700d5006e03a801a806f01e4411402580ea003c4a088db0196006e02d8503003600b401b8025011a068420540cf80aa020c029800f019e006606f8e090b76239c43d88b510d6095400c40df82422502067c597001e015402989250162033c06ec87b03ba22d2067c00f0b2e01540298925016203743a285b900ea2fac366822b10d6036412080cf1d3503765e188688163250446d88a9120a0e5405883aa80ab0074113822b00aa003c41e893e80ab020c11580dd002602b402a40db830a061c281409381ce02a405f864280ab036c07380a9004e01541f9809301be02fc321847102c204aa05fc0e70152058c05f8683036a085a049c185030e012c2818229022a024a06fc9db015208543218741036a247c29c821c81bb003c08480dd015a239206ec0db11ca25a423080e7001e24fc0308461034e)) (q (ReplayFast.packedGroup 3 0x2c472800912fa0034498887901a2062456381e1004d003600a82bf0976029c4d0886d036221bc38e81a5037a1bd40a3887080132394002800b0406000c05282bf0152003405d80510011003610180a90412085a005c003000a029415f83f311ca02ac05b4009840600f2002c007000a029400189c702760afc000800911ca093c53a86d30db60ea41d88b53072e0e6406285ab015a020410287c507c624fc008821b1ad2045a004c7450eaa271c23088e5001e24fc07a806e800b0014003c01d12d1001600a8001000e02943a2873300062394002824f0f660ec436986db0eba035c040820502321722002c01511ca) (q (ReplayFast.packedGroup 1 0x24c405288fb002a0a5c03886f50012252c08e85890ae9002600a86990e6612bc0a1813d07820dc4209871b04d20592003c0070002000c00280a9014a) (ReplayFast.packedGroup 0 0x2270316089c0018005000e08340018007000a005405480010976)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449839 : (runProg 6 (evenMask 217) (s2449839,get4 s2449839 0) p2449839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h60 h64 h94 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2449839 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3551,(R u1 Z5 1),(R u1 Z5 1)⟩,Z779,(R (R Z1472 u30 30) u157 157),(R Z2404 u39 39)⟩,⟨⟨(R u7 Z314 7),Z3961,(R u7 Z314 7),(R u7 Z314 7)⟩,Z910,Z1712,(R Z2619 u179 179)⟩,⟨⟨Z484,Z4050,Z484,Z484⟩,Z1053,(R u101 Z1901 101),Z2843⟩,⟨Z632,Z1209,Z2250,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3666,(R u1 Z44 1),(R u1 Z44 1)⟩,Z802,Z1560,Z2439⟩,⟨⟨(R u71 Z364 71),Z3982,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z940 u3 3),Z1756,(R u60 Z2662 60)⟩,⟨⟨Z520,(R (R Z4075 u56 56) u120 120),Z520,Z520⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z682,(R u57 Z1253 57),(R Z2299 u173 173),Z3323⟩⟩,⟨⟨⟨Z160,Z3756,Z160,Z160⟩,Z864,Z1583,Z2483⟩,⟨⟨(R u65 Z424 65),Z4005,(R u65 Z424 65),(R u65 Z424 65)⟩,Z971,Z1819,(R u37 Z2716 37)⟩,⟨⟨Z551,Z4138,Z551,Z551⟩,(R Z1127 u94 94),(R (R Z2061 u103 103) u120 120),(R u57 Z3014 57)⟩,⟨(R u7 Z719 7),(R (R Z1363 u28 28) u155 155),Z2345,Z3388⟩⟩,⟨⟨⟨Z247,Z3940,Z247,Z247⟩,Z884,Z1606,Z2554⟩,⟨⟨Z460,Z4028,Z460,Z460⟩,Z1008,Z1854,Z2786⟩,⟨⟨Z588,Z4157,Z588,Z588⟩,(R u71 Z1169 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z758,Z1425,Z2373,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,Z787,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2411⟩,⟨⟨(R u71 Z330 71),Z3965,(R u71 Z330 71),(R u71 Z330 71)⟩,Z916,Z1727,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z491,Z4058,Z491,Z491⟩,Z1060,(R u37 Z1907 37),(R (R Z2855 u103 103) u120 120)⟩,⟨Z644,Z1220,Z2256,Z3294⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,(R u65 Z64 65),(R u65 Z64 65)⟩,Z809,Z1565,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z368 71),Z3990,(R u71 Z368 71),(R u71 Z368 71)⟩,Z945,(R Z1761 u97 97),Z2677⟩,⟨⟨Z526,Z4106,Z526,Z526⟩,(R (R Z1102 u30 30) u150 150),(R u101 Z1941 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨Z691,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z2325 u105 105) u125 125),Z3328⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3810,(R Z164 u3 3),(R Z164 u3 3)⟩,Z869,Z1588,Z2487⟩,⟨⟨Z444,Z4011,Z444,Z444⟩,(R (R Z991 u28 28) u148 148),Z1834,(R u101 Z2742 101)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4142,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u7 Z1135 7),(R u57 Z2076 57),(R u57 Z3111 57)⟩,⟨(R u7 Z725 7),Z1372,Z2351,Z3415⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3944,(R Z270 u5 5),(R Z270 u5 5)⟩,Z892,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z467,Z4033,Z467,Z467⟩,Z1019,Z1863,Z2799⟩,⟨⟨Z594,(R (R Z4163 u56 56) u120 120),Z594,Z594⟩,(R u71 Z1175 71),Z2185,Z3211⟩,⟨Z765,Z1432,Z2378,Z3495⟩⟩⟩,⟨⟨⟨⟨Z35,Z3641,Z35,Z35⟩,Z794,(R (R Z1499 u89 89) u125 125),Z2420⟩,⟨⟨(R u7 Z340 7),Z3973,(R u7 Z340 7),(R u7 Z340 7)⟩,Z921,(R Z1734 u33 33),Z2647⟩,⟨⟨Z499,Z4063,Z499,Z499⟩,(R Z1074 u69 69),(R u37 Z1911 37),(R u57 Z2921 57)⟩,⟨Z656,(R Z1233 u120 120),Z2264,(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3703,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z821 1),Z1571,Z2463⟩,⟨⟨Z387,Z3994,Z387,Z387⟩,Z952,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨Z535,(R (R Z4110 u56 56) u120 120),Z535,Z535⟩,Z1108,Z2026,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z702 u94 94),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2333,Z3359⟩⟩,⟨⟨⟨Z182,Z3821,Z182,Z182⟩,Z876,Z1592,(R u57 Z2499 57)⟩,⟨⟨Z452,Z4016,Z452,Z452⟩,(R (R Z996 u28 28) u148 148),(R (R Z1843 u44 44) u164 164),Z2760⟩,⟨⟨Z576,Z4147,Z576,Z576⟩,(R u7 Z1145 7),Z2122,(R u57 Z3118 57)⟩,⟨(R u71 Z739 71),(R (R Z1389 u89 89) u123 123),Z2358,Z3425⟩⟩,⟨⟨⟨Z288,Z3952,Z288,Z288⟩,Z901,Z1639,(R Z2590 u113 113)⟩,⟨⟨Z473,Z4041,Z473,Z473⟩,Z1023,Z1868,(R Z2803 u120 120)⟩,⟨Z598,Z1184,(R (R Z2194 u44 44) u171 171),(R (R Z3232 u64 64) u191 191)⟩,⟨Z771,(R Z1443 u124 124),Z2383,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,Z798,Z1556,(R Z2432 u103 103)⟩,⟨⟨(R u7 Z344 7),Z3978,(R u7 Z344 7),(R u7 Z344 7)⟩,Z928,Z1751,(R u60 Z2655 60)⟩,⟨⟨Z512,Z4071,Z512,Z512⟩,Z1080,(R u101 Z1933 101),(R u57 Z2925 57)⟩,⟨(R (R Z676 u30 30) u142 142),(R u57 Z1245 57),(R u37 Z2278 37),Z3318⟩⟩,⟨⟨⟨Z141,Z3749,Z141,Z141⟩,(R u65 Z840 65),Z1579,Z2468⟩,⟨⟨(R u1 Z398 1),Z3999,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z964 u67 67),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u37 Z2706 37)⟩,⟨⟨(R Z545 u67 67),Z4133,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1121,Z2048,(R u57 Z3010 57)⟩,⟨(R u7 Z710 7),Z1353,Z2341,Z3382⟩⟩,⟨⟨⟨Z186,Z3854,Z186,Z186⟩,Z880,Z1598,Z2541⟩,⟨⟨Z456,Z4022,Z456,Z456⟩,Z1001,Z1850,Z2772⟩,⟨⟨Z581,Z4152,Z581,Z581⟩,(R u71 Z1161 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z748 71),(R (R Z1393 u89 89) u123 123),Z2368,Z3445⟩⟩,⟨⟨⟨Z293,(R (R Z3956 u56 56) u120 120),Z293,Z293⟩,Z905,(R Z1655 u94 94),Z2613⟩,⟨⟨Z480,Z4045,Z480,Z480⟩,(R Z1047 u5 5),(R u37 Z1885 37),Z2821⟩,⟨Z626,Z1196,(R (R Z2219 u105 105) u123 123),(R (R Z3236 u64 64) u191 191)⟩,⟨Z775,Z1447,Z2389,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3608,(R u1 Z6 1),(R u1 Z6 1)⟩,Z780,(R Z1473 u157 157),(R Z2406 u39 39)⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3962,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z912,Z1723,Z2626⟩,⟨⟨Z485,Z4053,Z485,Z485⟩,Z1054,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2847⟩,⟨Z635,Z1210,Z2251,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3668,(R u1 Z45 1),(R u1 Z45 1)⟩,Z803,Z1562,Z2444⟩,⟨⟨(R u71 Z365 71),Z3983,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z942 u3 3),Z1757,Z2663⟩,⟨⟨Z522,Z4077,Z522,Z522⟩,(R (R Z1098 u30 30) u150 150),(R u101 Z1938 101),(R u122 (R u121 Z2977 121) 122)⟩,⟨Z683,(R u57 Z1254 57),(R u101 Z2304 101),Z3324⟩⟩,⟨⟨⟨Z161,Z3757,Z161,Z161⟩,Z865,Z1584,Z2484⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4008,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z976,Z1822,(R u37 Z2719 37)⟩,⟨⟨Z557,Z4139,Z557,Z557⟩,(R Z1128 u94 94),(R u57 Z2067 57),(R u57 Z3015 57)⟩,⟨(R u7 Z720 7),(R (R Z1364 u28 28) u155 155),Z2346,Z3390⟩⟩,⟨⟨⟨Z264,Z3941,Z264,Z264⟩,Z887,Z1614,Z2557⟩,⟨⟨Z461,Z4029,Z461,Z461⟩,Z1009,Z1857,Z2788⟩,⟨⟨Z591,(R (R Z4158 u56 56) u120 120),Z591,Z591⟩,(R u71 Z1171 71),(R u122 Z2155 122),(R u122 Z3195 122)⟩,⟨Z759,Z1426,Z2374,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,Z788,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2414⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3968,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z917,Z1728,(R Z2643 u113 113)⟩,⟨⟨Z493,Z4059,Z493,Z493⟩,Z1064,(R u37 Z1908 37),(R (R Z2857 u103 103) u120 120)⟩,⟨(R Z647 u69 69),Z1222,Z2258,Z3300⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,(R u65 Z65 65),(R u65 Z65 65)⟩,Z811,Z1566,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z369 71),Z3991,(R u71 Z369 71),(R u71 Z369 71)⟩,Z947,(R Z1763 u97 97),Z2683⟩,⟨⟨Z529,Z4107,Z529,Z529⟩,Z1103,Z1957,(R u122 (R u121 Z2981 121) 122)⟩,⟨Z696,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2329,Z3351⟩⟩,⟨⟨⟨Z178,Z3813,Z178,Z178⟩,Z871,Z1589,(R u57 Z2490 57)⟩,⟨⟨Z446,Z4012,Z446,Z446⟩,(R (R Z992 u28 28) u148 148),(R (R Z1839 u44 44) u164 164),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z4143 u56 56) u120 120),(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u7 Z1137 7),(R u57 Z2080 57),(R u57 Z3112 57)⟩,⟨(R Z728 u143 143),Z1373,Z2353,Z3417⟩⟩,⟨⟨⟨Z284,Z3945,Z284,Z284⟩,Z894,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z469,Z4034,Z469,Z469⟩,Z1020,Z1865,(R Z2800 u120 120)⟩,⟨⟨Z595,(R (R Z4164 u56 56) u120 120),Z595,Z595⟩,Z1177,Z2188,Z3225⟩,⟨Z768,Z1434,Z2380,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3644,(R u1 Z36 1),(R u1 Z36 1)⟩,Z795,Z1553,Z2421⟩,⟨⟨(R u7 Z341 7),Z3974,(R u7 Z341 7),(R u7 Z341 7)⟩,Z922,(R Z1735 u33 33),(R u60 Z2649 60)⟩,⟨⟨Z503,Z4064,Z503,Z503⟩,(R Z1075 u69 69),(R u37 Z1913 37),(R u57 Z2922 57)⟩,⟨Z663,(R u57 Z1239 57),Z2267,(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3743,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z823 1),Z1572,Z2464⟩,⟨⟨(R u1 Z389 1),(R (R Z3995 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,Z954,(R (R (R Z1788 u3 3) u33 33) u39 39),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z538,Z4112,Z538,Z538⟩,Z1109,Z2029,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R Z703 u94 94),(R u122 Z1334 122),Z2335,Z3372⟩⟩,⟨⟨⟨Z183,Z3823,Z183,Z183⟩,Z877,Z1594,(R u57 Z2503 57)⟩,⟨⟨Z453,Z4017,Z453,Z453⟩,Z997,(R (R Z1844 u44 44) u164 164),Z2762⟩,⟨⟨Z577,Z4148,Z577,Z577⟩,(R u7 Z1146 7),Z2124,(R u57 Z3123 57)⟩,⟨(R u71 Z742 71),(R (R Z1390 u89 89) u123 123),Z2359,Z3427⟩⟩,⟨⟨⟨Z290,Z3953,Z290,Z290⟩,Z902,Z1641,Z2594⟩,⟨⟨Z477,Z4042,Z477,Z477⟩,Z1028,Z1869,(R Z2805 u120 120)⟩,⟨Z599,Z1187,(R (R Z2195 u44 44) u171 171),(R (R Z3233 u64 64) u191 191)⟩,⟨Z772,(R Z1444 u124 124),Z2385,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3661,(R u1 Z40 1),(R u1 Z40 1)⟩,Z799,Z1557,(R Z2434 u103 103)⟩,⟨⟨(R u71 Z361 71),Z3979,(R u71 Z361 71),(R u71 Z361 71)⟩,Z932,Z1752,(R u60 Z2656 60)⟩,⟨⟨(R Z514 u3 3),Z4072,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1083,(R u101 Z1934 101),(R u57 Z2926 57)⟩,⟨(R (R Z677 u30 30) u142 142),(R u57 Z1248 57),(R u37 Z2281 37),Z3319⟩⟩,⟨⟨⟨Z155,Z3750,Z155,Z155⟩,(R u65 Z843 65),Z1580,Z2473⟩,⟨⟨(R u1 Z401 1),Z4000,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z966 u67 67),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u37 Z2710 37)⟩,⟨⟨Z546,Z4134,Z546,Z546⟩,(R Z1123 u94 94),Z2055,(R u57 Z3011 57)⟩,⟨(R u7 Z713 7),Z1355,Z2342,Z3384⟩⟩,⟨⟨⟨Z187,Z3866,Z187,Z187⟩,Z881,Z1603,Z2547⟩,⟨⟨Z457,Z4025,Z457,Z457⟩,Z1002,Z1851,Z2773⟩,⟨⟨Z582,Z4153,Z582,Z582⟩,(R u71 Z1163 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z749 71),Z1421,Z2369,Z3446⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3958,(R Z296 u69 69),(R Z296 u69 69)⟩,Z906,(R Z1656 u94 94),(R Z2615 u179 179)⟩,⟨⟨Z481,(R (R Z4046 u56 56) u120 120),Z481,Z481⟩,(R Z1049 u5 5),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2824⟩,⟨Z628,Z1199,(R (R Z2220 u105 105) u123 123),Z3257⟩,⟨Z776,(R (R Z1469 u30 30) u157 157),Z2392,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3609,(R u1 Z15 1),(R u1 Z15 1)⟩,Z782,Z1487,(R Z2408 u39 39)⟩,⟨⟨(R u71 Z320 71),Z3963,(R u71 Z320 71),(R u71 Z320 71)⟩,Z914,Z1724,Z2639⟩,⟨⟨Z488,Z4056,Z488,Z488⟩,Z1056,Z1905,Z2850⟩,⟨Z637,Z1213,Z2253,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3670,(R u65 Z62 65),(R u65 Z62 65)⟩,Z804,Z1563,Z2450⟩,⟨⟨(R u71 Z366 71),Z3984,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z943 u3 3),Z1758,(R u60 Z2667 60)⟩,⟨⟨Z523,Z4078,Z523,Z523⟩,(R (R Z1100 u30 30) u150 150),(R u101 Z1939 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨Z685,Z1288,(R u101 Z2311 101),Z3325⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3767,(R Z162 u3 3),(R Z162 u3 3)⟩,Z866,Z1585,Z2485⟩,⟨⟨Z440,Z4009,Z440,Z440⟩,Z982,Z1825,(R u101 Z2729 101)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4140,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1129,(R u57 Z2070 57),(R u57 Z3106 57)⟩,⟨(R u7 Z722 7),(R (R Z1365 u28 28) u155 155),Z2348,Z3412⟩⟩,⟨⟨⟨Z267,Z3942,Z267,Z267⟩,Z889,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2560⟩,⟨⟨Z462,(R (R Z4030 u56 56) u120 120),Z462,Z462⟩,Z1017,Z1858,Z2797⟩,⟨⟨Z592,Z4160,Z592,Z592⟩,(R u71 Z1172 71),(R Z2165 u105 105),(R u122 Z3201 122)⟩,⟨Z761,Z1428,Z2375,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,Z790,(R (R Z1497 u94 94) u125 125),Z2415⟩,⟨⟨Z334,Z3971,Z334,Z334⟩,Z918,Z1729,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z496,Z4060,Z496,Z496⟩,Z1067,(R u37 Z1909 37),(R u57 Z2919 57)⟩,⟨(R Z651 u69 69),Z1225,Z2260,Z3306⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u1 Z814 1),Z1568,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z370 71),Z3992,(R u71 Z370 71),(R u71 Z370 71)⟩,Z948,Z1765,Z2689⟩,⟨⟨Z531,Z4108,Z531,Z531⟩,Z1105,Z2011,(R u122 (R u121 Z2982 121) 122)⟩,⟨(R Z699 u94 94),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2330,Z3352⟩⟩,⟨⟨⟨Z179,Z3816,Z179,Z179⟩,Z873,Z1590,(R u57 Z2493 57)⟩,⟨⟨Z447,(R (R Z4013 u56 56) u120 120),Z447,Z447⟩,(R (R Z994 u28 28) u148 148),(R (R Z1840 u44 44) u164 164),Z2753⟩,⟨⟨Z573,Z4145,Z573,Z573⟩,(R u7 Z1139 7),(R Z2086 u33 33),(R u57 Z3116 57)⟩,⟨(R u71 Z733 71),Z1384,Z2354,Z3420⟩⟩,⟨⟨⟨Z285,Z3948,Z285,Z285⟩,Z895,Z1637,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z470,Z4035,Z470,Z470⟩,Z1021,Z1866,(R Z2801 u120 120)⟩,⟨⟨Z596,Z4167,Z596,Z596⟩,Z1182,(R (R Z2191 u44 44) u171 171),Z3226⟩,⟨Z769,Z1437,Z2381,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3645,(R u1 Z37 1),(R u1 Z37 1)⟩,Z796,Z1554,Z2424⟩,⟨⟨(R u7 Z342 7),Z3975,(R u7 Z342 7),(R u7 Z342 7)⟩,Z924,(R Z1737 u33 33),Z2650⟩,⟨⟨Z505,Z4067,Z505,Z505⟩,Z1076,(R u37 Z1915 37),(R u57 Z2923 57)⟩,⟨(R (R Z673 u30 30) u142 142),(R u57 Z1242 57),(R Z2270 u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3745,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z828 1),Z1574,Z2465⟩,⟨⟨(R u1 Z392 1),Z3997,(R u1 Z392 1),(R u1 Z392 1)⟩,Z958,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2700⟩,⟨⟨(R Z540 u67 67),Z4113,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1112,(R (R Z2034 u39 39) u56 56),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z704 u94 94),(R (R Z1335 u89 89) u94 94),Z2339,Z3373⟩⟩,⟨⟨⟨Z184,Z3824,Z184,Z184⟩,Z878,Z1595,(R u57 Z2506 57)⟩,⟨⟨Z454,Z4018,Z454,Z454⟩,Z998,Z1847,Z2770⟩,⟨⟨Z578,(R (R Z4149 u56 56) u120 120),Z578,Z578⟩,(R u7 Z1148 7),Z2126,Z3158⟩,⟨(R u71 Z745 71),(R (R Z1391 u89 89) u123 123),Z2362,Z3430⟩⟩,⟨⟨⟨Z291,Z3954,Z291,Z291⟩,Z903,(R Z1653 u94 94),Z2600⟩,⟨⟨Z478,Z4043,Z478,Z478⟩,Z1034,Z1870,Z2806⟩,⟨(R Z621 u5 5),Z1193,(R (R Z2217 u105 105) u123 123),(R (R Z3234 u64 64) u191 191)⟩,⟨Z773,(R Z1445 u124 124),Z2386,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3663,(R u1 Z41 1),(R u1 Z41 1)⟩,Z800,Z1558,Z2435⟩,⟨⟨(R u71 Z362 71),Z3980,(R u71 Z362 71),(R u71 Z362 71)⟩,Z935,Z1753,Z2657⟩,⟨⟨(R Z515 u3 3),Z4073,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1088,(R u101 Z1935 101),(R u57 Z2927 57)⟩,⟨Z679,(R u57 Z1250 57),(R u37 Z2285 37),Z3321⟩⟩,⟨⟨⟨Z157,Z3752,Z157,Z157⟩,(R u65 Z849 65),Z1581,Z2476⟩,⟨⟨(R u65 Z415 65),Z4001,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z969 u67 67),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u37 Z2712 37)⟩,⟨⟨Z547,Z4135,Z547,Z547⟩,(R Z1124 u94 94),(R (R Z2058 u103 103) u120 120),(R u57 Z3012 57)⟩,⟨(R u7 Z714 7),Z1358,Z2343,Z3385⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3868,(R Z189 u67 67),(R Z189 u67 67)⟩,Z882,Z1604,Z2548⟩,⟨⟨Z458,Z4026,Z458,Z458⟩,Z1004,Z1852,(R Z2776 u56 56)⟩,⟨⟨Z586,(R (R Z4154 u56 56) u120 120),Z586,Z586⟩,(R u71 Z1165 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z751 71),Z1422,Z2370,Z3449⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3959,(R u7 Z304 7),(R u7 Z304 7)⟩,Z907,Z1657,(R Z2616 u179 179)⟩,⟨⟨Z482,Z4048,Z482,Z482⟩,Z1050,(R u101 Z1891 101),(R (R Z2829 u39 39) u56 56)⟩,⟨Z629,(R Z1205 u56 56),(R Z2221 u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨Z777,(R (R Z1470 u30 30) u157 157),Z2394,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3610,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z785,(R (R Z1494 u89 89) u94 94),Z2409⟩,⟨⟨(R u71 Z321 71),Z3964,(R u71 Z321 71),(R u71 Z321 71)⟩,Z915,Z1726,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z490,Z4057,Z490,Z490⟩,Z1058,(R u37 Z1906 37),(R (R Z2853 u103 103) u120 120)⟩,⟨Z641,Z1219,Z2254,Z3293⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R u65 Z63 65),(R u65 Z63 65)⟩,Z808,Z1564,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z367 71),Z3987,(R u71 Z367 71),(R u71 Z367 71)⟩,Z944,(R Z1759 u97 97),Z2676⟩,⟨⟨Z525,Z4105,Z525,Z525⟩,(R (R Z1101 u30 30) u150 150),(R u101 Z1940 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨Z687,Z1296,(R u101 Z2317 101),Z3327⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3773,(R Z163 u3 3),(R Z163 u3 3)⟩,Z868,Z1586,Z2486⟩,⟨⟨Z443,Z4010,Z443,Z443⟩,Z989,Z1831,(R u101 Z2736 101)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4141,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u7 Z1132 7),(R u57 Z2074 57),(R u57 Z3110 57)⟩,⟨(R u7 Z723 7),(R (R Z1366 u28 28) u155 155),Z2349,Z3413⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3943,(R Z269 u5 5),(R Z269 u5 5)⟩,Z891,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z464,Z4032,Z464,Z464⟩,Z1018,Z1861,Z2798⟩,⟨⟨Z593,Z4161,Z593,Z593⟩,(R u71 Z1174 71),Z2170,(R (R Z3208 u94 94) u125 125)⟩,⟨Z764,Z1431,Z2376,Z3493⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3635,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z791,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2418⟩,⟨⟨(R u7 Z339 7),Z3972,(R u7 Z339 7),(R u7 Z339 7)⟩,Z919,Z1732,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z497,(R (R Z4061 u56 56) u120 120),Z497,Z497⟩,(R Z1072 u69 69),(R u37 Z1910 37),(R u57 Z2920 57)⟩,⟨Z652,(R Z1231 u120 120),Z2262,(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3701,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u1 Z817 1),Z1569,Z2462⟩,⟨⟨Z386,Z3993,Z386,Z386⟩,Z950,Z1773,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z532,Z4109,Z532,Z532⟩,Z1106,Z2022,(R (R u122 Z2998 122) u124 124)⟩,⟨(R Z701 u94 94),(R (R (R Z1313 u30 30) u58 58) u154 154),Z2332,Z3353⟩⟩,⟨⟨⟨Z181,Z3820,Z181,Z181⟩,Z875,Z1591,(R u57 Z2497 57)⟩,⟨⟨Z450,Z4015,Z450,Z450⟩,(R (R Z995 u28 28) u148 148),(R (R Z1842 u44 44) u164 164),Z2758⟩,⟨⟨Z575,Z4146,Z575,Z575⟩,(R u7 Z1143 7),Z2117,(R u57 Z3117 57)⟩,⟨(R u71 Z736 71),(R Z1388 u89 89),Z2356,Z3424⟩⟩,⟨⟨⟨Z287,Z3951,Z287,Z287⟩,Z897,Z1638,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z472,Z4038,Z472,Z472⟩,Z1022,Z1867,(R Z2802 u120 120)⟩,⟨Z597,Z1183,(R (R Z2193 u44 44) u171 171),Z3231⟩,⟨Z770,(R Z1442 u124 124),Z2382,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3647,(R u1 Z38 1),(R u1 Z38 1)⟩,Z797,Z1555,(R Z2430 u103 103)⟩,⟨⟨(R u7 Z343 7),(R (R Z3976 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,Z926,Z1750,Z2651⟩,⟨⟨Z509,Z4070,Z509,Z509⟩,Z1077,(R Z1931 u166 166),(R u57 Z2924 57)⟩,⟨(R (R Z675 u30 30) u142 142),(R u57 Z1244 57),Z2276,Z3317⟩⟩,⟨⟨⟨Z87,Z3746,Z87,Z87⟩,(R Z833 u145 145),Z1577,Z2466⟩,⟨⟨(R u1 Z396 1),Z3998,(R u1 Z396 1),(R u1 Z396 1)⟩,Z961,Z1799,(R u37 Z2703 37)⟩,⟨⟨(R Z541 u67 67),Z4132,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1114,(R (R Z2035 u39 39) u56 56),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u7 Z707 7),Z1341,Z2340,Z3380⟩⟩,⟨⟨⟨Z185,Z3825,Z185,Z185⟩,Z879,Z1597,(R Z2511 u33 33)⟩,⟨⟨Z455,Z4019,Z455,Z455⟩,Z999,Z1848,Z2771⟩,⟨⟨Z579,Z4151,Z579,Z579⟩,(R u7 Z1149 7),Z2135,Z3166⟩,⟨(R u71 Z746 71),(R Z1392 u123 123),Z2365,Z3443⟩⟩,⟨⟨⟨Z292,Z3955,Z292,Z292⟩,Z904,(R Z1654 u94 94),Z2606⟩,⟨⟨Z479,Z4044,Z479,Z479⟩,(R Z1046 u5 5),(R u37 Z1876 37),Z2817⟩,⟨(R Z625 u5 5),Z1194,(R Z2218 u105 105),(R (R Z3235 u64 64) u191 191)⟩,⟨Z774,(R Z1446 u124 124),Z2388,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,Z801,Z1559,Z2437⟩,⟨⟨(R u71 Z363 71),Z3981,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z938 u3 3),Z1754,(R u60 Z2661 60)⟩,⟨⟨(R Z519 u3 3),Z4074,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1089,(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨Z680,(R u57 Z1251 57),(R u37 Z2291 37),Z3322⟩⟩,⟨⟨⟨Z158,Z3754,Z158,Z158⟩,(R (R Z859 u89 89) u113 113),Z1582,Z2482⟩,⟨⟨(R u65 Z418 65),Z4002,(R u65 Z418 65),(R u65 Z418 65)⟩,Z970,Z1818,(R u37 Z2714 37)⟩,⟨⟨Z548,(R (R Z4136 u56 56) u120 120),Z548,Z548⟩,(R Z1126 u94 94),(R (R Z2060 u103 103) u120 120),(R u57 Z3013 57)⟩,⟨(R u7 Z716 7),(R (R Z1362 u28 28) u155 155),Z2344,Z3386⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3939,(R Z190 u67 67),(R Z190 u67 67)⟩,Z883,Z1605,Z2551⟩,⟨⟨Z459,Z4027,Z459,Z459⟩,Z1005,Z1853,(R Z2777 u56 56)⟩,⟨⟨Z587,Z4156,Z587,Z587⟩,(R u71 Z1167 71),(R (R Z2142 u58 58) u170 170),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z754,Z1423,Z2371,Z3469⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3960,(R u7 Z305 7),(R u7 Z305 7)⟩,Z909,(R Z1658 u94 94),(R Z2618 u179 179)⟩,⟨⟨Z483,Z4049,Z483,Z483⟩,Z1051,(R u101 Z1892 101),(R (R Z2830 u39 39) u56 56)⟩,⟨Z631,(R Z1206 u56 56),(R (R Z2222 u105 105) u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨Z778,(R (R Z1471 u30 30) u157 157),Z2401,Z3550⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449839 ok2449839)
