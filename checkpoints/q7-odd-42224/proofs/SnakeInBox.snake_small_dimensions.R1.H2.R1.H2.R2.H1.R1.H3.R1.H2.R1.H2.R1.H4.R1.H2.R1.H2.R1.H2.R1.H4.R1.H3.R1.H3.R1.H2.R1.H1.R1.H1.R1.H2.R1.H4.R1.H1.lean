import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2486796 : Store4 := (node (node (node (node (node (lf 155653) (lf 62125695672361) (lf 69825498701915) (lf 3227907)) (node (lf 1237015) (lf 16979959965) (lf 8781695141208057757862) (lf 3219847)) (node (lf 4228112407) (lf 1044953874766004360) (lf 69826572574827) (lf 4228112407)) (node (lf 10847144912193109418018) (lf 4353854988144777674774) (lf 8523800631) (lf 10847144912193109418018))) (node (node (lf 11342585993) (lf 132503030800529) (lf 1144037465621479582) (lf 3211543)) (node (lf 118208171548823) (lf 69823216705591) (lf 16175145189) (lf 1884262)) (node (lf 35736342749209) (lf 7315496973) (lf 1080995317913796782) (lf 35736342749209)) (node (lf 57177826205734) (lf 123709622509781) (lf 8523833435) (lf 57177826205734))) (node (node (lf 11678236816) (lf 531458844581576742) (lf 6778806307) (lf 3326271)) (node (lf 10805780617) (lf 9371810785588751483038) (lf 16040943787) (lf 10805780617)) (node (lf 123705863938201) (lf 15101206673) (lf 8892402629997261095088) (lf 123705863938201)) (node (lf 102816082665643) (lf 14967070931) (lf 68727664902236) (lf 102816082665643))) (node (node (lf 1812127763) (lf 105565532897432) (lf 59380406698052) (lf 3227993)) (node (lf 51129505521691) (lf 14295867589) (lf 68726792429645) (lf 51129505521691)) (node (lf 11476983971) (lf 1744981) (lf 2056439) (lf 11476983971)) (node (lf 4228243495) (lf 68725718556749) (lf 17114587327) (lf 4228243495)))) (node (node (node (lf 1335443) (lf 35737416572945) (lf 69825364418591) (lf 3178761)) (node (lf 47830836387863) (lf 138551351410844) (lf 1908841) (lf 1277980)) (node (lf 10805829787) (lf 1925325) (lf 69826438324327) (lf 10805829787)) (node (lf 127005338443943) (lf 8191327264458147414166) (lf 13798732086115580952630) (lf 127005338443943))) (node (node (lf 24740957921293) (lf 417811) (lf 53332690018337) (lf 3326235)) (node (lf 118209782210711) (lf 69823216672799) (lf 1080992019110461608) (lf 118209782210711)) (node (lf 53328528777241) (lf 15906513101) (lf 62129856946281) (lf 53328528777241)) (node (lf 8560118009301034123400) (lf 123709622509721) (lf 17114833147) (lf 8560118009301034123400))) (node (node (lf 2214731785) (lf 105015642841239) (lf 15504023779) (lf 3162439)) (node (lf 32437539397651) (lf 4362584112) (lf 62129722712165) (lf 32437539397651)) (node (lf 123708011454609) (lf 6107603027) (lf 974899) (lf 123708011454609)) (node (lf 59376849494058) (lf 53332555817045) (lf 16980484317) (lf 59376849494058))) (node (node (lf 1269907) (lf 549473243359494170) (lf 16443547845) (lf 3318163)) (node (lf 50579481247756) (lf 125358554316997) (lf 132507057873125) (lf 50579481247756)) (node (lf 15369314467) (lf 50583239802948) (lf 2056403) (lf 15369314467)) (node (lf 16040452267) (lf 105180088500219139439820828) (lf 17114833089) (lf 16040452267)))) (node (node (node (lf 4630618117) (lf 91882494582086001678942224) (lf 123710025195735) (lf 3178765)) (node (lf 10256632915856673923090) (lf 35738356244511) (lf 62129454227497) (lf 1409068)) (node (lf 14966579355) (lf 6241787981) (lf 13503584176538450182190) (lf 14966579355)) (node (lf 127005875364007) (lf 9076798001593970114710) (lf 16577781975) (lf 127005875364007))) (node (node (lf 9887797121270329483268) (lf 12550856883) (lf 436900847076180000) (lf 3227943)) (node (lf 17593863946248) (lf 106115691372719) (lf 7315742763) (lf 17593863946248)) (node (lf 53328528744465) (lf 1712209) (lf 62129856716849) (lf 53328528744465)) (node (lf 32438613270563) (lf 14564368537) (lf 17114816731) (lf 32438613270563))) (node (node (lf 5436088337) (lf 9076653869361651925142) (lf 15504007331) (lf 3162443)) (node (lf 10404369013426501148690) (lf 1581247) (lf 59930565189677) (lf 10404369013426501148690)) (node (lf 2886000675) (lf 12470404365078758055954) (lf 811091) (lf 2886000675)) (node (lf 15906218155) (lf 51133398294557) (lf 69826438225983) (lf 15906218155))) (node (node (lf 12013723795) (lf 12953542813) (lf 61029808365607) (lf 3309933)) (node (lf 1302559) (lf 15503909063) (lf 139104396091621) (lf 1302559)) (node (lf 15302230178) (lf 9003002018649834406084) (lf 1728691) (lf 15302230178)) (node (lf 1450033) (lf 139103322218709) (lf 16980517089) (lf 1450033)))) (node (node (node (lf 1188963496839159812) (lf 106114751766673) (lf 140202699612375) (lf 3244303)) (node (lf 87421443301523) (lf 69823350956087) (lf 128108608659625) (lf 1736788)) (node (lf 8191210140627843104918) (lf 7315497029) (lf 140203773485287) (lf 8191210140627843104918)) (node (lf 1384489) (lf 53332287348761) (lf 8389615723) (lf 1384489))) (node (node (lf 148437157003280) (lf 12550824083) (lf 8302034753247350751392) (lf 3326251)) (node (lf 48380659310600) (lf 105015911309471) (lf 4501501009324950700074) (lf 48380659310600)) (node (lf 106113677910169) (lf 1513271052884082704) (lf 508967238280806448) (lf 106113677910169)) (node (lf 58827831894059) (lf 6241869851) (lf 2072701) (lf 58827831894059))) (node (node (lf 14027071633) (lf 106115288719529) (lf 59930430971973) (lf 3293515)) (node (lf 102815008776339) (lf 55530505150469) (lf 62129722662957) (lf 102815008776339)) (node (lf 1368227) (lf 14698602707) (lf 2056437) (lf 1368227)) (node (lf 4228259887) (lf 53332555767837) (lf 572024230268092478) (lf 4228259887))) (node (node (lf 14295474329) (lf 16980074653) (lf 4353900032388126785574) (lf 3342703)) (node (lf 6375612447) (lf 1044953874766020804) (lf 139104127590573) (lf 6375612447)) (node (lf 30239724216359) (lf 52232641372183) (lf 16443547861) (lf 30239724216359)) (node (lf 62125695688745) (lf 121510330736797) (lf 139654890127552) (lf 62125695688745))))) (node (node (node (node (lf 286725) (lf 35737416605713) (lf 69825498701911) (lf 3252619)) (node (lf 30238247673875) (lf 105565599924380) (lf 9076843046387410583718) (lf 1245208)) (node (lf 6375596055) (lf 876635) (lf 69826572574823) (lf 6375596055)) (node (lf 100616656707747) (lf 4353854987594686316566) (lf 7986798679) (lf 100616656707747))) (node (node (lf 11342651529) (lf 450611) (lf 1144036915530088606) (lf 3227927)) (node (lf 118209782161559) (lf 69823216705583) (lf 132506789388457) (lf 1966192)) (node (lf 53328528793625) (lf 3984911095072614285324) (lf 1144046262788374702) (lf 53328528793625)) (node (lf 57177826205704) (lf 14564384981) (lf 8523833403) (lf 57177826205704))) (node (node (lf 1187857) (lf 531458844581576726) (lf 7181492323) (lf 3350935)) (node (lf 7969822190145161576584) (lf 1581121) (lf 15772442795) (lf 7969822190145161576584)) (node (lf 106113677861009) (lf 16174948497) (lf 1007735) (lf 106113677861009)) (node (lf 129205167038635) (lf 16846151899) (lf 8389492828) (lf 129205167038635))) (node (node (lf 5570224147) (lf 105565532782744) (lf 59380608049220) (lf 3342685)) (node (lf 51129505521677) (lf 15369609413) (lf 68726792429613) (lf 51129505521677)) (node (lf 12013854883) (lf 414379549934633028) (lf 2023651) (lf 12013854883)) (node (lf 7449468967) (lf 51132995575837) (lf 9408965512754617893054) (lf 7449468967)))) (node (node (node (lf 1327250) (lf 62126769446953) (lf 12913153249393756520478) (lf 3211529)) (node (lf 47832447000599) (lf 1564735) (lf 62129454243941) (lf 1376296)) (node (lf 10805829783) (lf 1925339) (lf 69826438291503) (lf 10805829783)) (node (lf 127005875314855) (lf 9076798002144061571222) (lf 17114783975) (lf 127005875314855))) (node (node (lf 24740957888517) (lf 3959873587) (lf 53332689952801) (lf 3178785)) (node (lf 819742003801809042) (lf 96114251527134608856825886) (lf 1925227) (lf 819742003801809042)) (node (lf 35736342732817) (lf 14832738501) (lf 62129856946225) (lf 35736342732817)) (node (lf 1400875) (lf 14564384921) (lf 16980599019) (lf 1400875))) (node (node (lf 3288473609) (lf 105015642742935) (lf 15772459235) (lf 3211591)) (node (lf 50031738724379) (lf 4362584096) (lf 68727060930667) (lf 50031738724379)) (node (lf 7084274890716363292816) (lf 5704933395) (lf 1007715) (lf 7084274890716363292816)) (node (lf 59376849494028) (lf 68725987057755) (lf 2089087) (lf 59376849494028))) (node (node (lf 1466515) (lf 549471593488007194) (lf 9003074085041039229124) (lf 3342687)) (node (lf 50579682598924) (lf 1630279) (lf 132507057873069) (lf 50579682598924)) (node (lf 15369347235) (lf 50583441154116) (lf 2056371) (lf 15369347235)) (node (lf 12819226791) (lf 123709890978005) (lf 17114734817) (lf 12819226791)))) (node (node (node (lf 1122313) (lf 106114751783081) (lf 140202833862871) (lf 3195149)) (node (lf 10256777031044749778962) (lf 69823350956091) (lf 1621357445551800420) (lf 1490998)) (node (lf 12819095703) (lf 7315529805) (lf 132507192090855) (lf 12819095703)) (node (lf 819750800968704162) (lf 1777753) (lf 16577781943) (lf 819750800968704162))) (node (node (lf 95118293082253) (lf 12282388643) (lf 436900847076114464) (lf 3195179)) (node (lf 48380659310614) (lf 106115691372703) (lf 7449960547) (lf 48380659310614)) (node (lf 53330676293657) (lf 62128917192781) (lf 62129722499121) (lf 53330676293657)) (node (lf 58826892337187) (lf 15101272217) (lf 17114816699) (lf 58826892337187))) (node (node (lf 5436219409) (lf 9076626847213796245654) (lf 1053968771944571042) (lf 3195211)) (node (lf 87421711769747) (lf 1581241) (lf 68726792478765) (lf 87421711769747)) (node (lf 6644097059) (lf 14430150867) (lf 679987) (lf 6644097059)) (node (lf 1433647) (lf 68725718605853) (lf 572024230805094494) (lf 1433647))) (node (node (lf 10537345171) (lf 16980123835) (lf 61029808136231) (lf 3211631)) (node (lf 2214846491) (lf 15436792007) (lf 132507057823949) (lf 2214846491)) (node (lf 15302230184) (lf 1761367) (lf 9224480056518695862450) (lf 15302230184)) (node (lf 35737416622125) (lf 123709890928797) (lf 16980517057) (lf 35737416622125)))) (node (node (node (lf 1188972292932182020) (lf 132503030833297) (lf 140202699612319) (lf 3260687)) (node (lf 100615582834835) (lf 69823350956079) (lf 16175145191) (lf 1753174)) (node (lf 1318945) (lf 5167947789) (lf 131407411994799) (lf 1318945)) (node (lf 57727649128487) (lf 53332287332377) (lf 8389615707) (lf 57727649128487))) (node (node (lf 1302673) (lf 1499191) (lf 1859683) (lf 3178801)) (node (lf 10268893321) (lf 140200551866551) (lf 16040960235) (lf 10268893321)) (node (lf 123705863954585) (lf 15101206733) (lf 508967238012370992) (lf 123705863954585)) (node (lf 58827831861283) (lf 6376087579) (lf 68727664902236) (lf 58827831861283))) (node (node (lf 14027202705) (lf 106115288719513) (lf 486445941139456068) (lf 3342667)) (node (lf 981871590655615122) (lf 55531042021381) (lf 68727060930637) (lf 981871590655615122)) (node (lf 1400995) (lf 14430134419) (lf 2007267) (lf 1400995)) (node (lf 7449485359) (lf 68725987057741) (lf 572022031244836926) (lf 7449485359))) (node (node (lf 10470228114) (lf 12953428125) (lf 4353927054535982366758) (lf 3228023)) (node (lf 2080595991) (lf 1044949476048404616) (lf 130307497500845) (lf 2080595991)) (node (lf 56628003282983) (lf 4353854988144777773126) (lf 2023543) (lf 56628003282983)) (node (lf 62126769446959) (lf 139103053717661) (lf 138554573062336) (lf 62126769446959))))) (node (node (node (node (lf 286739) (lf 62126769446957) (lf 53332690001951) (lf 3285391)) (node (lf 47830433718291) (lf 138551351525548) (lf 9076870068535266164902) (lf 138548666662936)) (node (lf 6375858207) (lf 181426532859980) (lf 62129856897071) (lf 6375858207)) (node (lf 127004935774371) (lf 118211661586583) (lf 7986798647) (lf 127004935774371))) (node (node (lf 92369178460297) (lf 483379) (lf 1843297) (lf 3277079)) (node (lf 100615985488019) (lf 69823216705567) (lf 15638241449) (lf 2064508)) (node (lf 53330676293663) (lf 14027432133) (lf 1144045712696983726) (lf 53330676293663)) (node (lf 11342766217) (lf 119311441764505) (lf 8255266875) (lf 11342766217))) (node (node (lf 2214731789) (lf 531454995955236886) (lf 7181459491) (lf 3178821)) (node (lf 1269787) (lf 35738356162593) (lf 9224444023324234498218) (lf 1269787)) (node (lf 123705863905425) (lf 1728595) (lf 974947) (lf 123705863905425)) (node (lf 1417261) (lf 14967070875) (lf 2072827) (lf 1417261))) (node (node (lf 369322658980085779) (lf 1531963) (lf 15369789637) (lf 3211615)) (node (lf 17594132414476) (lf 15369674949) (lf 68726792233005) (lf 17594132414476)) (node (lf 15235080355) (lf 50583441154130) (lf 2023635) (lf 15235080355)) (node (lf 7449600047) (lf 68725718556701) (lf 17114833137) (lf 7449600047)))) (node (node (node (lf 872488965) (lf 62125695639569) (lf 12913288357932669026334) (lf 3227913)) (node (lf 30238650327059) (lf 35738356244535) (lf 57731273498665) (lf 100067101294636)) (node (lf 12819112095) (lf 15705260236) (lf 13503521126143666995246) (lf 12819112095)) (node (lf 100617059360931) (lf 9076770979996205891734) (lf 17114783959) (lf 100617059360931))) (node (node (lf 42334217805837) (lf 3691405331) (lf 53332555735073) (lf 3277089)) (node (lf 963857191877664914) (lf 96114251522628260181950494) (lf 7449976939) (lf 963857191877664914)) (node (lf 53330676293661) (lf 15906611405) (lf 62129856913489) (lf 53330676293661)) (node (lf 25841543503907) (lf 15101272277) (lf 16980598971) (lf 25841543503907))) (node (node (lf 5435957257) (lf 7010591510958326464662) (lf 15369789603) (lf 3227975)) (node (lf 50029859659795) (lf 35738289045536) (lf 62129722712109) (lf 50029859659795)) (node (lf 8265006124671624773776) (lf 6107619411) (lf 1007699) (lf 8265006124671624773776)) (node (lf 11879686315) (lf 53332555816989) (lf 69827243532351) (lf 11879686315))) (node (node (lf 1728659) (lf 9224227823600260169882) (lf 1892455) (lf 3309923)) (node (lf 10805813403) (lf 21878194247) (lf 139104127639781) (lf 10805813403)) (node (lf 15369347241) (lf 14564368595) (lf 1859795) (lf 15369347241)) (node (lf 16040452263) (lf 139103053766869) (lf 17114734785) (lf 16040452263)))) (node (node (node (lf 22541666164741) (lf 132503030849705) (lf 123710025162911) (lf 3162383)) (node (lf 10256777044239291973655) (lf 35738356211759) (lf 132506789404901) (lf 1523770)) (node (lf 14966579351) (lf 5436448781) (lf 140203907735783) (lf 14966579351)) (node (lf 1035923583082487970) (lf 53332287348821) (lf 16577650871) (lf 1035923583082487970))) (node (node (lf 112711552966797) (lf 12282388627) (lf 436900846807679008) (lf 3244331)) (node (lf 48380189523976) (lf 140200686117047) (lf 7449960491) (lf 48380189523976)) (node (lf 53330676293649) (lf 62128917192721) (lf 62129454063665) (lf 53330676293649)) (node (lf 58827831877675) (lf 1794139) (lf 16846250171) (lf 58827831877675))) (node (node (lf 10805715081) (lf 9076653869361651826838) (lf 1876069) (lf 3244363)) (node (lf 102815008792731) (lf 1613893) (lf 68727060930661) (lf 102815008792731)) (node (lf 6644129827) (lf 14698586323) (lf 549504032302579762) (lf 6644129827)) (node (lf 3288719403) (lf 53332555767885) (lf 572024230805094462) (lf 3288719403))) (node (node (lf 14295441555) (lf 12550774941) (lf 4353927054535982596166) (lf 3285391)) (node (lf 2214846487) (lf 14564253893) (lf 132507057823917) (lf 2214846487)) (node (lf 1368103) (lf 52232775720983) (lf 16980549861) (lf 1368103)) (node (lf 62125695688749) (lf 123709890863261) (lf 16980385985) (lf 62125695688749)))) (node (node (node (lf 92919001391241) (lf 106114751733905) (lf 140202699579551) (lf 3293455)) (node (lf 118207768879251) (lf 69823350956063) (lf 132506789404841) (lf 1835104)) (node (lf 18144022470681) (lf 7315628109) (lf 140203773485231) (lf 18144022470681)) (node (lf 57727112241161) (lf 1549291054346977364) (lf 8389615675) (lf 57727112241161))) (node (node (lf 1433745) (lf 34638307581975) (lf 6913040483) (lf 3326257)) (node (lf 12416393367) (lf 140200551833775) (lf 16846266603) (lf 12416393367)) (node (lf 123708011454623) (lf 16174948557) (lf 508966138500743216) (lf 123708011454623)) (node (lf 10994736874783114616866) (lf 14967087323) (lf 8389607532) (lf 10994736874783114616866))) (node (node (lf 7674638256168252833928) (lf 101717107875993) (lf 59380608049250) (lf 3178833)) (node (lf 1286173) (lf 1459212463857246212) (lf 68727060930605) (lf 1286173)) (node (lf 1466531) (lf 14698569875) (lf 2007251) (lf 1466531)) (node (lf 3154468903) (lf 53332555702301) (lf 17114718431) (lf 3154468903))) (node (node (lf 14228357266) (lf 16980123821) (lf 9076870068535266394310) (lf 3252619)) (node (lf 4228112411) (lf 1044953874094915720) (lf 9298240007368015970476) (lf 4228112411)) (node (lf 56628540153895) (lf 4353854988144777773078) (lf 8523800679) (lf 56628540153895)) (node (lf 35737416605737) (lf 1826911) (lf 3187075) (lf 35737416605737))))) (node (node (node (node (lf 141839281831940) (lf 62125695672337) (lf 69825498701855) (lf 3350935)) (node (lf 30238650343447) (lf 138550948757660) (lf 9076870067985174806694) (lf 100066027552796)) (node (lf 3468267126628559306774) (lf 1794253) (lf 69826572574767) (lf 3468267126628559306774)) (node (lf 100617059377319) (lf 9076798002144061571270) (lf 7986667575) (lf 100617059377319))) (node (node (lf 24740152582149) (lf 417827) (lf 53332690051105) (lf 3195163)) (node (lf 118209782145171) (lf 69823216672815) (lf 16175145129) (lf 2080894)) (node (lf 35736342732825) (lf 14832771277) (lf 1974385) (lf 35736342732825)) (node (lf 15637749927) (lf 15101272279) (lf 8255135803) (lf 15637749927))) (node (node (lf 3288473613) (lf 101717107859607) (lf 13060772241828668530722) (lf 3227973)) (node (lf 32437673631771) (lf 35738289045536) (lf 1941613) (lf 32437673631771)) (node (lf 123708011454617) (lf 5839167571) (lf 974931) (lf 123708011454617)) (node (lf 26391299309580) (lf 1810525) (lf 2072813) (lf 26391299309580))) (node (node (lf 1237139) (lf 549473243359494186) (lf 15906676933) (lf 3277151)) (node (lf 50579682598938) (lf 125908377247941) (lf 110016382146554406048989228) (lf 50579682598938)) (node (lf 11611218083) (lf 48384216547396) (lf 2023603) (lf 11611218083)) (node (lf 11745452199) (lf 68725718491165) (lf 17114833121) (lf 11745452199)))) (node (node (node (lf 4630585349) (lf 62126769446929) (lf 12913288357382577635358) (lf 3326217)) (node (lf 47832447049751) (lf 35738356244527) (lf 62129454243881) (lf 102266124582956)) (node (lf 10671579287) (lf 1679437) (lf 13503584177088541573166) (lf 10671579287)) (node (lf 127005875298467) (lf 9076798002144061472918) (lf 17114783927) (lf 127005875298467))) (node (node (lf 9887797112474236461060) (lf 3959840803) (lf 3579091739248066953248) (lf 3326241)) (node (lf 1253401) (lf 106115691405495) (lf 7315742819) (lf 1253401)) (node (lf 35736342700049) (lf 8707854109071898083468) (lf 62129856913457) (lf 35736342700049)) (node (lf 32438747504683) (lf 123709622493337) (lf 17114816747) (lf 32438747504683))) (node (node (lf 3288604689) (lf 9076653869361651925158) (lf 15772475619) (lf 3342663)) (node (lf 10404368998033204142098) (lf 4362469408) (lf 68726792478821) (lf 10404368998033204142098)) (node (lf 1335331) (lf 5839151123) (lf 1007667) (lf 1335331)) (node (lf 1417387) (lf 68725718605909) (lf 69826975096895) (lf 1417387))) (node (node (lf 10403111059) (lf 12953542829) (lf 61029942616103) (lf 3178857)) (node (lf 14832345243) (lf 21878325319) (lf 130307900350637) (lf 14832345243)) (node (lf 11544101026) (lf 14295916741) (lf 1859763) (lf 11544101026)) (node (lf 16040583343) (lf 123709890928845) (lf 17114603713) (lf 16040583343)))) (node (node (node (lf 22541666230281) (lf 132503030833321) (lf 140202833862815) (lf 3211535)) (node (lf 10256777044239291965458) (lf 35738356211743) (lf 15638257893) (lf 1572928)) (node (lf 14966841503) (lf 6241755205) (lf 140203907735727) (lf 14966841503)) (node (lf 1035927981531652258) (lf 48934106603545) (lf 8523849851) (lf 1035927981531652258))) (node (node (lf 253969) (lf 12550824099) (lf 436899747296051232) (lf 3309867)) (node (lf 396334361072549896) (lf 105015911309487) (lf 7181459499) (lf 396334361072549896)) (node (lf 87046200935750735069642768) (lf 1513262256791060496) (lf 508967238281003056) (lf 87046200935750735069642768)) (node (lf 32438747488291) (lf 6376104027) (lf 16846119099) (lf 32438747488291))) (node (node (lf 14026940553) (lf 9076653868811560468630) (lf 57731139264581) (lf 3260747)) (node (lf 120409073885339) (lf 55531042086981) (lf 62129722662989) (lf 120409073885339)) (node (lf 441380254091886627) (lf 14295916691) (lf 2023669) (lf 441380254091886627)) (node (lf 3288719399) (lf 68725987057749) (lf 572024230804963390) (lf 3288719399))) (node (node (lf 14295474323) (lf 16980074669) (lf 4353927054535982596134) (lf 3309935)) (node (lf 4228128799) (lf 13356277897) (lf 139104127590605) (lf 4228128799)) (node (lf 30239321546787) (lf 52232641470487) (lf 16980549845) (lf 30239321546787)) (node (lf 35737416622121) (lf 139103053717709) (lf 16175079617) (lf 35737416622121)))) (node (node (node (lf 10268844169) (lf 132504104607913) (lf 1008928926708973726) (lf 3326223)) (node (lf 100615985504407) (lf 34638576148527) (lf 15638257833) (lf 1867876)) (node (lf 35736342749213) (lf 6241755149) (lf 140203773452463) (lf 35736342749213)) (node (lf 26391030841352) (lf 1549291054346977304) (lf 8523833451) (lf 26391030841352))) (node (node (lf 1433759) (lf 65425170161703) (lf 7181475939) (lf 3277119)) (node (lf 14563877015) (lf 140200551833759) (lf 16846282987) (lf 14563877015)) (node (lf 88521223381137) (lf 16175079633) (lf 16175177937) (lf 88521223381137)) (node (lf 10994736881380318601250) (lf 14832853147) (lf 8389607516) (lf 10994736881380318601250))) (node (node (lf 1204243) (lf 106115288604825) (lf 57181383442500) (lf 3227987)) (node (lf 18143888236557) (lf 1459221259950268420) (lf 62129722466349) (lf 18143888236557)) (node (lf 1859747) (lf 981902380739747986) (lf 2007219) (lf 1859747)) (node (lf 4228243499) (lf 68725987057693) (lf 17114718399) (lf 4228243499))) (node (node (lf 14228357272) (lf 16980123805) (lf 9076870068535266394278) (lf 3187075)) (node (lf 6375596059) (lf 1044953874766020744) (lf 1957999) (lf 6375596059)) (node (lf 10847144907794660253730) (lf 4353827965996922093590) (lf 8523800663) (lf 10847144907794660253730)) (node (lf 26941055115281) (lf 53332690034775) (lf 3195139) (lf 26941055115281))))))
set_option maxRecDepth 524288 in
private def p2486796 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x201e09982ce900b0a6c14e86189007168c149872c9003093c12981130fff019c05640a9815210841c347fd87361e0a3fdc1eb03291fe62d1872c8fef168c3f147f588fa120c0f685228fe70b5422f47f185e211243b387ef88fa1fb60f6815903251fae1e483d50cb51fa614982c88fcf0a4c3f2c20b05911cb62bf872c8fc715f428185d48fc3186432682ee8eff022c1a3839b0c861dfc1b247df8bd21a9a3eec5750d3d1f6e13f86888fb309f434847d78802101c37047d5802e04c405c47bf8b2212243df40658696020c032402983fe00a40e545118a2214e23e9c34b06c91f3e155838d0bba1f3a25ac4b50fa300e433b850c8f9f15b423e47cd81021ce23e5c3330dc11f2606786f101251f1e0fe82c88e8706bc3014733840214f238dc58104811abe2c5851908f91a061ef812d01cd19fe0fd84cb0dc119f62bc844b0ae519ee11882bb0e3519b62bc86ae8cd3089c11486008cc3170c2de83d307ce166432a465f84460902240c4810ac61212028c0f700a1190e2c387428c83190c320463d8c8618f231cc6430c7118be321862e8c53190c314460f8c86183a182c669060900e633480388b1319f42c443518cfa0d4232cc67d0cc118c633e86308c4719f4311464d8cfa1932324c6810e6517fe34085fe8c271a0430946158cfe185230ec67f0c91162633d8588888f19b422343518cbe0d42182c659060900e630e80388c2b185401c46198c3200e2106c20b04191c0612e87008f8b123435d4743872e1d0a2edc5910bb51eb625387ac8e7308ac39c47bd85761ef2362c1e70d891f0e2cb86ce8f8316443dfc2f108f91d0e1a3808b06f91886312861b8c3600e2003c0070e8618823dec58f0b66178a2ffc5ff000d1eee1fe85e28d8f029c128467587ca1c4a339c01f0d8d194e1a084388c7f0c1428686530d0219ca319c3b3067e10e2313c6810c4e18cc0678005037918ae2ca80a904a10e3e20985e282c7058c2b943898072185433f862a85570e242b2838e841b07e410682ab0c7e00e230dc6750c351b1e1a186c685d30ba4180474981460e2a390c7490b7d1c06128824f013e1c82195c2eb0e010c9e0c3824e85f30cac19382f88f730acc15880408e030b5417c42bf843a1c0215ec2bd057e01023dbc0a301851ed626e85c286ff0d1c1bf47b3894211aa3d8c54706c91ebe2cb85be8f5b08843d5c0210351092e12581a88e97155c2ad874a8f53165c2eb46478cfa191a3d3c0230351183633e860c8f4b162c22885728e1b096438640c1871a0e3c1ac842080ab015406080248f4716743d0c3df0b7d196e32d83048f3f0d1c3c9479d8922068a3cdc39b01711e660ba82568f2f088c122470784a609440f587068f2b0a2c12b479387ae0d92043c0870106180a3c8c08b0b0e090a3c7c4d50b79185e30b80388f1b10f423a478b8316093a3c4c54508bd1e1e05382528cab19541824785824e0b2a3c1c3d906c91e06051838c8eff109c059477d873604cc059477b83fa0b3a3bcc205059d1dde05182508eeb0a3435f47738516093a3b8c2d506d51dbe10582ce8edb028c12e82508d871b0c23546578306093a302c3050c0a195a14fc179053e09022acc5690ab20b841d183708ed7020405947698a961172366c13b0d991d9e224859105e2125c241476589ba1ada3b1c45d0ec3152c2de475f82fa06822fec57304da0d5408780da80a301440d081e1007218542fe865d066d1d7601c82ad0c7f186c33a863e8eb70b9c1b847598a26113c23e441188220d641c34757813e01023aac22304851d4e1aa83708ea30f1c2df4215842a0102237c46f0ba91d3e274874d889611aa3a5c18b09051d262a683648ca317f432883048e8f028c178838c8e8b140c20185d88e871a042ff4741893e0bca39fc5970b79176e17887190ada120a2ecc5db0a86176239ec5a304cd1cee1eb87108e7316041508242868b0d141c5473783d606a239ac2e508d51cce32983048e6308ac14682688e5f163c128472d8806175a395c2790d491ca615d82508e4f071c0e584b1037d1c960ac81a88e470abc1284721830e010238fc0790d111c76224846a8e3716cc136471985e216441c647178b2e1c5627185bc8e2716742df471186d215342df470f830608cc129470d830e1c1638282b10e17159c12a4709830608cc1264707821a0102382c2b104991c0e21e845e8e03084c02046ff835205640b8432585fe0bf419282e88dfb0f7c07546fb889a1b9a37cc34706cd1bde20986f58b1a0e2a379c2f109051bc631086ef8d02189a376c6810c651bae19f82fe8dd30ec434c46e780ea002a372c3ab0d3511c623885d48dc7044406d46e180720c1430b86810ca51b7e14c82c88dbb0d4c1c646db8136094236cc3d9025a10c224cc449093211fa36bc127059d1b561a983868da7131c2de46d18b8611641b146cf87ca16fa366c14500811b2e11186c08d9300e400d86150cfe182230fc64f0c0f00e4303861e8d8f00cc02e46c582c2065a360c5850d811b0e16a83668d8305f412046bf82660b2a35ec35d0ae5180e00380390bfe1a0430b4601800e180c30046bb887a117235cc007060a180433e86548d6f16742de46b58072084430a867f0c751ace24e818b03510f7619983dd086d1ac61e683ff08611abe17283708d5b1a5434886a30d570a34354c2050591) (ReplayFast.packedGroup 6 0x1e7a3a3c58b0f9d02a62ca80a8845b0eac3a341f983f2229a032c22d00c91d362bc874c902f112440b47b389e61eca3c3c5950f0d23f62ca88fc919f126c46746af889e1aba48fc2c9059e0a3c09a8618923b0ecc3ab416182c20652446c48f1119246e03380c292330a343aa491781160e6443a491584020682475c4c70b8514ce29988ea92271a641a9869a92230944053800a921f09cc352490d80ee1a22485c8fb0d2124160c1800a90d31a842c9818b049e195c434421d893e164c0c582f10de6120c10e8213120924263ec86a491f7059c00546f38316127c47d86f290db100c200886c91f715bc2b1818b093e23ea483c4a508d51d3617284a50e99213e118884e920b15bc315c7b90c560102481c231030e0adc127490180ce002a47fc4d508b923f61ad80a7072122de46e88b68227094c089824e86bf0d7c2b946bb89b21aea037c06f0cf5043e11a810e8caf08cc32b410f80ce0942037c06f021d23ee12781a900421ee2285c57d0536142c2ea48f98cba0ce247bc4ff0901224620188f70a0605d444848f78a0615fc47648f589c61ada479c2250aa917062ce85c091e3135435d48ef8b0220ec30b84070bad029611a87b9014a0102476c43d091611da052c0a504a123ae3e58531097123a62c785950d4e100c34d410f821e02b20dcc65503721862473c23104a12396119818f04a5108e211843891c7165c3d04787846a1e1a385c16900150936385824c91c315342e948df89da13dc18644858b22127c178848491bb166426785bc879b0f34200843084ab097c10e82130f72010404f825491470f4c45146b98b261ae246dc25d013e030a3f9c7f306e123660ec84370862014c082861891af18c430c41db83b6075c23b48d5859602043ca48d3889223462ba846a919f144c22787c0919b012c026853c8e6b15e439a48cb809a012421a466589ba1cfa31dc295052e181c30a863b0cca0f2c1ed88a10cb60844464c59909a616f2332c6150c7616fc2e185990b36199437084e50421231e1cc80b6918b0f5c1cd872091830e5c460467f841e199626d867e881b199420648c387960f6c32448c1811602d245fc24508f20204175838c8f9f0bc43e748bd879e1b8245dc2990b02197a45cc581090605d432f48b78b7e16f418e83cb0ca922d616482cf10e60a5409a86e09113082444443ff880a0ffc37048b3824e02e2458c28b0595211e2488846915f0f5c3d746bb89161aea456c491034122ae263873e8d87112436148a985360a7437048a7891e141429d48a58796228e2cd85be913f132c44f48a183f619fc370889f8b3216f244ec5070a021b820f7c1ef0581226e42684cf0e7d22661a9866c83d70e2c12981eb022e0b0244bc4d50e7d2256248888c8f1b122c2be85030f191e062b685630f01224e1eb85c2822b08cc2c9818f04ad02ae1c68387022a019c05542ab8a061f8c2a5847481830aac1c680c10ae2045c3154891849e0a2c2ec46118c2a1844017488f841e0b3a442c59f1109223610581a091170d1c1bd4889826a0b3a443c35306e122162d086e0910721ac12947cb866a1f2a440c5a10ba5154e04583990f22154c1be487f83be1d7243ec2eb07011b0611186c090f7022c05946c185321b0243cc20b0dbd21de09682ce90eb04a405945ab8b5615ca439c29710e30494165479b82661e6a325c64b05d90cbe19e832e90df02e4007836684431604437421584420852437c2230532090a391c2310e4500c607380eb01fa00c430986168ee705d43b9486d85da207632686548c3f11dc23a817b0c3e0bb23abc33f06011ae612d87b9049e09440c8875689a3134440e434f869a0d3c35c486b846621a611a800a8c0702240428602908f135442348678afe100c2e948098afe0dec40485d28c53138c22e419383da064a258c26900c2099c13484b1019e18a432d486589ba16f2431c0a706b61c6237cc3970df121861eb85ba90bf082c36b44b38966155242ec0c7023a039a42dc2f108fa120c05481ed0616148a3fcc2a10ff121661cd879290af167442948558aba11aa429c3d70b7d211e10588470a6d2136421884c90a30ff43d440f3852203cc1654337866e14ea079c0f304d10a7e115829e909f05d4127484d90961b84090829d0595212e0fb829b059121262c98451031e11fa423c8430b7a170c16782c90b32166c1f0812103ca1b82422c4ad0dc119c615085d489cf139c182867090870824414472f856a1cba420c0fb04d120fe1f084db0b7520a609782ce903f04bc30c45a78a9a16942d388330cb5135e40f882909ae192241ec181034107fe0ff81a290770aa415386168f330a2c3cc4839825a0b2a41bc2930f8d20d600a81a290670d9418b836686930d2420547f18b22125c3f84831802e04bc05c482f82420a44165482d83ee0a3c164434986920edc1b24007868e0d2c00380968bff185430b86450bfe0d2c1b28367062e0b7a415c0f701f2175a40cc5a3080e2062151c5a30546141c2ea4829903e118c16b8648904f0a4c3fb48258c620602411c2810d112086281857d0ba5207e264881d887e117240dc34907920d9240cc2a50bad1ece17187b2902f0b8c24b846a902b004c05c481385261e12408c20b100d203e0e581c9005e06d43288610901b0a4c165480b85261afa054c0a90719202617584ff08f9)) (q (ReplayFast.packedGroup 6 0x1a6446286a50ffa1a2414086910ab315643b546f18d161e6c34e86a50d2e04cc2a185490da61a7c167820903fa07dc34885bf077a23741ed83cb0d121b8407989228da70d842a186d30d42160c34d89130ea21bc2369c543092e112436987348f371a2c3cd86f28cfb15ec1a983a30de21d2c1fb83ed0d420c342c2867d10d61a4a3cdc6970d3a20443b5c5e50d451d2e24b84490e6a237c1aa83ed0cd91bce05486a6858f07c416346dd8a2a11fa36ac54702660e6c3cd877d10de0b2c4b282cf02020764364455b8d2a0a34165455982661de21dec5430f410e161f982f986a61bc2123c44909ea1cd2054c2f90d161604349857d0d4215fc34d80a9093e0bc43a540a98af60be4345857d0d4215fc34d85810d26087405482f90d16091c2bf869b0b021a4c2be86a103161e1c352870b0d3e1c5c485424781521a9434e85810d2615fc34d857d0d420be4345857b118a1a641de8393093e091a054c5810d2615f435082f90d1615fc34d857b015208760c5849f074e218c1788559090502a62c086930afa1a8417c868b0afe1a6c34e821d0d4602a434a880b0d2e087c37940a985f21a2c2be86a1043a1a8c24e80a90b021a4c0c5857f0d3615ec118855b04a615b41c28482843b1b5434b85810d2615f435082f90d1615fc10e869a8dab1a740998779101613ae4a78690815302a434e839b0b021a4c17c868b077b0ef42758694815316e42c0857d0afe172c2bd80a90d31173e13b86908ab715fc34d85810d2615f435082f90d16062c3c3857b046216b42b9855988a2002a275c23105f21a2c2c0869304b21a5c099857d0d42062c2bd86bf05161dac12b441184fe01ea1dec25910161a5a1dbc3ed00b70fdc186405780ae016c0d4430385e202aa17cc57f076e1a6c1d1841106061a8c2bf83b70d3615f4350857b119e126c17886d505f20ef418644118af60edc2be86a10afe1a6c2c0869306c2244c18186a30746233c24d886305e21b541b8855b07d30fa4241437186e20b84435800b061a11441e1c3c30ae50c0e2ac869f0cc61564352869f06061a5c2e787d881531a942bb836112261a4c34d86a1074602a41f88410889f113c2da84ea848f1c641234559909e0f1c2ac86950e261b72427c57f076e0d8448986f10d352136486800a8de30e8c33646dd8d4a1604349857f0afa0c0c34b84550be61a8c36e850d0d391b76212857d0d42125c293857d076e0d842bf85810b96216a2acc57d0d4211242bf83b706c2244c2c086930d3615e42a1857b046215cc2d685b50b6e1a9418687510ab1091e17886dd048e120a331c545092223fa1dbc3030a8e1a5c34c83b70d4a198c34e87fd0fb5173e2a285ce8cc70edc35283030bea1a5a286c69b0d421d9c1d3850c8b9f1364248845c8b571ec41ec87da819f018406786f1012d0ede2a388590d3a16e418186970e7e0edc2fb8934876f0edc2c086930afe1a6c2be86a108aa1d9c286c86307d3063c00543b78a8e216434e857f074e1a6a181c57f0b9e16ac34e869b06061a6439f87af063a0f3c42688dd09a61a441d3869f0b021a4c2bf869b0afa1a840b5886300150c0e2d585430ea216ac3d7857f0d36173c34e857d0d4216ac2dc873f063a0c0c1d0835300260bc4336893509361baa181c5810d2602bc0cc82c304c615ec181880d059602c434a828b0102239a181c5ab1086212c2bf869b0b9e1a741d083610b021a4c05781990586098c2be86a10af6048409386070d12198c33c83e9076a0c0c1db83b9110e1a7c47c850d0bb20a2c14982c50d2a213c0cf488786a6150c2a4857b0af2112444382e700ee002c1868233031e15cc12785b5051609a434a496b91561cd22d5c96b0d4910461b8857710c60bc4170800b08220c3411984510b5525ae2e7869d12d625b62f886a292d7217c3f3889b92a61a223cac2310f29173e2bf85810afa172c2bd84250b9e0e4c1cd889b01531a8434d869312261a64352857705e21c6436a80a9078625a643585729137173c1cd83930afe244c34c87af078e0f6c1e5866d11361a7a47cc5430f1d1d9e350869b0ece1a7a42dc6a10d361a4c489869907461c6442d45cf82660b3c2e788f887f71a6434483fb0d49173e09986bf0b9e0c462188311086923e6104820b03ee04cc35f829d0b9e185447c843492cf08c4129471988a215b41d189010e311db62ca82310ed9259609a888e92c70ee433f496189b6249a4afc4db0b8525760de826a92b7136c1f385c291af235c0c0495984e21a524abc80d12a525562a6882092a709e434a476f892213543b14441825a1dba0abc44102ad25461398694929f09dc34a47778b2a1dda4a6c28d1071252e00c860d0c3125260fe8806928f04d430349458c9207cc1018616928707f40e4471b84561c6a4a0c1131206010249fc101016524f629b893b8d42140c35349398b26063c08a80bd049d24de02486e0926b1a7c35184d50d4924ce2cb872c8f23088c3c849318a8616f2497c6a7125b1a74495c5eb0d451c6e150871a90ab128442a46258c36189404b492989c2249e1ed85c2924b096c1284389871204da491c2750d2913ae0e184eb0a261312490c3d9114f0d1c1ca836490ab15b442a46f384b21bca116c5950459228610788a08d87125c361485b8b2a216a379c5930de5154e2c38552843b096410e47cf872a) (ReplayFast.packedGroup 6 0x61c02f80cf81460af40208571019d017e01b868304ba015c051857b0e521a5401b868304ba028c01180c3027e1a24021811b0306151c2a185490af6002c054805f00ea0a2c34c826904ce0f6406580c706d203ac18d8011037218040db81bb0dc1015e01b868304ba150c2bd838700ae1a94124809f0136107400e88fb0ce60dbc348405780ae1ace2f3869c80af15ec01b8683070e092402b809f01361a9420e825d031623ec34885430f5a0dbe43286a280af00dc341805706de0922339c2150d650dbe01b80bf0d0509261c3818b04ba15ec44140578af600dc3418387031618bc04f841d01361a6c12e8547093e008c02b830105aa092434c839506cd09262d4857703f209241b787a5001518be12e88828c230c6c0088610883b062c15e80410ade147c21941f98cae002a09bc697006e1a0c1f485cb0af61a2c09b8373014607e4350841d0d4a18bc34e841307520e2c4898543125e16fc105889f091e22343f2883f079e0b3c0d1817b01ee24da317c41d0d85162609f8672883b00dc34180a30d421a2c2f286a30af6107444641f987d2172c09b8373006e1a0c05186970d1615ec0fc85890d4a1b0c34e892f08260ea41c5862f12251b0e1de86a48b1308ec2e5846d0b12179c2f2869d0d46082c1678877024a1a2448f89528cfb0fbc18643bd806e1a0c2a183bc826f0fa434b868b070e07e424b813683f300dc34185cb0a861a7c0fc86a50c5b23e449783bd877a16fc34483d7085907e62f385e50d3a1a8c10588770d3e124401b862d0f120b3c0d182db024a04d40fc462d8d1200dc341842d80f21a6209bc3870d2e1a2c1f485cb085a157c2ba85790d4a1a64369892f041600dc34185430d9e11242bd87e5059e20fc44f85bf01ee0f3c302862d026e010c024819f0cfa05d404f847f0a3e0102216c6970d160fa42e5842d0d4a1b0c34c86d30c5e24ba36ac18f090518be10585430d9e00dc341857b0fca0b3c2de883f113e16fc07b84dd079e1a4432d816b0c5e21ac00581370136012433e46d38d4a150c42946c38da61a92216c3870d3608ec2e585e70bca1a7435186d50d320e54490868b04161f944b282cf01ee151c361836706ca206c41984c709f210b429c869103ca072c3ae8011101d1b561c380370d060ec43a542bd857a1c02342c0230649190601e814c8b57007c02043e987d21a9c2c0869287d300dc2bd83e90d4e1a0c2be857f04ba1a8434d818b0146220a286c8af0d090fa635386970d1615f42bf86a10d3616ac32086a50a1a1a7c47c86a3006e1a0c1d4857b07d11abe1a9822c8a1b1a9c28685aa8cfb0b243cc819e8cc701cc0054641806e1a0c353857f0d36028c286869f12da1244320450d8afe15f422a850c8c83082c2bd81a10fce1f940ba87950d2916ae353869d0b561a9432088af0d31190601b86830f5e18f61ef871e8b571a7435386970d160fec3448583825a0b3c40681fd09d512ae0ba82eb11ed10763f281750516198a1f4c2f110c6126c3c083e887f709e41408695106e1a420fcc8ad0fca07844a540a990d6244201bc037015210940fc869f07f620c435241f9806e02a4212892f07f61a9420e81f8890f24bc2f388f90d4910ce243874108fd1076181893087f71e6c01bc0370d321a741cd85ab0de61a7401b86990d2e231435281f903321b543b5437191e21a8a01bc0370de617b437980370bd20dc4352407780ee002a1c3c69b0b061a82181c4dd055b05b4348421190d6093a02dc44912d100de37986970d3a016c18186a10b0a0fec293838706e61b4c01b869e819f10741c54037826607e40cc80a90a86152440382cb0b7a16fc1de88b711ba076418e84e30796188c32d86390c7a1904108803700960ab40588097019e00144ae43038de61a5c34e805b070e0fec28a843306a602bc2bd8302886707e40c5848487f70dc402d4387826607e42bd869b0b06161c1cc86a10d26062c1b8849d0a2a11fc2b7857b11aa02ca1b8c84f0d45016e35286f300b61a5c3b586f30d4a1a842d4869d06c2160c489869b0b0a1a942bb81330152151433e83a30d3e122c1678965059607ec3f986a506c20f1c1fd83f707da039c18680fd09561d7430380cb0cd6103c3e5843280b702bc2bd880b00b60d4c181c3a30605016e35286f303f215ec1a9857707460bc424f8863070e1abc20c805b06e1202e34b869b0b0e1a4c0fc818b0d3a04cc45886970d36161c349869d073204cc2bd80b30102198a0fcc1f90d15198e435825683f3198c0fc80a90bde1a9a173c2e70619198e0fc85470d3a198c42c87fd0f271f6c35245ab8a8e16ac3c986a48f6311342b9466383f202a435386991016198c3d8485b8f660c32331c6a50da6198c34f480b81521f7a3d8c5ed0d451ca611887288de30e9c1f8889883f31bc421286f301521a2c34b880b0d4a1ec41c9885b072e1a6c209892f0152150c105883f0fca227c42185bf059e03dc1e383cf02361b8432a8439052a0cc40fc858890b7202c35286f1084a02a44978699109f23e4369869e8f63202c35286f1084a02a43d8869f106323e449747b18d2e202c352868b0de21094054884f125e151c1b388310f620f3c1f0845504161f9444f82cf01ee192432886170c8a078416f8015033d213e40586a50da61a62405c6f10f37179c37946f18de21bcc2a386970d3a))) (q (q (ReplayFast.packedGroup 6 0x1a821fdc451046e0d121dec2990b1102f628180bc85fb0e5417e4387868e0d2c049432b86620caa192c2390d790bf632f84ef09561762174c2750d190b1e2d185d683f31a740fc869684ab04944a341f983f2016414c842880b3016434941f980f21a7434583bd0d2d079e0008092829b1fbc241410d9186185a060c59d11e5016602c86a6817f0e5434c40bd88ee152c410405980b21a72050c95506f9016602c86a507f61a94457842c80b31a5c05080bd00b209742c9818b0c5e1a2404d812d0046127c0fc81a905160b1a050c0bd00b2164c050818b0c5e1a6c040842d08060d1c1ca837c8143062c2c9825d01461e1c2854059817a02fc050855f0aae15742bb8575021a0e1c350869f087a097405180c10716094412982eb022e10840ba81870046010418380c300b21194174410d8aee15d434f86a10aae09742af810d05e61a6c44886a30046129c192410d80e61512050c0bd04ba02fc050859505e6079c17e86a10d3623a412a810d0136027c0a686a30016059c35d8690829b008c284410d8046097403a80c300161c240868167029a1a4425a82ff8d761a8a17ec1e70142165417980bd017e1a7c34d88e904aa008c17284a505f9079e05085950c2105c6385869e814302fc05e825d0142008c17f8171070e0bcc350869b0b06027c0f382311206010425a84eb0d4512d625384b48b07097438786e68a13129c10a872500150e1e34d840304ab1a641ca838682e302f412e82ff014602fc01180c301421154387817104aa02a20b8c25d01461c3c13b817088cb122423c42ff817a01cc2a28610814302f405f850901420bcc34f802304ba12940b482ff001621ac04d80c300b21c1a050c0bf0d3e097401180a30186028412a846500ea0592050c25d01460282232c4a504ba008c05180c3046216b43838059060201f4232806d80da15ca284c0bd0a121a7a2a2c25d0146142e387800a8a1301cc38544eb8a0623b43b98744896b0d0c17f40c18146030205ec0bd0d39121e080837c817b1a5c34580bd00f2121a05ec699074a1a2c05e86a10b061a24039886b001624e414587c70d2209d434a85a3044a203409281350baa099c42587e709690dbe40684ea817b02f434e42c19096150c1658545059d02f634b80bd058219020f5c59501460d4c43581eb04a10b061b780bc82cb08c42ca80a306a6259c0058165068902f605e86950d320a4c2d1868b044a20dc40682c1024a04d403985d50a1600e4005873d0a1218dc0a781bc87f7238c34440bd817a11b4316869b0d320e5420183fb0bd21a22316c595014618b40ac8966884f0e9434c40bd8d2e02f434c84270c831a54149858980f210a641c8688884f02f434c836f8d1601e4344812d06de238c35243458b5a15dc2b940bd8d2e02f405f85890d2a168c1498803101a1a6c2ca85d708520ff4213834506c9162634585e90d1204b41ec877b0b121a422f4c8af0e55162613b87af0d4910a614985a30bae10a4406438787f61a22160c3870d1502fe05f86a684ab043432082c0817f1a7434b86e9074a02fc1b0839304aa1b9447483fb0bd21a2212ac25506c20e4c372840307f61a24435825d04a6060c33142558d2e1a7412a85890d4d18b611889670ff609422c4c6e9074b22bc35242558d4e1a2c2c482550d121a641d2869b083a173c0f345898b12184634d85e984f2079e401869482c3079c0b04589874a0ef22adc049071115262d18225101a20b407983890526013c1644547906622122a2c2091009150e08f812b0c3113ee14e887089df100c44544df8b262392258c153030112760e2816e890f1a2447185830d491076096877a87f71b6434c43e989c61d8a1dec69904ab09541c3c689025a203434a87c30d4a0dbe13b83038ef61a4212ac8af07f61a92124c841096106ee22886d4831309740c58882805b137c01681ca806f062c12a81a88023004401b85e90d4a17bc1de869c81d721ac005818f049d00de01b86830d4e004416885810d26096c2bf869b014615ec050c86b04a1017e0a181390081015e27984e90619004602b86930b0e1a6c01b8683075606ec34f83e90b960044243869c802306ec34f80570d261a5c1f4805f0bca092435180eb0d220044411405f83761a7c2a186a500be1c54348405f80ae1a4c2c286a100be10942fd849d07d2145435285870d3600dc3418543042e0c0c36786890e8e162424280a103120102181c6a5006e1a0c2a186990c7a16fa075c54509b21de41028125026a04b40e58461019e1842008c547025a21dc1ec820f03f603ac1b482cb06360044018424987d2179435180570d261a5c01b86830d3201e4344812d0ef21a4413b855a837706ec35283e900be172c2a18249125e0c0c2de42498d8606ee1f485e50d461a5c02f80570d2605b434882050bce1a7443b868902da179413c86ac837313ec277830c826f1c7c34c405f80ae1a4c2c3869b0b0a1a8401b868307d2172c2a1805f0d4a1fc4316869e80bf1a2c02b86930b0e1a6c2c286a10d2e0fa42f286a304161fc402f869e819f0a540fd82c880bf0b2411f889480af0fa401b857b0d0604dc02b80a30c5e017c0c180370d06015c1c983a507521a6434e80370d06151c33187830d11017e0c380370d06015c051825d0af6033c00e80c300be04fe0a2869c80bf15ec01b868300ae) (ReplayFast.packedGroup 6 0xc1431b85490f8e212c0fe877b053a22a42ad8045033e054c39343878b2e004414c86cf0626175c2ea81e309dd0de63e381f885fb1a6400086a30022172c161868300b217c434c80010d460bf41bc868b0d3e1a0c35283a5070e1a4a1d2c0bb0d410e1e2cb800100220a643d783cf07c20c4c2ea86df11ba075c31f43798d32000435180110b960b0c3418059070e1a7c34c80110b960b0c3418059084a1f0c34485490e2e0dd217ec69900021a8c00885cb05861a0c02c83870d3e0de434c80010d4600442e582c30d0601642cb83bb0d260e941a3869b0752008c253875705aa0bf438143bb8d3e0de4236869900021a8c00885cb05861a0c02c825d0776008c31082f30b2a028c31643bb8d0600442e582c3076601621bcc6830022172c16180590d321a2c246843d00021a8c1bc83878be21a921bcc0110d32172c161868300b210943e186290d1215241bac9230d210c8e2da826c8607165c14c801110f22374361831a858f158c39a40df8b2a0bca000c011058e037c0008695101a168c0498225024e048439e8269054617542eb83bb0b06140431342c781be0a4c34a42ab8b26062c12b40df855612ac06f406181f6018431242ab80020d84057822181ba01fa0bfc3030d15037e29385f88003004425880df0a121094293800101c217e207ac0f50711038634486a905020b240fd80e081eb03d4415854f048505c62a18631104e08ac2d186730e35037e29380010d520b2416587e5023e07ec10780df0a12109429380010d261a4411182210a86185c30386230c6219ac1c388bb02e214bc2ec85d50b420de41ba840a82e31a2c0b8817f02da054c34f84d70b4215520b8c50305561f8a06fc527000212c406f8509084a0b240fd817081c3038434741718d2a038627782c681bf149c0b8800105920b2c08f804f0a8a1a542d18225104e1a842c9818b04d2175407080cb01be13fc2958531113a126419182d70d3d15162938001030113be16582c9009e1ab2258c52702e10f8e00880c0806f164c01b405b8af2016a0c4c59303110f461188940873f0e541cf42bd8b1e0af217ec01105f900de12c80368177097405d40bd8afa02f2054c595015103ae2c980ea80b7164c02d421d8b2608721cfc57f09dd0da60088918869300443cb4337846624e2123c495048d0c6e00887548627004432f42c18b2a1512114c58f0e5106ee2c981ba83031f9434541718bf2000404ac2770d521a42048c5930d41000614985f90d061a5400084ab0d1617e4149869505321a4c145876d0d36025404880e9841e038e09582ce812b08c412e85890d420e4c01182770d22081435d82cf02e2046c04d80c281230a7414d829301220b141a3869510660d941e880e30dc2173c26681ca81230a4c34a82cf040a173a000c2930d2a12ac14c820b053a0a6c16082cf0c4604ac000809501220e1c0c08061110a0f8c1b4831b01d1000610582cf02560b04000829d0536142421285cb04520d1c0c085cd110a0e0c1f187e106d211b42478319127906061a3829d0536082c149869505320b3c09586170dda0b04318860d0626123c19b80030302067c00687270b9d0cde318860d0cd200642aa84b1033d0c4e14e829b0c2a197410582990626068c00c800310790c4e10585cb08da140c49e8337062614ea114c659073d0006341829904160a7414d82c1059e188c0958379069202441c38005000208a43e988330aaa0f44370843f0bfd0de62a6854686930a6c14e820b05261a5414c8693059e04ac30d866704620a2c284842506f21a6c1a480a30b2a20842e982570d4213fc0ba88ad0d3e11243df81a086f30a7414d86150cba0d1c1bf837d106617443f0833784161424212848f066d0aae2ec82ab0a9e16841218379081517e62e582c30bf11ba633282ac8db3165c36786d584ea1a222c1c1210b051b4e10286d68d8722ec0bc82990592175c2ea820902061f4235ec4b505360a743d7884311ba0f8445e46ad81f20e22346c121103d19ce133815182a205fa320c3e112bd094e2ca8657015102ee0c5859310d6094c08980bb0ce518be1798620893f127c424800a8c5b18bc06181870d99188625386ea8c230f3c2df45e980d209b22c4c5930f1514262e58361058614222c1c12f0c2d15161ad80a7071514360eb86b48a17206c370447783c211da284c0970d2d13ee46580b6896b165c2ea82cb1096210c39f87af0242185c18e84ad079e19221b5c2d706d5025e34c809700b21a7428688c50d49025e02c86830d3a1a64099880d0d2a025c1ec84ab84f21a2204bc0590d061a7434c839b026613ec35f82cf0efa10c414c88d90806188c3e9809688e321cc2384473841210a2238c945116911be27185c2885307dc37043bd82fa223202cc0590d4d0e962cb82230532155423888ba85fb0a6423788ba812708143f440598d3a1a5c02c83bd0d32024c1d241f984ea1a42049c6990d2e016414c81f9015e024c1ca883908e610a2049c29901260a0421440938532024c1ec868904f21a542d1872d0955024e17e80930d2111ce13c84b485fb0e54201829905fa22ec27785d908e613ae24f86a0896b1a54255c5a304460a6411082691032175c03083bb0f91119616d8366885b0b6c1b540938fa60a6411082c910e6080c0f9862101250bf6201829905fa22ec27785d908e6)) (q (ReplayFast.packedGroup 6 0x200c34a82790d121b4c36b8785040607cc14e8615012d013e172857707e21bc41d6804f0cda15c42b2835706aa237c483826300160564400408581c20214344869d004e04cc4ab809481c302143448093812a09e414086950d22024c4b640978cba042a042c0970d3a009c093880d0d2a03ac2938001012a02bc2e582770d220b3c3c2820303e60a7430a865d010a0384085c399080610d4188833881c308c42d6857706c21a6c48980e10b2a1c6408b4085804e049c167820303e61e1414e86170dde1dec406800107260e8c45983cd01661a6c364808500560602075c095004e1a8c36985ce81c30d8434d89130b2a0d1204bc09512da025401381270da60dba000c69900021a8c04a85cb058600442f88096812b009c04a869d02660b2c0a080e105261a54085868904ea1a4407581090d15042e04a86a511c61a72075c027012a252434e40e1804e025434e81330d3e0b2c35287170d22025434e829311c6248c34440958282025401380e101d61a440b587851099038604a80eb01c21a440b6868a809f0eb42b6844b009e19b2070c141075a0254075869101c21a2417286a5004e1cfc3d784c7078e217c33688550d4504260b4807681d7050404a82e50d4a0eb43d786650e7e0f1c35184c710aa19b204ac6a5004e1a7c38b869101d61a4c14c8785012a225c34482750d2a0b2c164882f117604bc28640eb81d6009c34f86a50e2e1a440088141075a225c3c286a30d120cfc1f982750d2a203408d8851087103ae013869f0d4a1c5c3488141075a0a2c149829d05361a5413a868901d61b5c34580270e2e1a4444b86a3042e129c19f8695046200442cb80af0b960b0c35a80430f5e1cfc1e384c70a8213fc2e983fd0872052c0858109007e0aac29281c3064503ae34f80eb004d0506352818d0d3205040f5868b055a009c2cb861102c907ae0138011096905060a0868b055a009c0f5812f04060b3a0f5c29b053a165c303861102561cfa0a0c7c30d12050407086908283009c3d783e1079e1dec097814083ab231434e418d8d3e1a6435280270e2e1a4400886bd00021f0c34480e104ea1a544068225024204bc16486b503aa1cf20c4c4030aa5045e13c807b001208e403480670ae60e2c229830b0986108408b826c8303034407240eb8e7e237427080ea82e31afc34e41658b2e0b2c1648121025e07cc303812b0b79054e1e5812a82830a6c14e88c90dc104ae27284d30cb5044e279846a81f316dc2b940f585860a22075c6d70412228c45440e18526248a06fc0dd00f502563608302809f0fac33e40278d0600442e582c300b2013c4b680df0332009c3498299009e00442e582c30d06016421280950d2a2034151817101c1025602780270d260a6404a40df8d0600442e582c300b2013c34580270d2621e44b640278d06009c00885cb0586016402783af00ea037c12e8023001603e407a86a301d605a434f40f5894e085439240eb8d06008c01380110b960b0c02c83af00ea002c12e80f902ce1a4407a86bb0d42127c0f780ea81f304ec46d40f58d06009c00885cb058601641f883af00ea002c0c1886b04ba05940b386910d761a8404883fb1206044c1e883550d9a0d0421140df8d06009c00885cb0586016402783f1075e15dc03a868b10d6002c06f866d089a01e40b585650ad21a443e3828b03120a0a06fc0110b960b0c3418059009e25b40c080110b960b0c3418059009e25b4145868b004e00442e582c30d0601641d7820b00ea002c19b868b0d3e124429385cb0d4224ec254843d0f1a14ec195845e817703ac350404f8022172c161868300b21094352859701761a4c14c87af009e0c4c2ea82cb0e7e04ac08f88a307ce078c42240bb8d4a009c00885cb05861a0c02c80df004602ec17284a5123a1ba435140bb8d06097401186a50022172c1618059004e0ebc34f80f50c4203e40f580bb05e503e625386830022172c1618059004e0ebc0a980f881eb03d435240f98d06097400885cb0586016411881410b121a8c47886a081bf009c341871f0d161a942cb86830022172c1618059004e0ebc06e873f0b7e228c18e83c701f21a7c06f85790cda0a2c14980750ada15c42b285690d2a002c0c4c15902b617f412b40f980222374425818911521b843d480f90595062610480e282a7097415c82b7042a1b34020801d0496030a07ac9350e7d037e2cb80110e7e16fc45185d5063a12b43f287c709cd009e01386a50d32000435180110b960b0c34185f100b1013e00886df05960c4c02781d701e9009e34180110b960b0c02c869900021a8c17e83b3084a0e1c34980270d160974011862102d2002c04d818901be18b2013c0270022172c161868300b2109434c87c30a921a241bc8694804f00442e582c30d0601642128699070e1a4c00086a310d60a2c149869502821a2c01387c30f5e0f3c1f081530db21a420a0c3b304ba008c3b685890c5d009e149869505360a7414580110b960b0c3418059084a1a641c3869300021a8c435868b0f861ebc34483c7028218cc0138595014601cc20a8257001609d40c6804100860e240bf40278d321a6c1a380110b960b0c34180590f861a2421285490d2a0bf422a87af079e0f8401388c903f1009e39f829b0b2e000400886550cb622a42738639041215541138669004e1c9a0a9c73f095e) (ReplayFast.packedGroup 6 0x9c2f3869d0d7e020c01385e70bca1a8c345804b04ee1a541478291044a1a7434d8399002204cc34582810d1205b434f82cf0172083c30a860901660f7435886e10b4a10fc264855506ee10d400d8535001e116a025c5e70d3a1afc2f285e70096001434e869904ee1a544118291051e0a2c2c686a30aee16a407880dd000a1a641a98373002204cc05782cf041e181c1d1864f05da21ac03d8573014e218c21d82570d4205d424584788097179c34e869304ee1dd434a4027804e05c401386a50106172c212892f02360b2c013c0830d16009c09381330d121a7413a85eb0225009e35280ed0476172c044869d004e0f7c38982cf03b21bf40498680804f0b0c04485fb01061a2413a869501ea020c044868904ea1a541b98291051e1a942ce82c30bf6149c34e80830d16004400281c50e260b3c01383cb0d6a0e4c02580b1094e05b404087470d3e1a8421e88b70182018c1a8408981061a2c076823b0b9610942f5892f0216045c34d86d70d4a227c45180890242083c09780fd01620394073831f001a196c307801a8113048404486d7025f07ec107875c822f042c002869906a60e8420986f50102045a090c2910e260b3c1f383d31141045e1b9842502da1a9400289350cc219641ce80b282171a9400286990d12071408b810b0d35045e1c282750d3e1a542ce878e81db1a94041869301da172c093812102661a2449782750d2a0a3408b40ed85961a4c35280ed0d3a020c1468695059e18ec02386fd0da903b616180af000a1a4c1308297052a172c21280ed0bd624bc11180110d1602c40098245059e05d40f8820f03521b2424484a5001e1a7c49a84628237049c090868904ea1a5408bc2250b3a1c4c13482c912c616f2089c6950d4a1a8c2ce878f01e1042e13a8695051e0a44112859d00221c4c167820f0072227c2de86370cfe0d341dc80c104d605540de402785220a3c1678027017103d634d8291051e149c04181c5059e1ad402585eb01720e6434e40f182da1a7a077c2e70225036607e86808107036404186910d121b4c3b540d9810603d206ac0d90015020e34880830bce045a041c0ef0d221a94078869f09c6001411d85cb010604cc35b8807059616f446485c3040607cc3ae854b0b360f6c08084610caa191c16e800f0161020e16182850d4a099434884e30476172c04181c9059e035416440838b96020a078c0f10d1503be07786910216045e2ac869c82171a4c13c8695000a03b41b44109878e0be2077c0ef02661a4434986a5100e0b2c101863a81df0014349869d01da1a94348868b01de172c0088223125e020c26e86a9052a1a3431880f10d3e1aec1228151039103c600281090d3103be3488779125903b634c808101161a6c48983a10ded03ae1ac84190715001600080050d4d02163ee86a4800b001404285e702e103461ea836a810b021435240a980420bea042c1d50bd61a8c00282cb0592048404240958576093a042c641010a2282041c691040a24ba002c0d7000a04cc0764005800a0e5c0088347015202cc05c80830d2a0a3c11282cf10de0d9402586030c0e20cc2d38555088a055437083b904d5020e04a82770d2217943bc86a2800b02542f3809501060014099869c81070e6c359400581da020c04a82cf03b21dac05c80b302ca00440688225059e1de402586170c0e189407585a70dda00141a581bd096e1552068c00112ca1d72041c0ed012a0a3414a82970166020c40d80b9059e1a5402586170dde034406d84aa81db1acc04a40eb8266000410580ea812b025435240eb8c36199c40d80b9081e10d4364800f06ce15342a8853281b70f640734095812a035e00086a681ab0484097887e812b075404a85b30d2a0a3c1488117125502560088095068e0e5c054872107ca0f3c495868902160764147869504ea1a4426e80968153041424340958516109449580eb058602bc34d809501aa1a2c131884701ae11b434d8767031e02a206bc2c3015e098c209892b01d60e9c160811b01ae0c2c28e84c101da045c078829101ee1a540bf867b04ea036a06bc52701d6163c145830d0a420ed40e981ed049e08c434a8291021503561458425012a1a6c209892b01d60e9c16080d70616147426080ed022e03c414886950cf6035406d40ed81d6076414786950cf6035436b868881ab03b406a80ef0ca6010206bc41312560e9c075821d0582046c29385b905860c3429083b503a607a408582910d2a19ec06b88fb0511046e495852701d60c1c184833b0a42074c01f81e902360a4434a867b01b603bc076843882370c3c49580eb0476046c34481270301046e187823b07ea10e408d8181911e00043ae859d059e1844450416581ee24fa075c0eb051a1a4a075c1d5125605943498295052e19042cd859901d50596495869502ca1b3c34385bd09ba0ba20b2c295052e045a0a5c39710f505060dc8690822f0214085c89f0c8203ae37088a1105103861e286e2812f077c0e440958d3a1a6c2c6838e812703f4023875c810b166c308404f845e06c439e402780961ad2000c0010d260a64013817100021a4c14c802701261e143444001812a00043488027050209dc34488130d2900060e282c3004e02bc04a8001010a013c34e8133012e0be41db85c90e9a05fa04bc027058602bc04a8001010a013c34e81330d36)))) (q (q (q (ReplayFast.packedGroup 6 0x1a9413e81710d4a1a8c09f86910d761a7c03f869904b2171c0d382c7021e1c2a0b8c6a30d4e165c0b8826f0317219434841718d2a1a9c35188970d3e1d94156407f80fe1a940b886a303161a9c0afc7c30d1209ec0af8690831701fc3528683118a0c8a0b8c5ed00fe1a940b3c32b07ae1ebc353407f86c209fc03f415f89ba09c4078c6b70d2902863458037012a007407886a502be059c4358259049a0204341824f064e1a6c2c786a705fa0c7c35188e9073202820b3c15f04b200ec12682110b2a1ffa0afc2590f721eb409fc2af0d2a057c35140f18d1600dc04a801d05a2096409f8691049a09ec0788900827f096409f869f02e20abc0b3417184b21a540b887b90eca1eb4351417184b204fc34f8167849a019c385415f85160ad43fb86a6827f1c5c35385ed06e1026e052800a806f007401b8682812b00743418095006f00dc34b40958d1609640c584eb10d2096415987b9057e1eaa01bc00100361a9a00ec68b012a1a8c1d2801d0d1600dc34b80950d46000435382ff06e609740c6809b004604fc01d8170827f129c10f409b894600dc34b80010d4e21ac15e809b007604fa04dc0370d2e0004353858f04ba094404d870a812b1a2c04a801d0d1600dc0af80090cc60a0a0afc68b003a002c348870b0d3e1aec0af80370d2e0004353858f03060bfc1b9829904ba177c32b409590d600dc34b80010d4e09741798905012900763458167006e1a5c17f86630d120ebc490801c82cf002447d401d803a00040b886a6803b0d2c12e801d013623ea065c6490819031e06580c70dc104fe0548343042a059a00ec01d027e030a17fc69b04ba1654051870f00161a6c00885950146097411a835b004e008c1d580590bc20e2a10fc2150dfd05c643582bc82cf119c1c740758f5e0f5c19540738b46219a01bc16700e61c2c34f803700ea198a0b3c07300fa01cc385869f006e0d841d7807582b2059c10f82ff0d2101ce0b8869b04ba01d404d86990e1a017c1dd80730783248434443bb80460d2c06143b386561a8a1d7c6e70d3104ee09f813b00810eb61ab800a85130714144418583f60614188404980921b221d4c59f0966219a1d3c81d05dd0e861d8866c873b05d411e887d03d1021e04380b4864f16543dc83270c5501660aa80a300b21c1a117c175010208ba095c12b124d05261488870827b04f40a48040871f177c2a0438d8ec21182107c1bd041e13a42da84c5052605bc0ad800a870f007c3dc8776870b0d541a8866c8703048c37040998132034c08c437b8ee223420b7c00902dd0de63dc89248177249404d80ba86df0f041e1436b86b6002a1b4c1ef037a1cd2047c587011d03962d180e481df0c1c0774103891e040a10fc4a7043d02761d5809c80b300f402c42fd8be60bf21b2c425083d0d7e21c869c8293052434e413b82761a7209ec13d0d390d461f5869c828f051c34e434d874e1a721a5c3b30d390d061a0869c868b105c34e433f87de1a7219dc3f50d390ce619d869c866f17ac34e432b8bee1a72191c5ef0d390c7e2fa869c863b0eb434e42fd8bca0bf218dc4ed0e690b062ba82c0862307c411381d2843f087c17343038b3a0894167871307960f6c079847280a710dc218805307fd0bf606b8696857320b415c80e285e7026c114403789d6008c01b42f184620252174c1690dcd0b9e12f87a6830306040de80a685bb06f42b942c387ca170a04ec22701390b0627b824a822f0d4c055c22703e202aa02dc05b06ae1c2a027c04f022d0ae6148811f059500be00c802f0c26182a0b8c25f02e103fe00880fe82ff100c0c4808b054e0aa41c0817f0fc10ade1a981f10ae502a6253834301510aae100875e816302c435040a7814e1a82151c7590d4105360a686a0853f1abc350429d89be1a8214dc71d0d41016e02d86a0837706ec3504037806e1a8214cc4330d4105862368160848f091c3504293889e1a82116c22d0d410a1624286a084f322e435042778f821a8213ac7f50d4109ae46986a0822b0454350426590121a82130c6b90d41092e40b86a0848b2124350422f8bb61a820c8c1910d4106160c286a0831f063c350422785e21a8210ec51f0d41085e28c86a0841f144c35042038a361a820fdc4510d41062e0c586a083e7162c35041f18b221a820f7c4970d4107b624d86a083d711b4362419588da06520cbc46d032d07a624086a083ab11fc35041d389061a820e6c47d0d41070e28a86a0837b1124350418d88da0bca0c0c4950d4105fe09884fa8213042438941718046028c0aa870d00bd05b6276874c82cb16543a4410d85220a3c086871282ab0eac3db4153836a07220a8c5790df623ac235414589421cd2097c4dd0e650326100883480cb0a7c30c860101920192093c5bf02a616f2090c129017102761ad809d0719046e1ef87b4822f168c134873d018e03243a1411384de1a52071c89f1146256c37088a101c5042e0ba8312814315fc05041038a0a05ec23d40ff8b4619c207ac1cd04d903c6004807a812b163c04a40ed81ee156a072c2a504d203fc2eb40c19192170c1ed86548167228c16482cb023e2282058c00908a20bc41af40a78b161b72047c37d06f6023c3f040938ba617640ec88848113040c18d4059828a017c02c4083852a07cc164406387be170a025c2390bd1009e11a86c68037) (ReplayFast.packedGroup 6 0x4c446680b8832b07e4344410f84e21a22082c0f70eb900b6100802c81c305ac344404b820a14dc0eb81d90625009e0e7804a80430bc40b0802104da0d4c013810f01c2065428b87bc84a311340a2408f82f2023a123c0d90eb901960328006827f22dc494813e838b05fc37d846a810707f43bd8083005f09540174031806220e20d4c77b0035065e0cb81a881eb03d4348416f838a05ba11ec2930d2108ce1238690806700cc348421b84361a4210cc1c509f907460e88690806b00d43484173838a05ca0ffc1c5050d07a627c8690839f073c34841e584321a420f1c01703fd078642b837483830704348410583c607941894089820a02220a6c2270299071e0f8809d0142002a0dcc22704e9066e0f0875c831705f4247891480ff15dc03f418383da09da0c0c31d0cd905fe27a8690822f15842b38563056e1a6a081c48f0a060cd41998233020602f42ec85d302f6152c2a6859f110a11d4324827b0c95040e2478503066a0ccc20184070c3e110c3eb886d02050436048869b0146027414e800a81970e8c08b40a78b2e219a04cc0990d4e000434b80cb0d2209bc04c86a700021a5c053869f09221a8c2f986a506561a543d18713079604320afc2a11265032e04c86a700021a5c053869f09221a8c05485f30d4902a638b869e814f0264353817d02ee05d422a80cb0b2e029c351876710ca1a8c35384890d22057c34a8455034a1a641a3889f0151057e353800104de1a5a053c0990d4e029c000832b0d2d029e04c86a70196029c000869711c61a241da8959021b088c2cb82a10e261adc39c83db0491032e22a80a701321a9c0be81750ece032c08686a500020c7c34b410d8d320ed435380bf04460d1c2c083a9073e20cc1d340cb8d4a0c2c3538581030e0d5405ac3b7074205fc34140a7891205f40538579019602d435288df034d032e0de80570e6902d604c86a70b2e029c2bc817d0d46069c0dc818a814f026435380a70d3222bc352817d08aa029c04c81750ece1a9c1b98001038e1a5a053c0990d4e000434b80a70d3202d4065831f0d49032e000815f0d2d02a62cb82230b021c4c1f083cf015102d600083b30d2d029e04c817d0af21a9c24481a711be06943524099891205f40ba819903e6029c0de81d5042e02d404c86990af20c740c381a705ca0c34194832d060201540c140998132029c0be848903e605d40de81d5042e08740c086a3016a1acc35284550ece074c17585cb000a1a0c09d834b0bba0434186833906be0cec34480cb0b361b3a086c48902fa07cc0ba80a7037a02640c086a3016a1acc35284550ece074c17585cb076a032e1a3858703360b24320889f019502a618280a8816b05f424480a703e605d40de809908aa1d9c0cd819d03a6043405f869905d602d2086c579034e131c0de81f303d2237c352810d00f31a0c03c80630d1107a62bc85b106aa15cc0ae807710ee1a220efc06b00f505ae1408690816f05ac34840b580220dfc11e82c8813305f424481f302ea029c0de81d5042e060422a86970ece0dcc05a86830646026405b86a5038e0d541db83a0838f09fc12840b78b721f3c18386990af2069c27e816b075d02660be848903e605d405381bd03aa1a5c0c086a3016a1a0c19184550ece087410b84ff03a6066c0bc830d05c60b0435285dd0bbe026434c80790d120f7c0a8409985821a9418786970d06017c2c382eb06c20f5c05b81c705821a940218335008214e426e869102d6002c49080990d11071e1ff8599099616ea095c699017e1e7a05bc699017e222a05ac697064605d4053845502fa1d9c045819d073202d2053c17d033a12240ba869f09221a8c0e181e9044e1a6c053868301161a0c35185cb125e17b41cc8697026602da053c17d0d3e05d424484910d46029c0fd83af02fa1a7c0ba848909221a8c0e181e9044e1a6c1a385cb125e17941ca86a507ae1b42093c6630d110436099808b118d032e14b823d01960e0a017c8c90219003600681fd100e2224164887703be00ba006c88903fa201c16781250c32183416486170dda003400c410d824e166c09588b4801b000c006872711920432017c1c703920034190802e8507161445f427d82fa09f448a8690832f1c940cb427b880a121a089c1130d21099646e86e084bb09bc3484259872a0d8a129c9210d310946344824f8d320936490869a846f09ec34842338802220209ac125026a185a115c1e508ed05fe1cc817e845309fc34b421f803a1a4a10ac3fd0179084615f82e682230f140888364834f0b940f7829a834b06f44b54187863a0e12047c3ff011d061622682370ae5060e2ee835e827f16642cd86548137171404d410f84661ec2054c4470aa902960c781fb03da0c42050c4eb0309026e2ba82dc812b05f41a4407f87da1d4a037c347072a100c13240378456013a010c06f04510076345801d006e008404a809b00761ffc12c807e81371a2c01b80a10042163c0c1818704b2026a04ac259056a094a03fc86b0e5d0086345801d012a00dc050810f027e128c03f869905ca02943dc8021068602a40c6c30107460632052c18304b2002c03f869905ca128c0c38253031a02a40528563028a069429f82fa827f1a7c09f817185fa1a9209fc32b027e1a2447186a6827f09c413d869511ea1a42087c68b003a025401b80a102e2)) (q (ReplayFast.packedGroup 6 0xc0f981bd05ca12240cc88df028200940ac81d5042e08641948013063a0c0402a85dd04e1004e01085790d46123c0d3814111be000c24481bd03e600940ac81d5042e0864194814f04021a9426382e50d6e1a542d9818506da0c04009819f03922294060809903ba2092012c0210af21a8c24781a701720502010c579000612240cc806505ca1d3c05a8683015a15b40de844d00420c3402b833d031a004c005849d004a00d410d86890a8204842ee839307321a6c03386f4804302b422681bd0ade158c21d80b50d060b940328579000612240cc82fd0d4a035c00580770d1204a41ef80e50d360e6448b81210d2621d40098021031a1a5419883e306ee10ba072c3a300ce03aa06bc0ad089a02e60cc849c815b15e424482e50e9e000c0cc80a7028a0c3426380ad02fd02d62bc848905ca1d3c00181990df6029c0a281c5061a131c056c4f10d4a02b400185b10ace163c2c686930d360264349835506c20c4c1a4828b01161a0c1d083af078e0efc2e0815b034902b62d88355057e15ca053c579061203ba042c12505220b32037c14912ca0814164828f0c0e0f241ea87eb099a01ba03ac24103ae04d2037c2cf024a222441681530dc101b62f286a680cb15e40c3831d05ca12843a7830d01de15b415b405991ba0c0a010c5b30576163c12e82630041002621488b48007019434480090d06000c34f84910d46123405a869901ae1a5c35380590d26026438d86950656238c48740598022016434d868912420caa02cc25b012201642b8822c80cb000c34f8491016a1a6406b8697052608da004c0030d3e124435180d70d2e0cac06b8697016a1a6446286a504e6000c34f86a7016a1a641cd80110d2a168c11282990aaa0d1c34d80b50d320e6c001869f0022035c34b86a706e623143528009047609cc34a85a3044a1f5414c855504fe1a241ec8875025210b405c80e710ba01940ce8061036e055a004c0d70d2e1a9c349809902bd000e00480030d26026405a869901ae1a5c037868904fe01b2037c6930d4e057c037406d8d461a9c03686a480df1a9c3e186a48013000c06b869700ea06f422a80b50d4e12240cc8527092619bc30e82ef014e1a6c3b387ed04ed000e05a869901ae1a5c22a8009010a059c22a8009010a15742af8075012202d434c80d70d2e06f43538489000608b4130869b003e01bc1a5834108d20c02001c0090d46115404280b50d32035c34b80750d4e1a0c00186950f86043a001c0110b2e089442b871307c20f3c07286b7113e14a43028651060a174c333864508160d1c37c83e305be000c223403f86820c02004c07501ae1a5c05a8489001203e40b8809110d6002c0dd8245007e148c18584bf016100fe158803f007a08a405640f9891201d40b880d70d2e115405a86a70a4e124c337861d05de1a6c053c0f90d310026244807502e21a6c05a869901ae1a5c35380a705d6002407cc39f0655002611a8075012202d434c80d70d2e06f435386a300120d7407c85730d2a171435286750d1201b633282368013002403a819900da092c24e814080db029c244807502e21a6c04880b50d32035c34b81bd0d4e0c340c8806d0b8a12f4352829b00de0b5417a82f7027a06e412d891a83731a6437c868280db01d40de8235012201b20c8c0910322080c0ea40a7846a122403a81710d36024406b8697037a1a9c0e680a704ea12fc03640a7891206f40e684ff0f660a8c186835d0ae6171435280a7065505c604881bd044e09dc0dd800b10d60d6c47e857306de12fc42d81b880df165c244806e80eb02d424786a30d32035c34b86a700ea05c215ec683073621d205ac489016a1234247869f0d4605c435382bd04cd06360c682fa857b238c3448077089a25aa05ac0b501ae1a5c19580b50d4e1a8c248869f0af2069c0c388df028219943524271863a12241af8351067e099c18686a309221a7c2bc81a702b212ec0ea422990d609820d2c26d0d2902d635380d70d2e02d435281a5057900d61708034834b1a9c05a86a50912069405441df82ba01dc0ef40b5816a035c244857704e21a8c248869f037a069c2e2831b11be0edc11483550742077c2b9427181ae045e2f98696816b035c34b86a709120b440488693013202d434f84910d460cac08b86a502bf09cc38d8694822f1a7c04886930aae045c2cb82bd02be138c1388694857b238c137427184e21a241ef85ba816b155c35381a7098e02d40c388df0e7e1a9205ac55701221a4c08b857b0aca158c35382bd0d4a0c6c05a42bd8aae0af2168c56309121234247869f0d461cd427886a50ac61cd4263873f0d4d0b1e1ba8688857f057424e41b983e206e201ac3f9006a0cba07cc23101f10af645581a6814b0244052809d00150ade2bc833f0eb509a60c881d4815b0024056811481c716e422a869704ce1a8c49a86b70d2a038c354820508de21941c68297052a0b3c2cd8599062e0adc37040e38d2e099c35181f901c5099e293832b055e24ba063c26704d206bc06342b7808a072a159c4dd11250abe0008696853b0cdc35342998aa2115c1b342938d460bf435380010d2e1a94195859709c6218202cc38700b102f6201817d091e02f2143c9590d1101ce03986948503199412e427b8e26044a071c6890167033c4ad80e3052e02ca137c2370d11076613f83c0839f) (ReplayFast.packedGroup 6 0x60148001001100b61eb827a80030004016403780120abc1d980290d3e242426a825d01e100b613786968057000434b890900531a7c0548009112e0124352800900021a5c0258951012600b434f80a909b208040e5802b039200a40048225035e06c402782a511ae22b2016c69f0152136410081cb00560724014802d0922002411181a10ed2118c0bc81770f3a134401b81bf0c6a18dc376860d0c0200e4182883b00320234066811d0112041a025c0a90d3e136407c404980921a9400480010d2e0c7c049801d043e044402580af122e032c34d404b8d16087c088800900021a5c34181c70d361fe44a840498d321a94054869f0d76014c025800900021a5c34584eb043e02e402486828173000434b814704e60eec3e6869480971a2c054869f0126087c34c86bb09d6248434d804b01c5014e34580a90d3e087c34c86bb09d60024000869701fa012c024c0490d360d344a8871b045e1ce2024c0090d3e0d1c32187911182052c1cb846508120a9c024404b8d32014c02540938172024a025c39b0d3e002405484d90095024e00480010f261a5a025c81b08ba073c02584d70a9623ba029c69f0152122c24884890012136434c821f0d161dfc1cd869b044e034414c846105aa0b6c0498053021614e4198842b0291024e1cd80110126045c29683350ba617642cf82a70552142a08bc39b103614e421a85070a0204c41c0410b89fe1744085828480a7101c1cd81f5040e14bc3eb8053110a06cc25c4093840e14d429784350246024a088c69f0d7602a2071c2270d060dcc3728684806f002401b869e8153002405480e281f31f1434f40e38d4a1a8c0048001022d02e634f8717001102ae00f822880f31a6434d8913074602aa03ac0c101710026071807900ea002407c83df04f503f6043868280f301e400440f980ea09bc00440798fbe1a9203ac07500f2002407186a501eb035c08d86a280f301d434f80790011021e12f868a80f31a94271815280eb1f7c004406d81ae1a8a004c0090d2d011e39b81968013011c071800901ba04b43bc808a80a71b24043400980a601b40048199043e1a5c02386a300a61aa4146889a80a7011c004819901c61a7c34b86a5043e11bc1ed83cb11ba11c2023c009008e066410f40478d2e038c02380530b9e253434a4063819e0d6407c82270721014e07080478d2e006c35286970012038c34f80630332087c111801100a61a6403c84cf09c2229432488b500ea0b2c146863b0d2a011c37e819480a7014c44984590e75014e3418763099e13841eb80110332087c11188a50b7e04fc18286490a96193433b88b501ea0e5403a82cb052a014a03ac2c500e903d6008869b05da071c23a81db0a1d018e34f86970012038c26a80630332087c0ca80510d290026345817300121a5c070800901c603ce220808a81b3039c0c1408b80da1a8a018c01b0d2d002634586a50d2e00c4071869f0012056c071869f01161a54112859d0e260f6c1e580f3111220b4132408b8d3e1dbc05680e3013a039411886a3025e1c7c06c8489091a0a7c11e80e70116044407a826d03a207042a0833d061a0d0c07e804081b31d8c27084cf114a222441c887703ee0364370412f8462039404e80ad01c61a7c1f484e3091a0a7c073808b022209b40d5894280bb01042d5805c806304bc00e86970d32038c34f86a507ae11bc1eb87130d2a0654096873b059e0b5c16d81f7041200c2097c69f01c61a5c352868b00131a4c444800881c704340714119825e04620a9c10f01e102e605c830c81c700840a98199003a1a7c35280e30d25056e00d868282a7054c0abc0210d49054e34f82670d161dbc35140c78a960a0a01bc2a1006e0b640634149902a0bea099c1fb02c5022e04e80e5026501de008808b08060e6403b837d09fe238203bc08b0806062403b8348827b0d1c12c40dd81ba0a2203ec0dd00f900ce019868881a7034c34441358b96148a099c5e30d4d04be1a286a6821b0c8c3534103842e1a9a07ec41b0d4d03e620c86a681df087435340eb856a1a9a073c1c30d4d039615d86a681af17b435340cf83e61a9a060c5b10d4d02e62d786a6816b163435340ad8b1e1a9a04ec5b30d4d026612d810c80f715f40814077847e0e72033c149123d01662db832480ab112c18d404583e20272017c0cf0036081435481cb059e0a5c022802f071101461118011051a167438987310d6e090c1dc84db049100d60f08688804f00340cf401b80021a9c00d86b302660004353801b0352015200dc01b0d49002646e88730011006e01a80050d321a8c028868900b20194028868900021a9c00d80af083a0f7c38986bf0d2a0a2c2d9802700f5016600086a700361a7c13388070f421e1410481f70b32166c340892901fa1b82028c03500021a9c00d80590d2a07e40fe880700a10166002869900ee00d435180010d4e006c028813300b2252434f817f04a1014613386a2806b0004353801b000a1a643b7820b0d3e204400180350d1201dc3f282cf016e137409781cb062a014201ac001006a1a9a02bc7bb0d4d0156057816b0d061a2400086a700361b5c10582fd0d4500d642f801a80431acc353400992522294004401381ba07fa001c0030af20084351848f037a07cc00983550b6215cc012c15d06c20ebc0ef401380421a8c2478579034e))) (q (q (ReplayFast.packedGroup 6 0x63c0044015800a00740038697002620b43bd82550cf207f404282af001a131c0788943076a06d43e58510800f000434c8007005e248401a40078026001400e800d0be61a8c10080010d3208ec0878683073600bc1ec81290242041c0918017002a131c15e80db0ffa24840e480fb000e06b4030402f8fb60032009c00d00261f6400dc2af0041004e000869900360f640098031001a052c0878107024602dc00580bf008a1a6a00dc0e10019004e3ec800d8d4a001400e823b020e00bc019800d00260abc34b829d003607f4351813b0eca137434a82c90ef6039407b803b03fa010402180970eb9004e01786a500660034002809100260014055825b0696051c48d8107007e00e42b58261007a002c122832b014d00fe00280ab04b60d2c0a380c3013e041c2af8261007a02e401f403986960014055814704b6246c000807d000a041c0488001024e21ac1148245037602c401e832b061604d2006c005003a000434c823b07ae00e4157869703fa1c4c16488890ef60034092819b033d004e0758012806b02640024033805e041c3528001000a007434c803500660abc34b829d00361a8c09d820b0fca0b3c14580f700960f9438986950e220b5401d803f869616ac01f80408077001404f803b022a0352025c005003a0a74351820b059e041c00d813b015e001400e81950d2a20b41c480430082027c01d811501a6002a01dc09f023100ce002886b0696000412d80ab04c2051c48d803d007607941a0807d0066017201ac02f0d4a001400e80010d3200e434b803512421a6c22080a50d4500d600080350d3100e60008699000a024400988af01d500be3528039005e00c402580518cca0432025c02f076600c201cc02f006200e4086800100931f0c34c403984de00c2017c6830002009646286988037024408780ef04d10016002802500360082012c01b004a1a5c3528005053a1a8c34980b3000a009434b801b0d4a0a743518693005b014434a819509ba00ba012c005021a006e00282af063e1a942cb80010d321a4c111801b0d2a0a843678713079e0f8439c82490b79006e1578281055e0ecc002c039019e00142e280890002043c0838111004a00b412782770036040c186402d804a000434c83d900720014016805301e2093c031804b014201c4005402d80021a641ca839b0d36071c341401b820e089c1ac801a804b1a4c02b802d0d2a041c01c80050b8a009434d87db01c21a5c146804880af00b434a8107007200142e2869300561f6c34b8031051a071c34d804980021a641ca80490d521a8a016c02d00021a6402b8025049900b6000869900ae0f64002802d114e1a6a02bc4ab0009014e27587710215012e0f88359013500e6349810f020e00e434a82a10ff21a6c0f8822704f100e61578273000900b60f880a106d600e400540058d2600b434b80010d32001434186a50096014c34d81c701061a2a029c0010255012600880cf021e039c02481cd02ea0bac189888b0516015a025c6a5005a1a5c157869300021a6401a80010d32043c05989210d46036434d402d80021a6435283d7009600b43da806c805b1a94000802d0d31012e00084268093033c08780e703da075201cc239013500960f880248037043c0e9813300e90006000801b00a60ec4083811100aa01fc1864025821e041c0a64001804a000400d80dd0e3d0006012800102a6012434b803900ee1a9400e86a305721a52024c0cf0096043c118809d011e15ca012c153000203ac067801b0027096c43580ba80030004012801b00261c7a000c049004a054c000810d0d2e1a9434986a309ba02cc017404980921a92000c0cf021e016c02c800080ef1c7c00d405980960d5402c813f001501d608781d303260732000c10f03da000403b405b806e006a024c01b00a6041c31e80fc804b057400dc68300361a5c01280750fb2171402d816f0821009601286a50062030408680d70d461d940248694818301d401280910096043c098814106aa03044b4408f816e0eb2012c075012200940a9407980ca1a8a03bc11d061901d603a8077019e1a94012c13101e20d54012809a80ef054c03c86830d26041c06580770d3501e6098812f0222034418640758b7201d40a9810d006101d63498075006300c4341407582a6033c087804b0d06009403c808f109a12741d6811b09d615cc351800100e9023e0a780cd02b21a2c06b800303c61a8c00480c9122a258444f8399069e023a03cc68306c202dc426891700f1057e351866502bb02dc373415382a61a920adc0cd1099054e39f84c7026104fe2db813e814f12fc09a4001814e0002032c0650001000e001800080b7016c000415182da00020a5c1e9000105060a080008293060400041458e16000209fc1850001026e04d800082630da4000410982120002097c1870001048e1bd8000823b083c000405580aa000208bc145000104461608000821f06f4000410b84d60002083c1ef000103f60a8800081f30be4000400980121d9a05bc0b7000103c646f800081c7002427340d189da0002066c169000102e623480008153002416f4093889a0002046c44b000102262ba800080a70b94000404f894a0002025c5790001012608d810e807308cc000403785d20002015c2ad0001002622a8001801200ac000800911c600da014c1430e0d) (ReplayFast.packedGroup 5 0x123c000401587ca000e34c8003000e0abc00a80208007001c00580010d2e0abc352871f0dce005c059821f0006082c07487e5059e02dc08f84dd122a1adc0bd875c802f01e400ac007002a1a5c00b841d001600dc345401782ba002a00ac71f0015004e057800a801b00042a5859d04561d72005c0070061002634b8007804a00243ef8001001a007400b86a3091e002c00480070d320054000825b0026028c2ca805f02861c1c382857102ea085401740078002005c3518503001a0024003827300e61a6a006c01b00021a4c014801f001a062c345400d8d2600cc34c8009001a00560ec869a801b0004005802304be013c0cc80290a061a4c00485c506e600540a2805f0272084c00680ff008e07ac034806b034900ce000800b006e005c34586a300060aac0ae402f87560592014c0170d45002e0058025863e0022005c00900161f7a00dc7df0011002e005801a803f1f64004401b84421f6c004400b8002002400b800b000e1a8c34d8683003a100c1cc87db025201ec21a40078b8a02241a980f90b2a0fb41fb800712d1002e00080170016006c351869b0d2602f4345401b8002005c00580090d46006c244869304fa1a2a00dc0f907ee0fb402a830c802f17cc004400b8012002c0cc869b0d06087c48b815a801705441db80f880131a9400d800b002e0024024806502bd005e0048221002e006e005810c802f002c00485970ea205241ab80de80171a9400b801b00121a6c129801f04b6238c07580d70d46046c05680b710d61b6c005401f803e000c1ef86930f5e035c351800107be02543658101004a1c4c10640258ebe000200fc68b006e094a00bc6a50012006c00b868b003e0094349401f8002007c34c83df06e602bc04a86cb02020b0c2df88a30e22166418c86550c8e188c0f380a8803f0eac01b868b003e009612d80130b2a028c4358028803f0004001835307be1a4c0be822311c616fc05a80c680371a9400d80090d061a6c094839911c621ec34980ad07be1c4c34a887501020b4c391401b8d4a006c01286828037002400d88e301e9006e0848112802f00241ef80170d461ed401540178012238c06b400980121a94137826700a21a8a004c0090d4a09bc09b83d70f6a1a8c45780d6802b1a2c0118087028a1b9448d401384b616540518155003e21ac1bc400d809e0842004c0090d4a231434140098d321a94426809304de0a1c2ce87650b7a1a8c2638116800f023418640018002003400d800d00020c7a002c7db003500060098005003a001c34b841d0026001400e80070d2e066400680010d32043c083816f09561a5417e86a300de0054091800b017e)) (q (ReplayFast.packedGroup 4 0x3dc0068022801f00240018001003a065434a800b002e082c3f2882d059e004c0d1400b800e24bc001c0070012007c34a8001003a009c0fe80ad0036005c01489650fca000c0d1806702ea0a2c3068019001e21ac01a825700161a6a00dc0070116006a013c009000e006c000801d01e6038400d401f800e002400d85c5000200740cc80ad01ca08c400f812d006600bc062869b04da002c0188256803f12ac00dc009000e000400e823b0d4a00ec34a801b032a009c00f87c70ef62224082401b800e0024000801d007608ec41c8877111207dc1234001800e006c0108009005a000410288770036226c004802d0d261aac000c009005a1a4c0158000805b001c045801b80121a4c352801b016600b200dc007125e1a4c01b801a80030004345403780121a9401b80b300760b1a00dc6a50d2600fc345801b0d49009e00481fd004d006e004801b114a16fc2e185990106006c0718319007100fe3498009003622942df85c3005616642728470802b00543da403d81ee0032001c06f000500ee42b800280731c4400140378566000a003c007055d00d609e800280030ef40004013802603b2019c0db000500c60b08000805f24840014029911a0002012c6750005008e3678002803f05ec000400b8146002a00dc3d7000500660098018802f) (ReplayFast.packedGroup 2 0x1c00086a500060082000c00b001a005400480070002007400681fd000608ec008800b002e001435284dd0a7a1f943bd81a3009a00f42de400d800e000c007800d0d2a00940ab400d801a173c352400d8012001c000801d0016082c00b800f047600443f280e9059e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486796 : (runProg 6 (evenMask 217) (s2486796,get4 s2486796 0) p2486796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h58 h60 h64 h74 h82 h94 h100 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u26 Z1288 26)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u154 := (R (R (R (R u26 (R (R Z1314 u10 10) u18 18) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u166 := (R Z3679 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u184 := (R Z3832 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s2486796 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1195,Z2385,Z3321⟩,⟨Z493,(R u94 Z1546 94),Z2643,Z3868⟩,⟨(R u7 Z722 7),(R u100 Z1870 100),Z2808,(R u7 Z722 7)⟩,⟨(R Z943 u3 3),(R Z2195 u171 171),(R u57 Z3012 57),(R Z943 u3 3)⟩⟩,⟨⟨(R u100 Z186 100),Z1227,(R Z2432 u103 103),Z3424⟩,⟨Z526,Z1566,(R u100 Z2685 100),(R (R Z4159 u60 60) u124 124)⟩,⟨Z764,(R u37 Z1915 37),(R Z2855 u103 103),Z764⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),Z2250,(R u57 Z3117 57),(R (R (R Z992 u18 18) u28 28) u148 148)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1363 u28 28) u155 155),(R u57 Z2497 57),Z3612⟩,⟨(R u74 Z583 74),Z1603,(R u101 Z2742 101),(R u74 Z583 74)⟩,⟨Z797,(R u100 Z2055 100),Z2908,Z797⟩,⟨Z1051,(R u101 Z2313 101),(R (R (R Z3183 u30 30) u58 58) u190 190),Z1051⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z1443 u90 90) u124 124),(R (R (R Z2566 u18 18) u58 58) u178 178),Z3727⟩,⟨Z656,(R u100 Z1749 100),Z2770,Z656⟩,⟨(R u65 Z849 65),Z2117,(R u121 Z2935 121),(R u65 Z849 65)⟩,⟨(R u7 Z1146 7),Z2346,(R u128 Z3247 128),(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1199,Z2401,Z3351⟩,⟨Z500,(R u94 (R Z1552 u90 90) 94),Z2647,(R (R Z3977 u60 60) u124 124)⟩,⟨(R u71 Z733 71),(R u101 Z1892 101),Z2817,(R u71 Z733 71)⟩,⟨Z950,Z2218,(R Z3024 u60 60),Z950⟩⟩,⟨⟨Z261,(R u57 (R u26 Z1245 26) 57),Z2442,Z3449⟩,⟨Z538,Z1572,(R Z2695 u124 124),Z538⟩,⟨Z771,(R u101 Z1934 101),Z2860,Z771⟩,⟨Z1021,Z2256,(R u121 Z3132 121),Z1021⟩⟩,⟨⟨(R u7 Z339 7),Z1379,(R u121 Z2516 121),Z3642⟩,⟨Z605,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2754,Z605⟩,⟨Z804,(R u57 Z2070 57),(R u57 Z2922 57),Z804⟩,⟨(R (R (R Z1098 u18 18) u30 30) u150 150),Z2330,(R u94 Z3204 94),(R (R (R Z1098 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R Z1470 u30 30) u157 157),(R u82 Z2587 82),Z3756⟩,⟨(R (R (R Z677 u10 10) u30 30) u142 142),(R (R Z1763 u66 66) u97 97),Z2780,(R (R (R Z677 u10 10) u30 30) u142 142)⟩,⟨(R u82 Z894 82),(R (R (R Z2142 u10 10) u58 58) u170 170),(R u121 Z2940 121),(R u82 Z894 82)⟩,⟨(R u71 Z1171 71),Z2351,(R u128 Z3294 128),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1205,Z2409,Z3372⟩,⟨(R Z514 u3 3),Z1556,Z2660,(R (R Z4014 u60 60) u124 124)⟩,⟨(R u71 Z746 71),(R u37 Z1907 37),(R Z2832 u39 39),(R u71 Z746 71)⟩,⟨Z961,Z2222,(R u121 Z3039 121),Z961⟩⟩,⟨⟨(R Z270 u5 5),(R u121 Z1274 121),(R (R Z2458 u64 64) u176 176),Z3501⟩,⟨(R (R (R Z567 u10 10) u28 28) u140 140),Z1584,(R u37 Z2710 37),(R (R (R Z567 u10 10) u28 28) u140 140)⟩,⟨Z776,Z2011,Z2869,Z776⟩,⟨Z1028,(R u100 Z2264 100),(R u121 Z3143 121),Z1028⟩⟩,⟨⟨(R u7 Z343 7),Z1390,(R u121 Z2529 121),Z3661⟩,⟨(R Z625 u5 5),(R u128 (R u94 Z1636 94) 128),Z2760,(R Z625 u5 5)⟩,⟨(R u1 Z823 1),(R Z2086 u33 33),(R u57 Z2926 57),(R u1 Z823 1)⟩,⟨(R u82 Z1109 82),Z2336,Z3231,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z427 65),(R u94 Z1529 94),Z2607,Z3816⟩,⟨Z705,(R u100 Z1799 100),Z2790,Z705⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z2164,(R u121 Z2944 121),(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,⟨Z1182,Z2367,(R u128 Z3304 128),Z1182⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z1222,Z2420,Z3385⟩,⟨Z520,Z1560,Z2677,(R (R Z4137 u60 60) u124 124)⟩,⟨Z754,(R u37 Z1911 37),Z2843,Z754⟩,⟨Z970,Z2230,(R u57 Z3110 57),Z970⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 Z1280 121),Z2483,Z3525⟩,⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z1591,(R Z2722 u181 181),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,⟨Z790,(R (R Z2034 u36 36) u39 39),(R (R Z2883 u64 64) u184 184),Z790⟩,⟨Z1038,(R u37 Z2285 37),Z3158,Z1038⟩⟩,⟨⟨(R u71 Z369 71),Z1425,Z2553,Z3668⟩,⟨Z637,Z1731,Z2766,Z637⟩,⟨(R u82 (R u65 Z840 65) 82),(R u121 Z2102 121),(R u121 Z2931 121),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u7 Z1137 7),Z2342,(R (R Z3235 u64 64) u191 191),(R u7 Z1137 7)⟩⟩,⟨⟨(R u74 Z479 74),(R u94 Z1536 94),(R Z2618 u179 179),Z3825⟩,⟨(R u7 Z714 7),(R u100 Z1865 100),Z2797,(R u7 Z714 7)⟩,⟨Z922,Z2188,(R u121 Z2980 121),Z922⟩,⟨Z1189,Z2373,(R u128 (R Z3312 u124 124) 128),Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1196,Z2388,Z3322⟩,⟨Z496,(R u94 (R Z1547 u90 90) 94),Z2644,(R (R Z3957 u60 60) u124 124)⟩,⟨(R u7 Z723 7),(R u37 Z1885 37),Z2811,(R u7 Z723 7)⟩,⟨Z945,(R Z2196 u171 171),(R u57 Z3013 57),Z945⟩⟩,⟨⟨(R u100 Z187 100),(R u57 (R u26 Z1239 26) 57),(R Z2434 u103 103),Z3425⟩,⟨Z529,Z1568,Z2686,(R (R Z4162 u60 60) u124 124)⟩,⟨Z765,(R Z1931 u166 166),(R Z2856 u103 103),Z765⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R u100 Z2251 100),(R u57 Z3118 57),(R (R (R Z996 u18 18) u28 28) u148 148)⟩⟩,⟨⟨Z334,(R (R Z1364 u28 28) u155 155),(R u57 Z2499 57),Z3613⟩,⟨Z597,Z1606,(R u101 Z2745 101),Z597⟩,⟨Z801,(R u100 Z2056 100),(R u57 Z2919 57),Z801⟩,⟨Z1058,(R u101 Z2316 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z1058⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z1446 u90 90) u124 124),(R (R (R Z2567 u18 18) u58 58) u178 178),Z3749⟩,⟨Z667,(R u100 Z1750 100),Z2771,Z667⟩,⟨(R u65 Z851 65),(R (R Z2138 u58 58) u170 170),(R u121 Z2936 121),(R u65 Z851 65)⟩,⟨(R u7 Z1148 7),Z2347,Z3263,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z1200,(R Z2404 u39 39),Z3352⟩,⟨Z503,Z1553,Z2648,(R (R Z3996 u60 60) u124 124)⟩,⟨(R u71 Z736 71),(R u101 Z1901 101),Z2824,(R u71 Z736 71)⟩,⟨Z952,Z2219,(R u121 Z3036 121),Z952⟩⟩,⟨⟨Z264,(R u57 Z1248 57),Z2444,Z3469⟩,⟨(R Z540 u67 67),Z1577,Z2700,(R Z540 u67 67)⟩,⟨Z772,(R u101 Z1936 101),Z2863,Z772⟩,⟨Z1023,(R u100 Z2258 100),(R u121 Z3136 121),Z1023⟩⟩,⟨⟨(R u7 Z340 7),Z1384,(R u121 Z2519 121),Z3644⟩,⟨Z609,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2755,Z609⟩,⟨Z805,(R u57 Z2074 57),(R u57 Z2923 57),Z805⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),Z2332,Z3211,(R (R (R Z1102 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z1472 u30 30) u157 157),Z2588,Z3757⟩,⟨(R (R (R Z678 u10 10) u30 30) u142 142),Z1765,Z2783,(R (R (R Z678 u10 10) u30 30) u142 142)⟩,⟨(R u82 Z897 82),(R (R (R Z2143 u10 10) u58 58) u170 170),(R u121 Z2941 121),(R u82 Z897 82)⟩,⟨(R u71 Z1172 71),Z2356,(R u128 Z3298 128),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨Z141,Z1213,Z2414,Z3373⟩,⟨(R Z515 u3 3),Z1557,(R (R Z2668 u36 36) u60 60),(R (R Z4047 u60 60) u124 124)⟩,⟨(R u71 Z748 71),(R u37 Z1908 37),Z2833,(R u71 Z748 71)⟩,⟨(R Z964 u67 67),Z2223,(R u121 Z3040 121),(R Z964 u67 67)⟩⟩,⟨⟨Z287,(R u121 Z1276 121),(R (R Z2459 u64 64) u176 176),Z3519⟩,⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z1585,(R u37 Z2712 37),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨Z777,Z2025,Z2875,Z777⟩,⟨Z1030,(R u100 Z2267 100),(R u121 Z3144 121),Z1030⟩⟩,⟨⟨(R u7 Z344 7),Z1391,(R Z2537 u97 97),Z3663⟩,⟨Z626,(R u128 (R u94 Z1645 94) 128),Z2762,Z626⟩,⟨(R u1 Z827 1),(R u121 Z2093 121),(R u57 Z2928 57),(R u1 Z827 1)⟩,⟨Z1129,Z2339,(R (R Z3232 u64 64) u191 191),Z1129⟩⟩,⟨⟨(R u74 Z467 74),(R u94 Z1530 94),Z2613,Z3820⟩,⟨(R u7 Z707 7),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2791,(R u7 Z707 7)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2170,(R u121 Z2945 121),(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨Z1184,Z2368,(R u128 Z3305 128),Z1184⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z1224,Z2424,Z3386⟩,⟨Z522,Z1562,(R u100 Z2679 100),(R (R Z4144 u60 60) u124 124)⟩,⟨Z758,(R u37 Z1912 37),Z2845,Z758⟩,⟨Z977,Z2236,(R u57 Z3111 57),Z977⟩⟩,⟨⟨(R u71 Z320 71),Z1341,Z2488,Z3545⟩,⟨(R u74 Z574 74),Z1592,(R u101 Z2729 101),(R u74 Z574 74)⟩,⟨Z791,(R u100 Z2048 100),(R (R Z2884 u64 64) u184 184),Z791⟩,⟨Z1041,(R u37 Z2291 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z1041⟩⟩,⟨⟨(R u71 Z370 71),Z1426,(R (R Z2562 u58 58) u178 178),Z3670⟩,⟨(R Z647 u69 69),Z1732,Z2767,(R Z647 u69 69)⟩,⟨(R u82 (R u65 Z843 65) 82),(R u121 Z2106 121),(R u121 Z2932 121),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u7 Z1139 7),Z2343,(R (R Z3236 u64 64) u191 191),(R u7 Z1139 7)⟩⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),(R u94 Z1540 94),(R Z2619 u179 179),Z3853⟩,⟨(R u7 Z716 7),(R u100 Z1867 100),Z2798,(R u7 Z716 7)⟩,⟨Z924,(R Z2191 u171 171),Z2999,Z924⟩,⟨Z1191,Z2374,(R u128 (R Z3316 u124 124) 128),Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1197,Z2389,Z3324⟩,⟨Z497,(R u94 (R Z1548 u90 90) 94),Z2645,Z3958⟩,⟨(R u7 Z725 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2813,(R u7 Z725 7)⟩,⟨Z947,Z2211,(R u57 Z3014 57),Z947⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R u57 (R u26 Z1242 26) 57),Z2435,Z3427⟩,⟨Z531,Z1569,(R u100 Z2689 100),(R (R Z4165 u60 60) u124 124)⟩,⟨Z768,(R u101 Z1932 101),(R Z2858 u103 103),Z768⟩,⟨(R u82 Z999 82),Z2253,(R u57 Z3123 57),(R u82 Z999 82)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z1365 u28 28) u155 155),(R u57 Z2506 57),Z3632⟩,⟨Z599,Z1614,Z2748,Z599⟩,⟨Z802,Z2064,(R u57 Z2920 57),Z802⟩,⟨Z1076,(R u101 Z2317 101),(R u128 (R u94 Z3188 94) 128),Z1076⟩⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z1447,(R u82 Z2577 82),Z3752⟩,⟨(R (R (R Z673 u10 10) u30 30) u142 142),(R u100 Z1752 100),Z2773,(R (R (R Z673 u10 10) u30 30) u142 142)⟩,⟨(R u65 Z853 65),(R (R (R Z2140 u10 10) u58 58) u170 170),(R u121 Z2937 121),(R u65 Z853 65)⟩,⟨(R u7 Z1149 7),Z2348,(R u128 Z3292 128),(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1201,(R Z2406 u39 39),Z3353⟩,⟨Z505,Z1554,Z2651,Z4000⟩,⟨(R u71 Z739 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R Z2829 u39 39),(R u71 Z739 71)⟩,⟨Z954,Z2220,(R u121 Z3037 121),Z954⟩⟩,⟨⟨Z267,(R u57 Z1251 57),Z2450,Z3472⟩,⟨(R Z541 u67 67),Z1579,(R u37 Z2703 37),(R Z541 u67 67)⟩,⟨Z774,(R u101 Z1939 101),Z2865,Z774⟩,⟨Z1024,(R u100 Z2260 100),(R u121 Z3138 121),Z1024⟩⟩,⟨⟨(R u7 Z341 7),Z1388,(R u121 Z2523 121),Z3645⟩,⟨Z612,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2757,Z612⟩,⟨Z808,(R u57 Z2076 57),(R u57 Z2924 57),Z808⟩,⟨(R u94 Z1104 94),Z2333,Z3227,(R u94 Z1104 94)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z1499,Z2594,Z3773⟩,⟨(R u94 Z681 94),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z2784,(R u94 Z681 94)⟩,⟨(R u82 Z903 82),(R u74 Z2147 74),(R u121 Z2942 121),(R u82 Z903 82)⟩,⟨(R u71 Z1174 71),Z2361,(R u128 Z3299 128),(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨Z155,Z1215,Z2415,Z3382⟩,⟨(R Z518 u3 3),Z1558,Z2674,(R (R Z4062 u60 60) u124 124)⟩,⟨(R u71 Z749 71),(R u37 Z1909 37),Z2837,(R u71 Z749 71)⟩,⟨(R Z966 u67 67),Z2224,(R u121 Z3041 121),(R Z966 u67 67)⟩⟩,⟨⟨Z293,(R u121 Z1277 121),(R (R Z2460 u64 64) u176 176),Z3521⟩,⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z1586,(R u37 Z2716 37),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,⟨Z778,Z2031,Z2878,Z778⟩,⟨Z1032,Z2276,(R u121 Z3149 121),Z1032⟩⟩,⟨⟨(R u71 Z365 71),Z1392,Z2541,Z3665⟩,⟨Z628,Z1712,Z2764,Z628⟩,⟨(R u1 Z830 1),(R u121 Z2096 121),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u1 Z830 1)⟩,⟨(R u7 Z1132 7),Z2340,(R (R Z3233 u64 64) u191 191),(R u7 Z1132 7)⟩⟩,⟨⟨(R u74 Z470 74),(R u94 Z1534 94),(R Z2615 u179 179),Z3823⟩,⟨(R u7 Z710 7),(R u100 Z1846 100),Z2792,(R u7 Z710 7)⟩,⟨Z917,Z2177,(R u121 Z2977 121),Z917⟩,⟨Z1186,Z2370,(R u128 Z3306 128),Z1186⟩⟩⟩,⟨⟨⟨Z184,Z1225,Z2427,Z3388⟩,⟨Z523,Z1563,Z2680,(R (R Z4150 u60 60) u124 124)⟩,⟨Z759,(R u37 Z1913 37),Z2847,Z759⟩,⟨Z980,(R (R Z2244 u36 36) u60 60),(R u57 Z3112 57),Z980⟩⟩,⟨⟨(R u71 Z321 71),Z1358,(R u57 Z2490 57),Z3551⟩,⟨(R u74 Z575 74),Z1597,(R u101 Z2734 101),(R u74 Z575 74)⟩,⟨Z794,(R u100 Z2049 100),(R (R Z2885 u64 64) u184 184),Z794⟩,⟨(R Z1046 u5 5),(R u101 Z2304 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R Z1046 u5 5)⟩⟩,⟨⟨Z386,Z1428,(R (R (R Z2563 u18 18) u58 58) u178 178),Z3689⟩,⟨Z652,(R (R Z1734 u33 33) u36 36),Z2768,Z652⟩,⟨(R u82 (R u65 Z845 65) 82),(R u121 Z2109 121),(R u121 Z2933 121),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u7 Z1141 7),Z2344,(R u128 Z3245 128),(R u7 Z1141 7)⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R u94 Z1541 94),Z2641,Z3854⟩,⟨(R u7 Z719 7),(R u100 Z1868 100),Z2803,(R u7 Z719 7)⟩,⟨Z926,(R Z2193 u171 171),(R u57 Z3010 57),Z926⟩,⟨Z1193,Z2382,Z3318,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1198,Z2392,Z3328⟩,⟨Z499,(R u94 (R Z1551 u90 90) 94),Z2646,Z3963⟩,⟨(R Z728 u143 143),(R u101 Z1891 101),Z2815,(R Z728 u143 143)⟩,⟨Z948,Z2217,(R u57 Z3015 57),Z948⟩⟩,⟨⟨Z259,(R u57 (R u26 Z1244 26) 57),Z2439,Z3443⟩,⟨Z535,Z1571,(R u100 Z2692 100),(R (R Z4166 u60 60) u124 124)⟩,⟨Z770,(R u101 Z1933 101),Z2859,Z770⟩,⟨(R u82 Z1000 82),(R u100 Z2254 100),(R u57 Z3124 57),(R u82 Z1000 82)⟩⟩,⟨⟨(R u7 Z337 7),Z1375,(R Z2511 u33 33),Z3635⟩,⟨Z602,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2753,Z602⟩,⟨Z803,(R u57 Z2067 57),(R u57 Z2921 57),Z803⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),Z2329,(R u128 (R u94 Z3199 94) 128),(R (R (R Z1097 u18 18) u30 30) u150 150)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R Z1469 u30 30) u157 157),(R u82 Z2586 82),Z3754⟩,⟨(R (R (R Z675 u10 10) u30 30) u142 142),Z1755,Z2776,(R (R (R Z675 u10 10) u30 30) u142 142)⟩,⟨(R u82 Z891 82),(R (R (R Z2141 u10 10) u58 58) u170 170),(R u121 Z2938 121),(R u82 Z891 82)⟩,⟨(R u71 Z1167 71),Z2349,(R u128 Z3293 128),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1202,(R Z2408 u39 39),Z3359⟩,⟨Z512,Z1555,Z2654,Z4001⟩,⟨(R u71 Z742 71),Z1905,(R Z2830 u39 39),(R u71 Z742 71)⟩,⟨Z958,Z2221,(R u121 Z3038 121),Z958⟩⟩,⟨⟨(R Z269 u5 5),(R u57 Z1253 57),(R Z2457 u176 176),Z3475⟩,⟨Z546,Z1580,(R u37 Z2706 37),Z546⟩,⟨Z775,Z1957,Z2866,Z775⟩,⟨Z1025,Z2262,(R u121 Z3142 121),Z1025⟩⟩,⟨⟨(R u7 Z342 7),Z1389,(R u121 Z2525 121),Z3651⟩,⟨(R Z621 u5 5),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2758,(R Z621 u5 5)⟩,⟨Z811,(R u57 Z2080 57),(R u57 Z2925 57),Z811⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2335,Z3230,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R u65 Z424 65),(R u94 Z1528 94),Z2601,Z3793⟩,⟨(R u94 Z688 94),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z2786,(R u94 Z688 94)⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),(R u74 Z2152 74),(R u121 Z2943 121),(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨(R u71 Z1175 71),Z2366,(R u128 Z3300 128),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨Z158,Z1221,Z2418,Z3384⟩,⟨(R Z519 u3 3),Z1559,(R u100 Z2676 100),(R (R Z4076 u60 60) u124 124)⟩,⟨(R u71 Z751 71),(R u37 Z1910 37),Z2841,(R u71 Z751 71)⟩,⟨(R Z969 u67 67),Z2227,(R u57 Z3106 57),(R Z969 u67 67)⟩⟩,⟨⟨(R u7 Z304 7),(R u121 Z1279 121),(R (R Z2461 u64 64) u176 176),Z3524⟩,⟨(R (R Z571 u28 28) u140 140),Z1590,(R u37 Z2719 37),(R (R Z571 u28 28) u140 140)⟩,⟨Z780,(R (R Z2033 u36 36) u39 39),(R (R Z2881 u64 64) u184 184),Z780⟩,⟨Z1034,(R u37 Z2278 37),(R u121 Z3150 121),Z1034⟩⟩,⟨⟨(R u71 Z367 71),Z1393,Z2544,Z3666⟩,⟨Z635,Z1729,Z2765,Z635⟩,⟨(R (R Z833 u18 18) u145 145),(R u121 Z2100 121),(R u121 Z2930 121),(R (R Z833 u18 18) u145 145)⟩,⟨(R u7 Z1135 7),Z2341,(R (R Z3234 u64 64) u191 191),(R u7 Z1135 7)⟩⟩,⟨⟨(R u74 Z473 74),(R u94 Z1535 94),(R Z2616 u179 179),Z3824⟩,⟨(R u7 Z713 7),(R u100 Z1848 100),Z2796,(R u7 Z713 7)⟩,⟨Z919,Z2183,(R u121 Z2978 121),Z919⟩,⟨Z1187,Z2372,(R u128 Z3310 128),Z1187⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z1226,(R Z2430 u103 103),Z3390⟩,⟨Z525,Z1564,(R u100 Z2683 100),(R (R Z4155 u60 60) u124 124)⟩,⟨Z761,(R u37 Z1914 37),Z2850,Z761⟩,⟨(R (R (R Z991 u18 18) u28 28) u148 148),(R (R Z2248 u36 36) u60 60),(R u57 Z3116 57),(R (R (R Z991 u18 18) u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z330 71),Z1359,(R u57 Z2493 57),Z3610⟩,⟨(R u74 Z576 74),Z1598,(R u101 Z2740 101),(R u74 Z576 74)⟩,⟨Z795,(R u100 Z2054 100),(R u128 Z2899 128),Z795⟩,⟨(R Z1049 u5 5),(R u101 Z2311 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R Z1049 u5 5)⟩⟩,⟨⟨Z387,Z1437,(R (R (R Z2565 u18 18) u58 58) u178 178),Z3701⟩,⟨Z654,(R (R Z1735 u33 33) u36 36),Z2769,Z654⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z2112 u97 97),(R u121 Z2934 121),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u7 Z1143 7),Z2345,(R u128 Z3246 128),(R u7 Z1143 7)⟩⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),(R u94 Z1542 94),Z2642,Z3866⟩,⟨(R u7 Z720 7),(R u100 Z1869 100),Z2806,(R u7 Z720 7)⟩,⟨(R Z940 u3 3),(R Z2194 u171 171),(R u57 Z3011 57),(R Z940 u3 3)⟩,⟨Z1194,Z2383,Z3319,Z1194⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486796 ok2486796)
